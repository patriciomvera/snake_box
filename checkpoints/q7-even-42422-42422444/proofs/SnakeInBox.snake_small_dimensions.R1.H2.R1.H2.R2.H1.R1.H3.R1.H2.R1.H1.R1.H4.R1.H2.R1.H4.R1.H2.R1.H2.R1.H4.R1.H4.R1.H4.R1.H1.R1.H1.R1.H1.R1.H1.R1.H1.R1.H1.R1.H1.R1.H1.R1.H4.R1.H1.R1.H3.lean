import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27649 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764098019508268) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 6040387624) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 1117015860944044104) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 7453115184498247565320) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 16643981323) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 8412634126500250615852) (lf 11745452199) (lf 11745452199)) (node (lf 48933972287513) (lf 1117009264277127252) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 8560226073697495678984) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 125351037042712) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 1026937269984591924) (lf 1564735) (lf 1564735)) (node (lf 17248821457) (lf 137999850315814) (lf 17248821457) (lf 17248821457)) (node (lf 3473723) (lf 7969876227838769135638) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 85767947190300) (lf 6375596055) (lf 6375596055)) (node (lf 1884354) (lf 1008908579568877626) (lf 1884354) (lf 1884354)) (node (lf 61030076801099) (lf 1130531060154433562) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424627) (lf 8191237171017337569328) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 5771788299) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 125351037190184) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 828744803935240200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046286980775231620) (lf 94560953106456) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 11543429164) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133398212635) (lf 126450951569494) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326223) (lf 936849886958714892) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 116555346771992) (lf 47830836387863) (lf 47830836387863)) (node (lf 21475369008) (lf 136347495645236) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457357) (lf 8781650062872800903194) (lf 3457357) (lf 3457357))) (node (node (lf 15101075613) (lf 7822338307344378200092) (lf 15101075613) (lf 15101075613)) (node (lf 58829979639883) (lf 112163071557696) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1130507971215212582) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 972891881070067792) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 837764092583641132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974708232082422267924) (lf 1026932872340865100) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007709) (lf 8560027915313891016712) (lf 1007709) (lf 1007709))) (node (node (lf 3288473613) (lf 11543085080) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 126455380754476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241820749) (lf 125352782102618) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 828753600833699860) (lf 3375389) (lf 3375389))) (node (node (lf 1261056275853262856) (lf 123152416636952) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13624713411) (lf 1032244) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 1130525561656688652) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490135) (lf 8191291207615796346916) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1026926276613275712) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 138001058758704) (lf 974931) (lf 974931)) (lf 112155286503435))) (node (node (node (lf 40134926082057) (lf 7114244107) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 9150422824656682041388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104419557713788950) (lf 1008922871206723668) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303889002688) (lf 882806691161735176) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812111379) (lf 918836583665713176) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 123151745351732) (lf 16644571321) (lf 16644571321)) (node (lf 123160269275294) (lf 15033417824) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440941) (lf 8559982887014198624278) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 85767947091996) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 918836587021303866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498665) (lf 138001058545686) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 7969876236634862157862) (lf 3424613) (lf 3424613))) (node (node (lf 94569074278532) (lf 112155286732840) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 14227767368) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130522266477199422) (lf 2023603) (lf 2023603)) (lf 918820090991050763)))) (node (node (node (node (lf 548871) (lf 94564040146955) (lf 548871) (lf 548871)) (node (lf 26940786647049) (lf 1008918473160097832) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 15435874376) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 6124985639985762959368) (lf 8523800663) (lf 8523800663))) (node (node (lf 42334217805837) (lf 85765396856856) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 954857684774584364) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 7114276950) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 6051225687487578062860) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 954875276826345496) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341807) (lf 1117009263874179124) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 138003608412254) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 828752501724708890) (lf 3375425) (lf 3375425))) (node (node (lf 1564831) (lf 10469408796) (lf 1564831) (lf 1564831)) (node (lf 57729796874309) (lf 12483117114) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261609034) (lf 1130500274499485732) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 8781623053369664536624) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 425995) (lf 1089541) (lf 1089541)) (node (lf 783720904639398026) (lf 1026943867054456872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 13690912844) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360920) (lf 8191029983444245594120) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302673) (lf 116553870016536) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 1026915279752085548) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357961290) (lf 136347495776342) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 6124994653782087483412) (lf 3277079) (lf 3277079))) (node (node (lf 84023517438318590189256710) (lf 6040502296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197744817) (lf 15033172020) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598678076773038304034852) (lf 1130531058946473992) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3244369) (lf 8560036937906308562980) (lf 3244369) (lf 3244369))) (node (node (lf 123158188507292) (lf 954848888949997596) (lf 123158188507292) (lf 123158188507292)) (node (lf 99740291233317385855918090) (lf 8486457142587358347328) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 1130531060959739942) (lf 69826438324327) (lf 69826438324327)) (node (lf 3383707) (lf 1044953873154637912) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 136347495497735) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 94563771777068) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 13691076684) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 7674593206973476683784) (lf 2105581) (lf 2105581))) (node (node (lf 5436219409) (lf 112155286732824) (lf 5436219409) (lf 5436219409)) (node (lf 3422871575) (lf 136350985551916) (lf 3422871575) (lf 3422871575)) (node (lf 53332690034775) (lf 868442) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 855785094202769428) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 15301640216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1728707) (lf 7822284280641524072506) (lf 1728707) (lf 1728707)) (node (lf 15638257891) (lf 1130494775867523092) (lf 15638257891) (lf 15638257891)) (node (lf 3440987) (lf 7969786164642314584102) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 105561572851776) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007667) (lf 1130525564072607792) (lf 1007667) (lf 1007667)) (lf 5771558923))) (node (node (node (lf 79791760605869319544422404) (lf 9329000538) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4228259887) (lf 918828887084433452) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1117009263874228308) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 999900281473581064) (lf 3227907) (lf 3227907))) (node (node (lf 5570256915) (lf 12482723864) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 8456306740) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1117018059967381604) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 828753600967917590) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873654468620) (lf 774704901304713244) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377247941) (lf 954865384040333370) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 1130525562327777302) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 8191291208715307974694) (lf 3457383) (lf 3457383))) (node (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 123151745466440) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795)) (lf 85767946993675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543085063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940888539839889416) (lf 116554273030184) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123709085556881) (lf 8456585288) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 954848888546885656) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 954857686116761644) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 1026943867054456918) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 112157300195352) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565935583390) (lf 125351037157428) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181459491) (lf 1130488177992351752) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 8191102050933888303130) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 7822284264148849655836) (lf 14966579355) (lf 14966579355)) (node (lf 57729259970569) (lf 1116994970625966138) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130517866685792292) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 972881985465417790) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 954865381221548043) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 15301640232) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 112157300310092) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854496202495295672) (lf 7231817306008113594376) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1433739) (lf 94561490010136) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 94566456442924) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 136347898544214) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3490073) (lf 6125057704176870785044) (lf 3490073) (lf 3490073))) (node (node (lf 1294487) (lf 704536) (lf 1294487) (lf 1294487)) (node (lf 17248559281) (lf 15301640244) (lf 17248559281) (lf 17248559281)) (node (lf 128108474179749) (lf 1130488178260787212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 113263389532298) (lf 12885606464) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584176538181550126) (lf 1130507971483648042) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539327) (lf 8191291225207982391364) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7231862348606289805445) (lf 13690830859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 11543150636) (lf 97318390243469) (lf 97318390243469)) (node (lf 9002984002601856041108) (lf 13691240524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975096895) (lf 828755799051681800) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940557) (lf 123151745187864) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759832051750) (lf 12482723892) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 69825498701911) (lf 1032282) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 999900282278887444) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 136347495776280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 42336097181763) (lf 8486367067296275890234) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911075) (lf 138001058529300) (lf 16040911075) (lf 16040911075)) (node (lf 3277151) (lf 882806693175001126) (lf 3277151) (lf 3277151))) (node (node (lf 55528894275619) (lf 864785690750451752) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 112155958018120) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 114361558327376) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126453166161944))) (node (node (node (lf 9664798852) (lf 9329164378) (lf 9664798852) (lf 9664798852)) (node (lf 7449468971) (lf 94565114118188) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 7674728314962298044424) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 105560230330392) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1026932871938015284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348688) (lf 15435907174) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522869) (lf 855785094336987158) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 8264916049926136627228) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 12482953274) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835916005) (lf 1130496975293464602) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457387) (lf 882806693846089776) (lf 3457387) (lf 3457387))) (node (node (lf 88859811084653856798556166) (lf 102260621656104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712335) (lf 136347495612488) (lf 1712335) (lf 1712335)) (node (lf 991349) (lf 972891876976427088) (lf 991349) (lf 991349)) (lf 10469212171)))) (node (node (node (node (lf 1597573) (lf 102263909990452) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 6040502312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329751184) (lf 954875277229064268) (lf 123159329751184) (lf 123159329751184)) (node (lf 1693419988264583256) (lf 5682272789415183171592) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6346382602072256233604) (lf 1035913683047514136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681310224) (lf 94564040491052) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136354476007636) (lf 1117015860944044118) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 7453277316283856453644) (lf 3211535) (lf 3211535))) (node (node (lf 116558232961156) (lf 116554273030168) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 8456421428) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1130500272620437512) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 8191210137324945391642) (lf 3162443) (lf 3162443))) (node (node (lf 12953313437) (lf 85767678918684) (lf 12953313437) (lf 12953313437)) (node (lf 57730333745161) (lf 7822338327135587500096) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693645) (lf 1130496976098770982) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 999906881764573252) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483200005) (lf 1008908580441292858) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 8456585256) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 1008918473831350348) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007707) (lf 6493992579054663139336) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 94563771711512) (lf 1695919) (lf 1695919)) (node (lf 102266595197074) (lf 1026915280154820652) (lf 102266595197074) (lf 102266595197074)) (node (lf 6241869853) (lf 15033172058) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 7674584206371291693076) (lf 3244315) (lf 3244315))) (node (node (lf 48929945329673) (lf 7114276888) (lf 48929945329673) (lf 48929945329673)) (node (lf 5570601027) (lf 868404) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1130500272888872972) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 972878685588357156) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 10469687324) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 105561572720704) (lf 51132727140427) (lf 51132727140427)) (node (lf 958563) (lf 1130522265135022122) (lf 958563) (lf 958563)) (node (lf 94560952975371) (lf 8191291228506517274698) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 1122313) (lf 1117009263874179079) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 837764094731173932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470487) (lf 116555346788436) (lf 52232641470487) (lf 52232641470487)) (node (lf 14093884496544902398014) (lf 7969786148149640167432) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1450129) (lf 426008) (lf 1450129) (lf 1450129)) (node (lf 16644571321) (lf 112155286896692) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 1035951068054077536) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 6051225692985136201750) (lf 3195179) (lf 3195179))) (node (node (lf 711654513434574986) (lf 774704900767809564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505183301) (lf 12482838586) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927)) (node (lf 3490145) (lf 999900283486847014) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 11543085096) (lf 55528894341157) (lf 55528894341157)) (node (lf 936861435992506508) (lf 112158642372680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 138004682702958) (lf 2007251) (lf 2007251)) (lf 85771235524636))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 7822338316140471222316) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1117009263874359380) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 7674755336560062316552) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 116553870278680) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078634) (lf 112158642372660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821471) (lf 1032298) (lf 17248821471) (lf 17248821471)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 85766739230748) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 102261695660090) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16644907236) (lf 1130514567479771162) (lf 16644907236) (lf 16644907236)) (node (lf 3309935) (lf 1044936280431722544) (lf 3309935) (lf 3309935))) (node (node (lf 15436464295) (lf 12885426216) (lf 15436464295) (lf 15436464295)) (node (lf 14966972619) (lf 737352) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 1130534362850115672) (lf 2040053) (lf 2040053)) (lf 123154631229480))))) (node (node (node (node (node (lf 286725) (lf 918828887084204043) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 7114129448) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 123153758814280) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 8190984947447971807240) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 918828889097732140) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 123151745499222) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 8191327221019652587528) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 7114129432) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362592315) (lf 1035944469373550644) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564909264) (lf 138000118751274) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506491) (lf 8191291199919214952470) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 1008892084880834588) (lf 6375858207) (lf 6375858207)) (node (lf 1884366) (lf 125356808634426) (lf 1884366) (lf 1884366)) (node (lf 61030076801067) (lf 1130534358689366042) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539315) (lf 8191264192615101841456) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1597587) (lf 9328836660) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 7114276904) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107619411) (lf 954875279644983372) (lf 6107619411) (lf 6107619411)) (node (lf 141303956185305) (lf 7231799291609604079624) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 647215) (lf 3489988632) (lf 647215) (lf 647215)) (node (lf 97318457409680) (lf 1116987273641639980) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905947) (lf 15435874390) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 972878683977744396) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 14227767320) (lf 5838675991) (lf 5838675991)) (node (lf 106115691389105) (lf 8456454196) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304280612) (lf 1130517864806744072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490125) (lf 6494001601647080685604) (lf 3490125) (lf 3490125))) (node (node (lf 15101075601) (lf 918820091930968092) (lf 15101075601) (lf 15101075601)) (node (lf 58829979607107) (lf 9150503900445091135552) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130514568285077542) (lf 15906480301) (lf 15906480301)) (node (lf 3506557) (lf 999913478834339920) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 6040387595) (lf 13221568645) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 94562832252972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726246480931749908) (lf 125358016593996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 6494001586253917896712) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 1116987273641295896) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 11543593004) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820701) (lf 126450951569498) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 7969741118750436147220) (lf 3391773) (lf 3391773))) (node (node (lf 1261056275853246472) (lf 15033171992) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14161584323) (lf 136347898544180) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 1130534357749841932) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342681) (lf 8191327236412815376420) (lf 3342681) (lf 3342681))) (node (node (lf 12013854883) (lf 1026906484061798428) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939109294114947140) (lf 126456722931776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 1130507971886301232) (lf 974899) (lf 974899)) (lf 116553869885447))) (node (node (node (lf 79790579942186610048679940) (lf 8456421387) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 837764097147093036) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1035944469373599828) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 909828288926007304) (lf 3187075) (lf 3187075))) (node (node (lf 5570207763) (lf 102260621656088) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 7114129460) (lf 1531963) (lf 1531963)) (node (lf 15034212510) (lf 1117015861346893920) (lf 15034212510) (lf 15034212510)) (node (lf 3457325) (lf 828752501456273430) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 954865381355978810) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1130507970141470742) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 8191237165519779430438) (lf 3457381) (lf 3457381))) (node (node (lf 125355869642914) (lf 116553870114856) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 1117009263874179144) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419)) (lf 954848888546885643)))) (node (node (node (node (lf 286739) (lf 94567328858156) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 112157300195368) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396576851988690042896) (lf 126452293746760) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040503) (lf 6493920521460625080328) (lf 1040503) (lf 1040503))) (node (node (lf 80999653353768227677749252) (lf 864776894657298456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 954857685043019820) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 737366) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 112155958018072) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341883) (lf 116556688949300) (lf 8523341883) (lf 8523341883)) (node (lf 6778806339) (lf 1130480481410842632) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 7969732114849716273178) (lf 3408193) (lf 3408193))) (node (node (lf 1826975) (lf 1116978477548339228) (lf 1826975) (lf 1826975)) (node (lf 44535120437257) (lf 102263037968442) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 138001058660388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 882809992917844030) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 1138740) (lf 872488965) (lf 872488965)) (node (lf 837765199746654346) (lf 123152416636968) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14295916691) (lf 1117004865827684428) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812360888) (lf 6125012661583527231496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1433745) (lf 5771690008) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 94565114265644) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 8456585302) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 6272568606372032331796) (lf 3326231) (lf 3326231))) (node (node (lf 10604437650) (lf 123151745466392) (lf 10604437650) (lf 10604437650)) (node (lf 17248559295) (lf 1117015860944044084) (lf 17248559295) (lf 17248559295)) (node (lf 128108474425541) (lf 1130534357481406472) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342673) (lf 7453250307880231714852) (lf 3342673) (lf 3342673))) (node (node (lf 123158188507280) (lf 8412670146501176623132) (lf 123158188507280) (lf 123158188507280)) (node (lf 99740291233317385788735498) (lf 116561118134336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 7674755369545411149892) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 136347495497739) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 94564040212524) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1117004865827848268) (lf 119311307415701) (lf 119311307415701)) (node (lf 140754267570412) (lf 7969741112153366380552) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 9731940489) (lf 116553870114840) (lf 9731940489) (lf 9731940489)) (node (lf 4228177943) (lf 11543756844) (lf 4228177943) (lf 4228177943)) (node (lf 69825498701915) (lf 136347495776346) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178789) (lf 882806691967041556) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 125352782102552) (lf 50031738740763) (lf 50031738740763)) (node (lf 1859779) (lf 864793389076840506) (lf 1859779) (lf 1859779)) (node (lf 16040927463) (lf 1130496974890811412) (lf 16040927463) (lf 16040927463)) (node (lf 3473755) (lf 8191147093527231856678) (lf 3473755) (lf 3473755))) (node (node (lf 8338730055520019054755) (lf 10469851164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 136352327729216) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1130531061630828592) (lf 811091) (lf 811091)) (lf 9328836632))) (node (node (node (lf 79791760605869320014209030) (lf 737291) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449485359) (lf 94563771940908) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 116556688998484) (lf 48934106603545) (lf 48934106603545)) (node (lf 3252619) (lf 1044936277747367944) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 102263037575192) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 954875276826345524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 125352782151780) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 7969741119849947774998) (lf 3424565) (lf 3424565))) (node (node (lf 10478164980977407000588) (lf 7527046286976412385308) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 102260621885498) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738601) (lf 1130534358420930582) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 8191327237512327004198) (lf 3359083) (lf 3359083))) (node (node (lf 1368103) (lf 426024) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 125351037157448) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130522267282505802) (lf 1859763) (lf 1859763)) (lf 85771235835932)))) (node (node (node (node (lf 1138821) (lf 11543085067) (lf 1138821) (lf 1138821)) (node (lf 10920940892388331929608) (lf 1026937269984591912) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 123159329751244) (lf 16643981384) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 7674512142180183867400) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 85767678558232) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055115281) (lf 116559775957036) (lf 26941055115281) (lf 26941055115281)) (node (lf 15034163412) (lf 1035951066443415638) (lf 15034163412) (lf 15034163412)) (node (lf 3293453) (lf 7453232280287582666764) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 13690830872) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144299262110) (lf 7114244148) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 1130493675550572552) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7453250302382673575962) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 105563585773596) (lf 12819095703) (lf 12819095703)) (node (lf 57730333810761) (lf 105558888218688) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 1130525563267301412) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 909834889216999492) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 102260353220619) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1117018059967332392) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995624981) (lf 13690945612) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 7674539163777948139528) (lf 2056315) (lf 2056315))) (node (node (lf 1695883) (lf 864785690750451736) (lf 1695883) (lf 1695883)) (node (lf 483379) (lf 8412724198492798189612) (lf 483379) (lf 483379)) (node (lf 6510321755) (lf 1026943867054456922) (lf 6510321755) (lf 6510321755)) (node (lf 3522841) (lf 6493992585651732906004) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 8456421400) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119024) (lf 1117018059967332404) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 1130493675819008012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 8560081973902582349860) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 954848891365916700) (lf 2886000675) (lf 2886000675)) (node (lf 113263322349706) (lf 1026926274868363328) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040902862) (lf 1130511270018580522) (lf 16040902862) (lf 16040902862)) (node (lf 85763786211339) (lf 8560226106682844512324) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 73735) (lf 116554004594699) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 1116987273641361452) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098995421161226388) (lf 1117004866230616140) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826438225983) (lf 828759097586614280) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187977) (lf 125351036878872) (lf 1187977) (lf 1187977)) (node (lf 1396180759832051734) (lf 918839882200645684) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 69825364451415) (lf 136347898544218) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 7969876226739257507860) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 8456585240) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530236715075) (lf 864793390150582330) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 1130507970007253012) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 954857684640038952) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323533) (lf 112156226453576) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 138002669437008) (lf 2023669) (lf 2023669)) (lf 196619))) (node (node (node (lf 1179785) (lf 123154631311456) (lf 1179785) (lf 1179785)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 125358553464916) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 7969876220142187741192) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 12885426200) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 112157300195380) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401323098192) (lf 136354877866086) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359031) (lf 882806692101259286) (lf 3359031) (lf 3359031))) (node (node (lf 10537312397) (lf 8412490002516081475612) (lf 10537312397) (lf 10537312397)) (node (lf 954875284410613892) (lf 102263037804602) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093924) (lf 1130500273828397082) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506539) (lf 909828291610361904) (lf 3506539) (lf 3506539))) (node (node (lf 11678310562) (lf 102261695397928) (lf 11678310562) (lf 11678310562)) (node (lf 14966989007) (lf 8456421448) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 1130525566220091472) (lf 958565) (lf 958565)) (lf 85770362912779)))) (node (node (node (node (lf 1204363) (lf 9328721972) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 704552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734800) (lf 8265096220299510841420) (lf 123159329734800) (lf 123159329734800)) (node (lf 1693419988130267224) (lf 6051207670890045292552) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7526974222789667537028) (lf 10469212184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 1008900880974135340) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189267) (lf 125351439925334) (lf 52233044189267) (lf 52233044189267)) (node (lf 3244303) (lf 8191147079233580695564) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 1008922871206674456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 123151745499188) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 138001058430984) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7674728324857902694426) (lf 3195211) (lf 3195211))) (node (node (lf 15100797085) (lf 85767947354140) (lf 15100797085) (lf 15100797085)) (node (lf 1663051) (lf 918839882871832640) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1130500274633703462) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 1071964475802632260) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630683653) (lf 12482723851) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 16643981352) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 123158993305676) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007675) (lf 828752500516749320) (lf 1007675) (lf 1007675))) (node (node (lf 927837191354318986) (lf 1008900880973791256) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 29140480991253) (lf 125355869110316) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321749) (lf 123153758814298) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 7969732111551181389844) (lf 3277083) (lf 3277083))) (node (node (lf 1261021641035644936) (lf 737304) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5570650179) (lf 136347495776308) (lf 5570650179) (lf 5570650179)) (node (lf 9003074083391570215076) (lf 1130507969470382092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 999900283352629284) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 85770363387932) (lf 11476967587) (lf 11476967587)) (node (lf 59928820162635) (lf 123158187999296) (lf 59928820162635) (lf 59928820162635)) (node (lf 958547) (lf 1130525563669954602) (lf 958547) (lf 958547)) (node (lf 9328558104) (lf 8560226109981379395658) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 40134925950981) (lf 1117009263874179083) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062946280693907620) (lf 8412553061706957799468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 65427317907479) (lf 14227783764) (lf 65427317907479) (lf 65427317907479)) (node (lf 17249018081) (lf 8191147077034557440008) (lf 17249018081) (lf 17249018081))) (node (node (lf 1712273) (lf 136347495333912) (lf 1712273) (lf 1712273)) (node (lf 16644571321) (lf 116553870278708) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 15033253984) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244331) (lf 6125012669280108625942) (lf 3244331) (lf 3244331))) (node (node (lf 837756402579759242) (lf 85765396955164) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 42336097181701) (lf 102263037689914) (lf 42336097181701) (lf 42336097181701)) (node (lf 9076870068535266394278) (lf 1130494776001740822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 1044936279760633894) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 1116987273641295912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062963875027697804) (lf 116554004594760) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439)) (lf 837755296490422283))) (node (node (node (lf 352267) (lf 868363) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 918828887755554860) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 116556689129556) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 8560199052099731406856) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 5771952152) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 116554004594740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345441489) (lf 136347898544234) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 999900282413105174) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 918820090991247388) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 12482986042) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030211084363) (lf 1130517866014703642) (lf 61030211084363) (lf 61030211084363)) (node (lf 3482023) (lf 1071957878195994672) (lf 3482023) (lf 3482023))) (node (node (lf 126455515504802) (lf 1116998268757737512) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040714443) (lf 136347495645256) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 1130534363252768862) (lf 2007269) (lf 2007269)) (lf 327691))))) (node (node (node (node (node (lf 548869) (lf 954857684640038923) (lf 548869) (lf 548869)) (node (lf 57727649128487) (lf 589864) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523156041) (lf 15301640264) (lf 44535523156041) (lf 44535523156041)) (node (lf 991351) (lf 5534689829625983565832) (lf 991351) (lf 991351))) (node (node (lf 1663115) (lf 1032203) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 125351037190230) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 8560262102494514708488) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 589848) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956091) (lf 116555346772020) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 138001460928574) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 6272631660065350516762) (lf 3522875) (lf 3522875))) (node (node (lf 1302683) (lf 1026906483658752028) (lf 1302683) (lf 1302683)) (node (lf 15436726466) (lf 1026922978078392378) (lf 15436726466) (lf 15436726466)) (node (lf 61030076604459) (lf 1130494776941264932) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 7969930285327948841008) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 6040223755) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 737320) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151171) (lf 112156226535500) (lf 5839151171) (lf 5839151171)) (node (lf 141303956185273) (lf 7674521149379438624776) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 81605370723245044590002182) (lf 105557411561496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 94566456410156) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 126452293746774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 8560199054298754662412) (lf 3162391) (lf 3162391))) (node (node (lf 5838659603) (lf 1117009263874179096) (lf 5838659603) (lf 5838659603)) (node (lf 12953575609) (lf 1026943867054456884) (lf 12953575609) (lf 12953575609)) (node (lf 107598678058756990325784612) (lf 1130522262853320712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178833) (lf 828753601907441700) (lf 3178833) (lf 3178833))) (node (node (lf 105563720745104) (lf 112160655638556) (lf 105563720745104) (lf 105563720745104)) (node (lf 99739700883462732043010058) (lf 918839885556187200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307430383788) (lf 1130517866820010022) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539325) (lf 1044949475108126800) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 123151745351687) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 918828887084269612) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 1026932873683042380) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711434936395595868) (lf 828753600028393480) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473609) (lf 102258474123288) (lf 3288473609) (lf 3288473609)) (node (lf 4228276263) (lf 1116987273641803820) (lf 4228276263) (lf 4228276263)) (node (lf 6241755165) (lf 15435874394) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 828759098391920660) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 123153758814232) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 864793387868880954) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012188368994) (lf 1130485979774369812) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3359067) (lf 828755801064947750) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 100344237589254090412032012) (lf 1035933475868033088) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007715) (lf 1130514568956166192) (lf 1007715) (lf 1007715)) (lf 116553869885451))) (node (node (node (lf 79791760533807327459983364) (lf 125351037190155) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 116555346821204) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 936849886690279432) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 1026922976333217816) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 589876) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 126459138850916) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 7969732112650693017622) (lf 3178801) (lf 3178801))) (node (node (lf 51129237069845) (lf 1026906483658653724) (lf 51129237069845) (lf 51129237069845)) (node (lf 125907840311491) (lf 954865382698156090) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 1130514567211335702) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 8191264187117543702566) (lf 3506533) (lf 3506533))) (node (node (lf 125355399856260) (lf 5771788328) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 116556688949320) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403)) (lf 954848892238331932)))) (node (node (node (node (lf 548883) (lf 1008900883859898412) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 13690830888) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502292496) (lf 868424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974951) (lf 828743704423596040) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 85766739034136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 8412670155297269645356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103971162662587912732344344) (lf 136347495645270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195149) (lf 7453223273088327909388) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 112156226453528) (lf 46732801122309) (lf 46732801122309)) (node (lf 864796144299262110) (lf 6040502324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 1130484879457419272) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 828753601236353050) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 85770363109404) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 136351925076026) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288167125515646877738) (lf 1130507971080994852) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 909831590682116158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 102263910105146) (lf 1409359877) (lf 1409359877)) (node (lf 837764100167843978) (lf 15033172008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 116562394103954) (lf 112158642454604) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854497302812229816) (lf 828747002958528520) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695889) (lf 7113867288) (lf 1695889) (lf 1695889)) (node (lf 434227) (lf 11543461932) (lf 434227) (lf 434227)) (node (lf 104576584825608357357895706) (lf 16643981398) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408153) (lf 828744804740546580) (lf 3408153) (lf 3408153))) (node (node (lf 10604437650) (lf 125351037157400) (lf 10604437650) (lf 10604437650)) (node (lf 12953526449) (lf 123153758814260) (lf 12953526449) (lf 12953526449)) (node (lf 130307766132933) (lf 1130484879725854732) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277139) (lf 7969759141945038684196) (lf 3277139) (lf 3277139))) (node (node (lf 123158188490896) (lf 8486457122796149047324) (lf 123158188490896) (lf 123158188490896)) (node (lf 927853687049044106) (lf 954868682575216704) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 1130500274902138922) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441023) (lf 8560199085085080240196) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 112155958018059) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1008900880973856812) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098997070630109380) (lf 112158642618444) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975227999) (lf 8191102041038283653128) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187981) (lf 5771788312) (lf 1187981) (lf 1187981)) (node (lf 7986470935) (lf 1116987274044571692) (lf 7986470935) (lf 7986470935)) (node (lf 53332690034719) (lf 8456585306) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 15435874328) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8265006138411358617658) (lf 14161633475) (lf 14161633475)) (node (lf 16577798375) (lf 1130500273425743892) (lf 16577798375) (lf 16577798375)) (node (lf 3490139) (lf 8560081975002093977638) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 12885934144) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1130534360165761072) (lf 811059) (lf 811059)) (lf 6039994379))) (node (node (node (lf 9664798852) (lf 1138778) (lf 9664798852) (lf 9664798852)) (node (lf 3154468903) (lf 94564040376364) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 1008922871877861460) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 1071957875511640072) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 954868679756480536) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 112156226453556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12986944728738600517712) (lf 136354743648356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 828759098526138390) (lf 3473717) (lf 3473717))) (node (node (lf 10537361557) (lf 7822194192156302082076) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 1026922976333447226) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139051561) (lf 1130493676758532122) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 828759099868315690) (lf 3391851) (lf 3391851))) (node (node (lf 3154452519) (lf 136347495333928) (lf 3154452519) (lf 3154452519)) (node (lf 7449862223) (lf 7114244168) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1130525565817438282) (lf 1728691) (lf 1728691)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 11543863340) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 116555346772008) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 1032264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 7969660047360073564168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 112710479093893) (lf 85767946993688) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 9150539918246993887276) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16644776148) (lf 123152416637014) (lf 16644776148) (lf 16644776148)) (node (lf 3326221) (lf 8191102043237306908684) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 112158642372632) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565935485086) (lf 704564) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789635) (lf 1130494775062216712) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 882806692369694746) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 918820090991411228) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 12885491776) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 1044925281758674980) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 102260621656075) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 15435874344) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 1117004865827717196) (lf 51133264076869) (lf 51133264076869)) (node (lf 1040507) (lf 8559982879317617229832) (lf 1040507) (lf 1040507))) (node (node (lf 1433759) (lf 94562832187416) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1008900881645305900) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 1035951066443415642) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 828752501322055700) (lf 3162395) (lf 3162395))) (node (node (lf 48929945346069) (lf 123151745499160) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 125352782102580) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 1130494775330652172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473749) (lf 855785095276511268) (lf 3473749) (lf 3473749))) (node (node (lf 3422904355) (lf 85767947468828) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 1035933474257322048) (lf 1679437) (lf 1679437)) (node (lf 16040706222) (lf 1130514568553513002) (lf 16040706222) (lf 16040706222)) (node (lf 85771235328024) (lf 8560262135479863541828) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 188423) (lf 116554273030155) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 837764093523214380) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098997070629994644) (lf 116554273046612) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544902529118) (lf 7231916385199915925512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879456905) (lf 126450682724376) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759026647062) (lf 105560230330420) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 69825364451407) (lf 125359358771296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457321) (lf 8560226080294565445652) (lf 3457321) (lf 3457321))) (node (node (lf 102815008792731) (lf 16643981336) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128323) (lf 9150449853951027707962) (lf 46734412128323) (lf 46734412128323)) (node (lf 16577847527) (lf 1130517865612050452) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 936849888703545382) (lf 3408225) (lf 3408225))) (node (node (lf 55528357437477) (lf 94564040146984) (lf 55528357437477) (lf 55528357437477)) (node (lf 130305886822541) (lf 1008918473160097864) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 138003608961118) (lf 2056437) (lf 2056437)) (lf 85771235426332))) (node (node (node (lf 9664798852) (lf 15033171979) (lf 9664798852) (lf 9664798852)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 48934106505241) (lf 126458065109076) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 105561572507672) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 13690830900) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 15436071014) (lf 15101321433) (lf 15101321433)) (node (lf 3408183) (lf 909828289865531414) (lf 3408183) (lf 3408183))) (node (node (lf 86321998758028) (lf 94568469331996) (lf 86321998758028) (lf 86321998758028)) (node (lf 1026932878448541828) (lf 1008908577555562554) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 138001058578458) (lf 15638249700) (lf 15638249700)) (node (lf 3539307) (lf 936849889374634032) (lf 3539307) (lf 3539307))) (node (node (lf 126455515504802) (lf 12482723880) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040730831) (lf 123151745499208) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1130534362313244752) (lf 958549) (lf 958549)) (lf 9328558120)))) (node (node (node (node (lf 1335435) (lf 116553870114827) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 136347495612456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 954875278302806092) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 6124994647185017716744) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7527046280383705464964) (lf 1116978477548142616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1026915279752052780) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189259) (lf 15301640278) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 882806691430170636) (lf 3260687) (lf 3260687))) (node (node (lf 116558702747780) (lf 1026937269984591896) (lf 116558702747780) (lf 116558702747780)) (node (lf 175926223028272) (lf 7114276916) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 1130507969201946632) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293515) (lf 8560172040397571784730) (lf 3293515) (lf 3293515))) (node (node (lf 12953297041) (lf 1008892084880998428) (lf 12953297041) (lf 12953297041)) (node (lf 50032947060803) (lf 8412634137495366893632) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315497005) (lf 134702523793446) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 936859785516154954) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 102263910547514) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 1032232) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726248130400632900) (lf 9150593979034708475980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056379) (lf 7453223270889304653832) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 1026915279751708696) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 9150611975841031946284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321741) (lf 125351439925338) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 8560027921910960783380) (lf 3293467) (lf 3293467))) (node (node (lf 1261056275853262868) (lf 8456454168) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 6644392003) (lf 8456585268) (lf 6644392003) (lf 6644392003)) (node (lf 9003074085041038983332) (lf 1130514566540247052) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408215) (lf 1044936279626416164) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 1008892084881145884) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 1008911878103760960) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 1130531061228175402) (lf 1007735) (lf 1007735)) (node (lf 102258473893899) (lf 8560262142076933308496) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 22541666230281) (lf 6040502283) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907596) (lf 837764095804915756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12618104422856315822162) (lf 1117009263874195540) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 17249018049) (lf 8560081958509419560968) (lf 17249018049) (lf 17249018049))) (node (node (lf 14027202705) (lf 8456142872) (lf 14027202705) (lf 14027202705)) (node (lf 2031801) (lf 5771952180) (lf 2031801) (lf 2031801)) (node (lf 105785658223678075989245982) (lf 1117015860944126048) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 7010456384819777716246) (lf 3260715) (lf 3260715))) (node (node (lf 837755303000948874) (lf 918820090991149084) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042054213) (lf 918836584605384762) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 1130496975025029142) (lf 1908841) (lf 1908841)) (node (lf 3375461) (lf 1071957877524906022) (lf 3375461) (lf 3375461))) (node (node (lf 125905692565667) (lf 94566456066088) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 1008922871206674504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651)) (lf 837755301926486044))) (node (node (node (lf 614411) (lf 1138794) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 918828888023990316) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 136353669906516) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 7969930263337716285448) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 6040387608) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 116554273030196) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272273) (lf 16644030584) (lf 15101272273) (lf 15101272273)) (node (lf 3391803) (lf 1044936278686892054) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 954848888547082268) (lf 6375596059) (lf 6375596059)) (node (lf 1687746) (lf 102263037837370) (lf 1687746) (lf 1687746)) (node (lf 61030211084331) (lf 1130522264061280282) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359091) (lf 7674728336952530599984) (lf 3359091) (lf 3359091))) (node (node (lf 26940786663461) (lf 112155286896680) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 8456454216) (lf 1827023) (lf 1827023)) (node (lf 2007253) (lf 1130534363923857512) (lf 2007253) (lf 2007253)) (lf 837764092583575559))))) (node (node (node (node (node (lf 286727) (lf 94563771711499) (lf 286727) (lf 286727)) (node (lf 57727112241161) (lf 112156226453544) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 1117018059967332424) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 6051198663690790535176) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9150503889449974857772) (lf 12819226791) (lf 12819226791)) (node (lf 53332287234073) (lf 126450683035734) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 8560289124092278980616) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 8456306712) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523358271) (lf 14227767348) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 138002266234954) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935))) (node (node (lf 1302679) (lf 1035913683047710748) (lf 1302679) (lf 1302679)) (node (lf 48933703852101) (lf 1035930177333149754) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 1130496975964553252) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 8191291214212866113584) (lf 3375481) (lf 3375481)))) (node (node (node (lf 873787397950750852) (lf 9328869428) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 102816082649251) (lf 8456454184) (lf 102816082649251) (lf 102816082649251)) (node (lf 102157552558725185994768402) (lf 1008918473160179788) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136904835801273) (lf 7969669054559328321544) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1187979) (lf 4832165912) (lf 1187979) (lf 1187979)) (node (lf 105564995960976) (lf 1008900880974168108) (lf 105564995960976) (lf 105564995960976)) (node (lf 50033349713947) (lf 868438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 5682272796012252938260) (lf 3211543) (lf 3211543))) (node (node (lf 5838725143) (lf 116556688949272) (lf 5838725143) (lf 5838725143)) (node (lf 12953575601) (lf 123152416636980) (lf 12953575601) (lf 12953575601)) (node (lf 107598678076771388835266596) (lf 1130525561388253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211601) (lf 7969741127546529169444) (lf 3211601) (lf 3211601))) (node (node (lf 123155906789520) (lf 954848888681562140) (lf 123155906789520) (lf 123155906789520)) (node (lf 99740291179273090748661770) (lf 954868680159297600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 999917876880851032) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 123151745351691) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 954857684640104492) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530437) (lf 126457528238156) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056429) (lf 7231871349203642138632) (lf 2056429) (lf 2056429))) (node (node (lf 5435957257) (lf 4832264216) (lf 5435957257) (lf 5435957257)) (node (lf 4228276247) (lf 94566456573996) (lf 4228276247) (lf 4228276247)) (node (lf 1826911) (lf 126452293746778) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7969786154746709934100) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 125351439925272) (lf 50029725442067) (lf 50029725442067)) (node (lf 1663171) (lf 7527136375461634375738) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798886) (lf 1130488178797658132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391835) (lf 828759099599880230) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 1026906485403975708) (lf 12013887651) (lf 12013887651)) (node (lf 100344827939109294114947084) (lf 12885770304) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1007699) (lf 1130517867491098672) (lf 1007699) (lf 1007699)) (lf 116557561364504))) (node (node (node (lf 79791760605864921497911300) (lf 7114276875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603593) (lf 14227816532) (lf 48934106603593) (lf 48934106603593)) (node (lf 3219847) (lf 972878683709308936) (lf 3219847) (lf 3219847))) (node (node (lf 3422773267) (lf 102261695397912) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 136347495497780) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966964382) (lf 15301689444) (lf 14966964382) (lf 14966964382)) (node (lf 3375413) (lf 8191093041535610290198) (lf 3375413) (lf 3375413))) (node (node (lf 1279072873654468628) (lf 10469310492) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377182403) (lf 116560715481146) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 1130517865746268182) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539301) (lf 7969930279830390702118) (lf 3539301) (lf 3539301))) (node (node (lf 1026915284114751620) (lf 6040223784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 6040502344) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371)) (lf 85771235803164)))) (node (node (node (node (lf 548899) (lf 1026915279751708683) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 1117004865827602472) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 136347495776328) (lf 123709085573325) (lf 123709085573325)) (node (lf 974935) (lf 7010429355525432049672) (lf 974935) (lf 974935))) (node (node (lf 81000834017446539126980612) (lf 918820090991050776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8486457131592242069548) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 8456454230) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 1026932871938015256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935583406) (lf 123151745466420) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181459523) (lf 1130485978969063432) (lf 7181459523) (lf 7181459523)) (node (lf 3473729) (lf 7969741122048971030554) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 8412553052910864777244) (lf 12819095707) (lf 12819095707)) (node (lf 48933166948361) (lf 12483280954) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176132714901618730) (lf 1130514568150859812) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3473785) (lf 936853188446388286) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 918836587893719098) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 125351439925288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 1008918473160212556) (lf 1744981) (lf 1744981)) (node (lf 9187586568371679461560) (lf 7010456377123196321800) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302667) (lf 327704) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 1116987273641672748) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 1032278) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424537) (lf 6125012668180596998164) (lf 3424537) (lf 3424537))) (node (node (lf 1237138) (lf 7114244120) (lf 1237138) (lf 1237138)) (node (lf 17248559289) (lf 125351439925300) (lf 17248559289) (lf 17248559289)) (node (lf 130307766132901) (lf 1130485979237498892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375445) (lf 828759099465662500) (lf 3375445) (lf 3375445))) (node (node (lf 1335331) (lf 116558702215196) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 105559156768832) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538449985582) (lf 138001058709546) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506559) (lf 7969930296323065118788) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 112156226453515) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 94565113954348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070630109332) (lf 136353133035596) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826975227967) (lf 8560036922513145774088) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456909) (lf 6040223768) (lf 11879456909) (lf 11879456909)) (node (lf 7986274327) (lf 102261695397940) (lf 7986274327) (lf 7986274327)) (node (lf 53332690001999) (lf 16643981402) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 972878684514615316) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 868376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 8412580091001303466042) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 134702523645972) (lf 15638257831) (lf 15638257831)) (node (lf 3539291) (lf 855785095410728998) (lf 3539291) (lf 3539291))) (node (node (lf 29140078338083) (lf 837764092583575592) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306155323589) (lf 1116998269160849472) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 138001461477438) (lf 679987) (lf 679987)) (lf 9328869400))) (node (node (node (lf 9664798852) (lf 8456454155) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 1008900880974020652) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 123159530176596) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 7453367386077380771848) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1026926274868150296) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1008918473160097844) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348696) (lf 15301853284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3506485) (lf 7969786155846221561878) (lf 3506485) (lf 3506485))) (node (node (lf 10537361549) (lf 774704903586414620) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 102261695627322) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500509225) (lf 1130494776270176282) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 855785096081817648) (lf 3441003) (lf 3441003))) (node (node (lf 6912548903) (lf 8456142888) (lf 6912548903) (lf 6912548903)) (node (lf 14027448523) (lf 704584) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 1130534361910591562) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026906483658555403)))) (node (node (node (node (lf 1335429) (lf 94566456066059) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 14227767336) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912791199888) (lf 954875276960628812) (lf 114912791199888) (lf 114912791199888)) (node (lf 1693419988264583272) (lf 8559955857719852957704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 112711552966797) (lf 1026906483658555416) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 954857687458938924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16644833497) (lf 15033172054) (lf 16644833497) (lf 16644833497)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747794) (lf 116554004594712) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015844126878) (lf 136347495612468) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789603) (lf 1130496974085505032) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 936849887898239002) (lf 3342661) (lf 3342661))) (node (node (lf 14966841503) (lf 954848888547246108) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 105561572573248) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1130534359360454692) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 972885284000301124) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 102263910252602) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 868392) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 112158642487372) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007723) (lf 6125057697579801018376) (lf 1007723) (lf 1007723))) (node (node (lf 1695903) (lf 954857684640038936) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 123156845821996) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 123152416637018) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346057) (lf 125351037190168) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 15435874356) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1130496974353940492) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 936849888569327652) (lf 3490133) (lf 3490133))) (node (node (lf 6644129827) (lf 1026906483659030556) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 12885639232) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 1130517867088445482) (lf 131407076245678) (lf 131407076245678)) (node (lf 9328459800) (lf 8560289157077627813956) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 319495) (lf 14227767307) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 7527109346167288709164) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 1008922871206690900) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902529086) (lf 7674638242969750470664) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026940553) (lf 7113965592) (lf 14026940553) (lf 14026940553)) (node (lf 1573049) (lf 12885426228) (lf 1573049) (lf 1573049)) (node (lf 69825364451359) (lf 126458870415456) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162411) (lf 8560262109091584475156) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 1032216) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 1035930175722291258) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1130488178931875862) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 972878685722574886) (lf 3440993) (lf 3440993))) (node (node (lf 55528894308389) (lf 1008900880973791272) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062963875027697860) (lf 13690830920) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 134705745166440) (lf 2007267) (lf 2007267)) (lf 774704900767711243))) (node (node (node (lf 106507) (lf 15301640203) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 94566456295468) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 14227947604) (lf 66526426882073) (lf 66526426882073)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 112155286896664) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 1117004865827602484) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321425) (lf 16643981418) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 864776894657495068) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 1026922976333479994) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644907238) (lf 1130507970409906202) (lf 16644907238) (lf 16644907238)) (node (lf 3285391) (lf 972878686393663536) (lf 3285391) (lf 3285391))) (node (node (lf 15436406946) (lf 105559156588584) (lf 15436406946) (lf 15436406946)) (node (lf 1695947) (lf 7114276936) (lf 1695947) (lf 1695947)) (node (lf 958517) (lf 1130525566756962392) (lf 958517) (lf 958517)) (lf 102263909990440)))) (node (node (node (node (lf 1597579) (lf 116557561364532) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 123151745499176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 136905775456441) (lf 6493929528659879837704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7527046286980976582794) (lf 85770362912792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 94565114232876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189211) (lf 125352782102614) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293455) (lf 909828289194442764) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 1035944469373550616) (lf 1237015) (lf 1237015)) (node (lf 21475369022) (lf 737332) (lf 21475369022) (lf 21475369022)) (node (lf 55531981545509) (lf 1130511267736879112) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342667) (lf 8560226083593100328986) (lf 3342667) (lf 3342667))) (node (node (lf 15100780689) (lf 10469572636) (lf 15100780689) (lf 15100780689)) (node (lf 58829979623499) (lf 8486421113790339317824) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 138001058676774) (lf 15906676941) (lf 15906676941)) (node (lf 3441021) (lf 972888582535184458) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 105559156588555) (lf 10000343173) (lf 10000343173)) (node (lf 11068262641749675245580) (lf 136347898544168) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726248130400632852) (lf 1008918475173527628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 7969732104954111623176) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 94565113888792) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1026915281496997932) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 15301640282) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 6494001592850987663380) (lf 3326235) (lf 3326235))) (node (node (lf 10330573011789929414664) (lf 1026943867054456856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1614019) (lf 16643981364) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 7969849213937586257956) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 10469720092) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 125357211287616) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 1130534359763107882) (lf 974947) (lf 974947)) (node (lf 102263909990424) (lf 8560289163674697580624) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 40134926016521) (lf 9328869462) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 102266124582956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151126) (lf 116556688965716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 855785093397463048) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 864793387331960856) (lf 1204243) (lf 1204243)) (node (lf 16644571321) (lf 6040387636) (lf 16644571321) (lf 16644571321)) (node (lf 15034212558) (lf 136354475212896) (lf 15034212558) (lf 15034212558)) (node (lf 3309867) (lf 8191048005539336503318) (lf 3309867) (lf 3309867))) (node (node (lf 837756402512576650) (lf 954848888546983964) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042086981) (lf 112162668904506) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1130500273559961622) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 7674728331454972461094) (lf 3391845) (lf 3391845))) (node (node (lf 125905692565637) (lf 4832264232) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062963875027648652) (lf 1035944469373550664) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023635) (lf 1130517868430622782) (lf 2023635) (lf 2023635)) (lf 85771235688476))) (node (node (node (lf 1155211) (lf 9329164394) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 14228111444) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 8191291192222633558024) (lf 3383707) (lf 3383707))) (node (node (lf 29138736029715) (lf 123151745351704) (lf 29138736029715) (lf 29138736029715)) (node (lf 1126002723126591642) (lf 1008922871206674484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17248821465) (lf 137997837049864) (lf 17248821465) (lf 17248821465)) (node (lf 3440955) (lf 8191210135125922136086) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 85767678754844) (lf 4228112407) (lf 4228112407)) (node (lf 15436726466) (lf 123157785346106) (lf 15436726466) (lf 15436726466)) (node (lf 59930564976683) (lf 1130525562596212762) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 7969876242132420296752) (lf 3391859) (lf 3391859))) (node (node (lf 22542605918217) (lf 5771952168) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 15033172040) (lf 1958095) (lf 1958095)) (node (lf 2023543) (lf 828739306377019400) (lf 2023543) (lf 2023543)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p27649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7482886fa8db7087c36d87850da2432c895c53f0b6544a630484d10cb1449e15782bca24b37741f58de4a247020431e822d0456008405a9060a24306bc116507b830a42a20c6c18d20f54476040863d2239447e040863d005600b469d8d53223b03b40b8815ca2370acc18582eca0e7033483951198516445e1fa85b4a227444c4ec51159ae216146bc5113a16641fc6cf81fd0406362c8808d1a9ff73fec68844d78296135c6bf511187ea02ea887c3e921e544362698d68a217063c18b510984123612883c28b0b69361e2fb8d86a20b02dc2da510387c216d26c3c2af21dd1b3680b86cc9a67361c6998d36a20301040d650f7a02e36d2331c05704d6029434b86630dca18f487b50ff818a030468550fd83fa080c6894d87847608d46c34193832604c2342c7850d0943ee80b8d20a1bf015c10190dea1f316146d150f7861e0c6414c50f587d643ce80b8da2a1e3032405250ef857a410c17650ed8f521bea875c0db09fa06aa85ec0c5018242f41e58d0aa1d302dc18b50e789ce36ea872c4571911438e0b0814e9a6708cc69950e1807e06b286fc02d00c543763cb868ca1b741dc14b4fe78ba219147f3877ca1b319fc32c50d78be219fc82b50d59fb237ca869c0d12157011c04c466b80fa434c02b81931fb236ec31e817d0cd642aa869c0bd018a030468b90871a6d19ae0c98fd91b7612940be807d00ae41ec1188667014a02f406280c11a2e34dc03790cc8ccf08c403e80570c7a1a6434d86670cd61adc38d86d103e2002c007906d062e053c1d280b102c20ed4044809f1a6d1b366d18d212196031436650d1814a0234867c6970f2a1a2a866c07f007a0262037c06f0d4300f401f817487970fbc1e54675814a19d435050cb836607c21e5c07f07954326010822ea18f0a0c11750c587d6430e80b8dc4a0f7020483d400780f608d40608006a183405c6bc46d7808201c2003c26b052a41e4372800700aa198c6ae86d7202e086c2c28d64a17f01e403d8d70a17b03240628d22a17735c40bc8d5ca0e701fc0b990728d4b1e5435250b983ae294283ac063014a41d434050b7850e07ca85ac7770d7542ce14390b18c7a062418b50af8c7a0c8c18750ad85060c5a855d07906320c3a854c16f212d429e84d90a0a14b1e5c35b50a18c8e18f412e826101060a0c85050a384c242860dd822ea13f1adc84ec7970d31426e0c490998c7a09f41938312a12f18f484ac08102b5424e331868100c5424631e83168197032c036508f831e4182846c0eb0255422e1da83a4a11318f4841c08321050f2e1e583b0a10f00f403650858f561db63ce876c8ce31b4c05286710d3d41ee31e907aa1070a0c115508189ca37ea0f4d07f1bb1078e0f1801703d141fe31e907d864a0c3a83dc0f302bd41e614a9077814a1b9483ac7950d2d41ce0228098a0e30fa4837d0171bdd41b631e906b815202ac18b5069837207ca833c33f0701419600c802503c11e9e30386570cff1e9c33f87998f321912831c8b908e622d2830c63d20bf02040af4fd987fa139a188c6011fb10c3e18880b5061d1be605b83128cfb19f437c467785da1bec37e867f0cee1b9c3c386f5057a185c10082d0a087410c37d41c5838607142f7505d8bfa192a82dc4bf09dd41660a48166a0af180482350558f121ba63ce86e88cf31e2c33c870d063941263318725081513c632284f120921e6a829c1bf004d414633f8708a09f182c32c504d8e121bce3d486f2a09713b439890498f3a1d52823c6350cb11bae375831f0cf21c32822c7a720871ea43735041857e403e322900f0dd518662f88618a07f048c16947818f0217423a2c6c50e671e3439946b18e8a1ea4360467b8cf61ac281ec06108ea389a81dc7a90e8940e633c86f705a540de2e887490f1a1e0281ac72f0e771ea439d50338c7a0bec17e82b5045140c6362902f8f1a1baa816c60f08e240ae091845ea0530a0411450278b3e0da41eb50258c2a408e276841b8f161e343ab4413882602b420d50218c160c1c168501f8bea119c20f843ca03b00540118372837b06f40dd82fea0370bec17f808303760a0c1145019868e0eb280bc08507ee0d1c1d946318cb618c2366c2970d9a1e5437242ff8c7a0bfa80ac0ad016e069a354c7770d5115361bf85498a9215342f750138166009a808c6450ec2403e3c6879e837f06f40df85eea01b021469383f90765402e20080baa013062c27050078c2218ba802c0d3030e069a0d6c0d300e106a60d680a90351400e2fc8630a00318f45c54fff81aa01c27fec0d9065a0a9a1d6c08507ee0eb2280c5010c953fee69084a51a4d3fe60d281a71fef197c3254ff1810a0d047f844e387e20cfc1bf44df89c602dc26f4ff587e21062272c18b07e713dc1f984e49fe7035c0374ff187920fbc1d64fef87e20df27f6c5e50bb2192a7f5c4b70c720e7c2ca84a91fd319143a28fe78f521e627f2c5f10c2e148c7f1c7890ebf1e743af4fe18bca17647efc5a30c953f7631c84b7073e12ba7edc4b309553f6630b86571faf1e1c7eac7a90f4d3f4e2f8860308ee18627e8c28903e53f367e68c6f1f9f11a464b4fcd88de11ec62d4fcb8be215bc242861a9f9317c430286189f8f10a421580269f8b165c51b4fc38c760acc18182ea83f7070414081fa9f8312cc31c84c9084612a230ac5f10c29) (ReplayFast.packedGroup 6 0x19c418d80c5017e452c6af4671816e0dfe29f8384863719c40f842cf800e02dc05a8acf000e062c6b481851aae02d480b8d65094a161466686532162358a164c0b5015e18f40d781b3045e3572003d0f30596001a08fcdaf1afa362a003d0f30636001c1018dcf1b860cb41674007863643cc08f80b50316458c1648dcf000e06141bf8d768da716146d8437fa02e377425289f6800f06146bb807902ee02a405a80af00a618f40cc832d228e0314133915d1bca0fb483c8231045636c400382331a7642ac6c6431b816a42c2164c185016a45840c582c9216235da164d161063243cc05a82c9040642c4167c0a9016a0a9c6e142c9816a45848b1831921e602dc6e091572262039403c8177016e014c1648ddf018e0f9405286990d361e5c3c286650d6e1c6c36881f10a7e405c6ee84a5029e0584167833506fd0b3e05480af00a600441d2802900560ed404d8d3a85930b3c164913101ca014c8ad81f10da61d4c80b8ddd07d2129418d515b816e19be29f83828637341403c817700a618cc34f866f0d7a02940a780c502c2456c18d80110e160cec19e877f8f3a1dfc2e8515784ea455a8b1d0b11bc5458616590f2a29f13f420c50f3830a02d46b790b1031636846d3914f22a2129487951518c7a0c0c1838b7ca29f02d405b9151229d2ee631e8bb906162d2a8a8c18b1b4e02d48588da1030a35bc31e865322a2366417388eb02462dca8a8c18b1b4e02d48588da10ca609dc88781851ade01e40bb80b7015e014c31e822f045600940dd8231076636146d184a51772367c1968d9b018a45428afc05303fe00bc031515d816e02d42da515b815202bc014802b006234ec8ad8ddaa26302d4057863d035e06cc898515b87a2026a8acc26f04ca370a8abc5b51bc9455605b80b507d637ec2abc5570b6d454e2c28deca2a3082483c514f8b6a36aa88ec02b005a34d488e8d48a29b09dc6df507187da41c28a5d12f1a5d45261f490171ac9451e6e182cb1abd427600880a5213a19928a2c69f04321b7e3a986dea287450c6c14d7d837635f28a1c2e71b7d45060dd825ca27f09e46cc5137830e04b2897c07f0c7a091c115512d84fe16d2886d0cf014943be023824b213f06ec0f0505185ce029484f814c9b8318f41874d8181061d1a6bec63d010609141164d758d0a1a3a6a8c2e7043135362598423099212aa661c0b51985351e03d821895ab17c456a4d4585220c82696c6470c7a098412f8cfb84f208ba3a3c63d0e8d1bf63ce86fc998702a41534ca181b20a9a5b7c3f116cb0cfc1be46938dbe1d4c349425180fe033c12890aa90ff1e2c38646758cea1caa3a3c1c1050208ba36ac27b03e5196630b85d58c8a1e243ce879a832b1dec36a415b8e8e19645e4912f0c8e056c6a3818d030a41848548d45004234b41658d511a920cb40f982811a9a2dbc6a5415b832a1964185887f179244bc51b863d16ca06340c290612152056c0108015033a01b42ea8ca1065a346c09991369943328468780611821328632381330596342c68c8d1503e60a0468b8b6f84ba08d48964b65832a19642ea8b6516de048c0c38d5696df19640ca85d502622d940918d568e8f18f43a3808101da05b40ae4b65861632aa3a3c1950cb22f248978a37025e355c2ea874721c234423a3c1371aea35f41968d73041e360431382dc8bab0c2c4a9412f81d604ba0cac7470baa355c5b28d7f032a04c25b2c63d16f2328480045d5831a1d1c80086590baa03b483080b5016e06446b48653159f16d46b545d58e8e06342ea85e5159e113c5b282dd226d2d9631e8b792002123c5b784df22192b3e31e8b65031a1d1c6a28acf0c7a042447347478c7a239c0918b6e8cb328dc32c8cc31aee373c16b832d0c7a2b3c3238dc30e8e06148548d8d04c2074c52e4cc38c7a28dc1878cfb031e0c5c143827d20fe330c6cf8dc103fa362a67dc3251ae932862698b6e95ab180430b4659a0a218cc31e82b30cb20734650830f1a0a43bc56a4ca18cb232846e78cc39aea062484d908f2152008400a90a103c132861928659146e35dc3a3832d1b851d1e04086470c7a0a3c0c2815f02b642a40108015033a0784036825d1a3a08bc10182811b411bee3d586778f3a1d1a32cccfb0c160acc51b86330cee45042fb82ed0df61bfc38287a90f1a1c4c37386f70f620af416881d703de328489f8658994318cc82785d50bc6191c8a291431986134c6505145997a134c64d51438ae214da8a0ccfb0c66450482791430f55450658e84d3162519de3058a370c6617c433b91410c2e1e248a1c79d0dfa446a8a0c5d50bc6191c2ae856b0a6e2cba33bc5f1056619da67dc2b3146e18cc8a08cfb0be2181433b8b3ca2830acc59e85f7146e18cc31e82ed0df61ea437391411b9e35d40c78317050e09f459e8d9f1b8207f415e51418baa178c32385e5167a254c15e82bf039a075c07e810919d631ec29b8627089d414631e8319061e33e431982b305da1bfc3c686f70df61ea43738d05146e414481081fd057a2ce289fccfb1996134c654513d8c0a185c168820506391e2e3c6878aa2771a7c05251399aee06346b151379ac206346ba51358e821d6c3d747318f3a1cc2899c5f7055e0afa898c22f1b612f2618c8bc9060e4002897c63d17922d4a896c63d14ba0c2c5634bc986060c2c5e45051a236)) (q (ReplayFast.packedGroup 6 0x6ec18d8d930a861504162823d1fcd051e04186990f2e199434b87950d160b1c03c80530c7a09e4897822b045e350411881af00560b94045839d028e00425c5d07f1b3d15f6042857c907b0d042d7c0cf07bd15f61f780dd01750dfe0f48de4858f405c16342e58056023a163c4a507f641c40be80791bde0b941638ddd050e09f469785ae858f12941bf8db507f637bc683849f0946001c319863d05ce194c5c5857d0b060b1c098916486ff0fec838807902fa0b941318053094a09e46e280c51bde0a0c6ee8653017219bc052869f0ea61de42d842e585ca0fec2528def000e18f41bf8b8f107a358a697c0c51a5d20f66da863d05ce194c41e8dd581b602ea5c7c3f105c91b6e05682a686ff0fec2528def20e205f403c8b8f0db60dfa5c7c0c5017e37148978d3c85cb0fec2528def093e128c838817d00f237a40638dd505ca36d46f08ddd050e09f42d7cda31b8a080c33142e5a0e201e40be8de9018e014c13180a50d3e1d4c3bc80b11bde341c319863d05061d1c13c8ddd1b46371432982030b5e2e3c2d890db05ca150c2a085971fcd37562528de9018e0fec6f7907102fa01e4003863d1bd60dfc6da8dd51ac50dfe029863d01061d1c1178da3004a06bc0dd82751b1e07fc1bf831a9bd712941fd80070c7a1b6c6da8de1062e45326f0c4a51bab37bc17386530c7a2e3a36dc0b3094a001c31e8747045e368c010812b062e45941658ddc87f7405c6f583fb00f2014c6f68dd507ea4004131827f05120a2c1428dc91b4e378c6dd80c50366080c0bd8de107421b6a6f0c3f500a63782800d1171bab37ac6f6807900a637cc06383e30aae02e4131827f05120a2c1428dc91b4e378c6dd8203036605ec6f04323864637526fcc00721210876029863d0e8e08bc6d381bb04e608746c94deb8aae12940be83fb00f2405c6f54df7818a02fc69c4deb850a0a2413f82630172014c6da8dc51b46031410181b30c7a16cc29f831b09aa2e3a6f0d12b0635358e18b8ddc9a5f426c6e245b78c8e18f4041822b045e02ec0dd8d2e8aaf0ffc2da43fb82960fec2ab828b0b6e378a2abc0070c7a16dc18b8de287f7155c1fd828b22990fee1fd8d629acf08cc8894d638aae1294003863d1bba2dd614583168b6f01e431e82e71b76020c3a3828516ea08bc6d38ded035e06ec1398d9303fe16dc88b8df28b6f014c06383e3063614fc1ff85b687f70fec2da4557894a052c03c863d05ce452c0418747050a08bc0d781bb16ea445c2ab4d2f81a209825bac63d16e7020c142822f004a0fec1d9455780a637a46d18d8f07fe031c1f2827303fe16dc29f831a88b70a142da421d814a07fc017869b0d0a019a003c0b5016e061410e80bf018e001c6988d7b079616d48554007816e02d431e81890316405c22d85b5000e155c6f18ded1bf60b9c1644557800e116c80b81890c7a155c5bc8b7d16e6194c8a44b7388b618f42ab8b7d016a02dc10e80c70b6a061c6b58df516d6115c2688df909fa2dd22abc007016a02dc2da845b202e06240c382e71ac637946ee85850aae43946f04557831202dc10e80c7000e0b9c2ab8dde800f02d405b80070b6a116c0c581891b0236c46dd8dbf0ca62ff41be8383067e153c6d983911b79116e10e80bf018e02dc80b818b0312061c0038d81016a18f48a6914b08b60b9c2da91631a5e37b43298d671bd6115c5b94d67816e087406390171a5e155c6f44d2f831602d405b8007043a02fc06385b522c636048a58189229a0b9c0c3845b0c7a12942c28d2f1bee04dc4734d2f843a031c0c58df3016e155e054914e88b7459469783cb1acd087600380b7016a087480b8557215508760c280071b0242fc0bb80b7016a014c10e81870312062c8b09155014a1a6434e87970eee1adc36c871b0ea2155c22d814f21e6451a22dd0170c66459c8a9900101ca054c17382e91a0a378c6ee858507560ea4666800f06760cf4262864d08b6086a8a9cd6b22a637928b3c6331a0636c487b8d5d1b7636fc32984591999454e07282e702a543ce0a7815101ca0b9c6b150019ac635941d183aa8c9f194c8a9421d830a001c6c090bf02ee02dc05a8053030e06240c5914d22c2452c8aa82e7014a1a643cb86b70db21c6c8ae901722c6459410e80e5029908761738633097206d46f68d070946194c8799000836b12e417386330c7a161425284a707462e2c10e821f074e342432781b4a2cb35a42528d64a2c737ec252906ea2c3458413782710aae37928b0cd811b62155c26e515b866a0df28abd0f707d636fa898c4dd2261455605b80b50b6a41c48aa8670a29b378c80b84a51bb9452e87b84a51b7545262c28ddca28f03946ae51319b6209c46f250f38afa160c16350b1816a0a8a855c0071b0206142bdc15b222a360a1d5c58507551376137914c836f1a1439441b5836e06d422dc59d1fcd0e8e13782e7001a003c0a983a3043d0b361198a62858f0b341638fe688b3194c07284a50b0215ec0a9814f09b6137417284bf08b611647f34dcb8d2e02926e0d15904d236c26d7c3e92181362e2a58dca9ab30fa4567d0171bb927de4fb827504ee36824fbcdab04e63792338d0171bd90b3e20c8db6859316145bc4007830e062c003818502ee02d405780530c7a355c6ad8d6900f20b248a482cf1aba08bc01281bb1ab207fc8ae8d6b04ea) (ReplayFast.packedGroup 6 0x139c164c63d1b7637ec80b82e7059237b2174c07900a60cd4074827b22c2029434c87970e3636040a386330c7a0cf41dc8d051b620dfc80b82e91bb90ee619a80e904f636040a38145000e18f406c80bb106e21c43299142867b0cd45c780e8866b03a413d80070c7a0c5c19a433b999a32dc2688c88866b0cd41fe83f2866b03a46c083ff2262051c03c80530c6618f405286990f2e1c6c2c38d051b620dfc80b83fd1bba378c174c585066a2de466683a906760cf4174864d07720eec7f3458781d236041ff913100f2014c052869d0eee1d4434c87970d6e02b40a380070c7a43cc22c858705ce2dea2c3c3fd1b7511666c080790c6618f43298b7d199a136c17384e921ee340c22c8d5d025a069c06f90e287e705ec0be8de281d303a408fc007213103a6074811f07c244b4167d0172249047e08f80e91bbe001c16783f31bc50b3e08f80e91bbe03746828da1028e01e400380530c6618f40be82cf225a27dc1bf80a50d321e5c35b86d90e36405c6ee857f017609e46d881b30b0a0eac5bc8ccd04360ea4006833b067a0ba4326859d029e13147f3457f81061b4c43442cf823e03a40edc3f11bbd03a600380e907c2139c0ed90711bf60fac33841db87c244b2074c3fb023e051c003863d01d244b40ed8da71b4a36ac32980dd16fa21c405d82e7227d076e0bd807900a6047c074912d13ee029434e87770ea2051c31e901703b60b3c1738b790c9e2df2167c007059e0e766f98dbb01ba4532167c17b028e001c329887109b613a406c80bb04f20b3a0edc17b00f2014c05286990f2e1c6c36c86b7028e18f46fa839d20de037417381b307460e9441b815104320ed404481610462027c6a140e982f6047c0a3807900a618f405980b907fe27dc05286970f2a1a2c34086cb07e237cc6d28df50ca62df41738db71b1635f4117822b0056364400b8021035e08c40ff915f03b6022c0828161022a3552073cb7d02a2054c1d2857f0b0e194426280e901ce3f9a10ec7970e35047e08f8007043a139a8a6c08304f202ea8a5c085076108761fe811f828e01e4029821d2292047c6f1817d202e377489689f706fe029434c87970e36456c19a514987ca0f8c338411f843a051c003863d225a27dc08f8da71b56194c5be887105ce366413c90e581b202ea08fd01700f205ec02980a50d321e5c38d81470c7a047c8ad90e505ce2df48a5817b00f2051c34c87970d6e0b9c0a980df000e44be0969152a1cb1a743bb87510d321e5c38d817b028e01e48a4839c823f405c34c87970e361adc0bd814700f218f408f912f05ce2df40a8816121ca452e1d5914aa1cb001c8728dd8a25f405c34c87970e36051c03c839d228e44ba08fc6990f2e1adc34b87950d0205ec0a38079000e014c002800d00ce054c0a781ff05ce058408f90e581b24392680c053014a1a5c3ca868100ce000c18d421d828e01e40298633016602e41f0821d1bc634140be901707fe37744fb837f014a1a5c34c87950f2e1a2c35b86d90e360cd4002800d001e0cec19e81531a0236c41748585199a086c1d4864d0b3a0ee47f34d018c7a08f41158d3b04620ef4047433587560e946d883bd047a34ea10ec3e1028e01e400380530c7a05ec1ff89f7014a1a6434e87970eee1adc38d8751202e340410e90f3066a452417383ab16fa452e3298deca293100c323912f0ca6136c20383a5186e43dc11e83daa25f37b46dd83a5047a0ef46a0433580a6051c1ff83e100f205ec4fb80a521e61a643cb86b70d3e1d4c3bc8335001a054c1c0853f061616c2879c6990f2e1b6435b817b00f241bc1ce83a3225d34060bd83e100f218cc6808da71b4636ac3298ccd08b204c46ad421da02e1a643cb871b028e43cc897821d228f194c668421d82f60f8405c80b3028e01e410e512f8d321e5c38d86b702f60f8405680b3028e01e4837839d074a0b9c1da83b7077a05446f38d4302c2012404d421d843a37b41d58dbaa1e71a643cb86b70d2e1e54340817b015a051c03c800700a60014006806702a6053c0ff82e702c2047c872c32d034942fe69d823d1b6142ae883837ea0ff13946ef5001810a0eca6f5c26b04ea366a263c4e5098e43526f2c27b017537862728dc69b2713946c5cd3f047a36da6b1cdbf047a350a684c2e70b0a2e22683c38b081116be04283b306820ec4323827b0afa16bc05d4b8f84f616d251cc0530a7e0c6c10182071b151d1e05680b90545198e2008543851216d22a0c4012259135e00384e6828f051c1fdc0071fb10e766df80830e8e36ac003863d04f208bc01082cb025635aa191c26904e6366a189c007058f10042734147a02e0fec1638dfb1bda051c06280bf1b92350484d8de3047a36ec2c282e70c7a2e2211ec279225d051e1fd82c71bf637b41f581471bc606d46dd8585047a42cc6d3423d87f60b1c6fd8079028a18f411e8dc9040628e433184d713e508f6003863d04fa0c8c18941b5800e18f4856414787f60b1c6fd83eb00f2014c0bd8277014a1a643cb86b70db21c6c0a38d811b76161417381b5043e002c0a6414787f60b1c6fd83eb00f205ec0298277014a1a643cb86d91b4e051c6dd858505ce06cc10f4147858e369c1fd8dfb07d601e40bd805304ee029425084a7028e3724101823c858b183c7f3423d810609dc68486330c7a436c118822d035e))) (q (q (ReplayFast.packedGroup 6 0x341f080070052356418dc4e71bc500a601484e5067a18f40a381b505ce0c6c6d3820313e10cf6006831b221e080c0da82e70c7a051c4f84335846a2962014c00d0052001c80b8de907d2435218dc0e9001a001c86183e908b10c5e8a88bb8836b00340148007036a41c4189908107d6131c3384313801a00a46fa83eb05d3405c6f441dba18a37320dac00d036a43dc1f483131b7506d61f0845a82a3371c6d682850b6d00360748147077600340a881e921660ba40da858700b3014c02c863d13e2289c51185a9042e161436641b581d200340a890b305d207a41dd8029028e01e40a2800700a606d40ed85a71b32080c5138a230b5243dc33590bb014a199c86d41db800e003431e80b9062d06d60da8db682a30034007c28b1bf100361dd802901d2051c03c80530d3e076c6c08dc1014a1a643cb86b70db21c6c0a8831b066a377c1bf90171bba15fc2c283ab0752003400783b5029e086c0b08231046a34ec068809e866b0b9c1dc431b82a200a40ed8d81028e001c6df8db10c9a0cf214ac54f07050546014869f00f2014c1dd80e903b636046e080a50d321e5c36c86b70636054414a8dde82a30a24014814700f218f4173883702a6054400580e102c2086411882350466445c6aa8d3f1b22150c02580ad01310c6e6c08db7052b0fd42a141db80521a7c1dd814700f2014c2d789f7014a1a5c34c869b0f2a1e5c3c286e50d6e1c6c36881db052a377c6d0837f202e080c6ee90cb075614fc19b84e31bb50a560a389f70c7a0b9c5bc9017052a43e46d5429580521a7c03c814705ce054c06f863d16fa001c02982032196193c89741db80521a7c03c80530b5e27dc1dd80e9028e001c14a8ddf03b636846d890170b6e080c6ee80ab0706029434c87970e3614fc365831a852b16bc0a382951b560fec6de429580521a7c03c80530b5e27dc1dd814704060cd42d984d7052a02e4337464f8c7a16a45bc8305053116ce2d7802901d2051c003828d1b7e19341fd82c90ca621c46ea43359b6e37d414a853f06690a5604180a50d2e1e54372863d063606bc8a8822d04620a5226bc083077618f426b822a8b5f00a434f80e900f20ffc2d791590b66193c5c78da08c9f01e402980a50d321e5c36c86b707fe0eec07481470c7a0b9c41b815302a2002c0b08219046208d411988690c9d16ce014869f00f203a42d7915907fe2e3c6d245af87fe16bc22d8db08b5f16bc014869f07fe0eec134845b21ee366403c8053014a1a643cb871b07fe03a40a385b50b6602ac51c86cb882e003c845469f82f641fc1f9464f9a6a434c6c245af877600a431e8da51b6e377c1398083050a08ac0bd84d7846234121ddc02901d2051c0038dc70776135c6e690c307e2169c6d6858514462fdc03089388b4f0a0c2db44d787760c0401480e91b8e169c1fa90aa877700a40748dc71a020fc46e18dcd028e135a014c02907ce0f8c8a4831320dd00a60a3802921660eec512858784062e2a1ddc0e90d9600a41dd81e888b33f646e443bb800e18f41dd90ad1b590eee80b8dc5028e16ba014c6cb028e001c22c80291b02193c1dd833da28e0cf21ddc6cb005236040a3864f028a0eea014c459000e161c36589f70d3e051c03c80530c7a00a41bf8da10c9e0cd410180830a7e436c18d8231224100a636589f700f2014c05286970f2a1b9434f81470c7a00a48a38cd116f60c1414c820307f6369a014cd0301061b2c4fb807900a6029434b87950d021a7c22c906f1b56080c014806707162d946f3402980f2014c05286990f2e1c6c35b814700520014000802b074a053c6828d43076a058411880a09a07116400384e71a05116636581471bd63604898864f02f61162327c37f1b62405c327445980f2014c052869d0eee1d4434c87970d6e360405686cb028e051400383fd059211641dd4deb87fa0fcc0a386cb0d3e405c4fb80b9016601e4029863d1bd60dfc6d08ddd0406332486d8585046208ac6d84deb828e1b2c1fe80b9016618f4681822b046234146d58dbda28e369a682c07900a6051c101915120f1340e3658147028a0b248a383bba2860eea34fc0e90d96051c6e18dcd1a0a135e26b8d028b63029434f87530ef2194c2d84d0581d2051c1fe8d03a28e3722365c0070c7a2dd436586d387fe150a365c00707fe161c68083ff01d201e43658da108b6099c5c78db08d97340413486d31a020ffc2d985b5050a1b2c2a583971b79340607480791b8605ec1ff845b0a8636b46cd8323171f06cc434ca390b651b4e17383ba8d9701e46cc820322563402327cddd0b5f161466443bb828e0ee631e8b7a866b334466485a919890ba64fb8deb03d103a60a3800701d2360413d82e907c20cd42da83bb06fe0fac1dc80dd017621c42d58868877741c40a38007098e0b221dcc5af1bd10cd61f083e707c6150c83742e981d209ec003863d062e0ba4074827b1b02051c003864d0b6a0eec1dc83350c9d0eee6ef837f01ba15f41dd80ba866b18f419a464f9b7e36c46db865301ba21c405d464d87fa0ffc326864f03b60b24328c63d05ce194c5be464f87fe0fc46fa464d87e236da19ac2e716fa20dc32980bb01ba37d2174c007066a0ba484d858789ce0fca174c2e901d2001c13d909085d30cd4074800705d2150c1dc8fd91bc50eee2bf8ddc877336040a38007067b) (ReplayFast.packedGroup 6 0x5dc02e8d771af234446b7807d00ae09cc8ae857b1b0635f411e822b045e0fac6b68d310462005c01a82970196030c0744297800e34441de80e99fe635ea02ec05d1b9e0cb416b405d81d2368c164805c81d301bc0c582c901d201bc05a80af0c7a0a5c11782cf043d0a5e14b81508593061c03740e9a2ba01be037800706263442037c06f000e0c4c68e406f80f20b2431e806f010609e41158231047a35f40bd831b0626001c0748d20863703741f880ba862701bc041863d04f20b3c11740e9800e34ac1f58d1500ae03a2174c4231fd50b3e06a8146859301bc1ff82790b69051e00b806c81d3001c68a8d231a26342c1398035077a030c065d10d011d01be0038131028e15ec06580e91a3a373c06a832d00de0692074c2cf05ce18f416480e916f20ba42c2839c81d3139c07442c987fa0a5e07482c9062e19441968dd8843f001c68a82cb1a1d032e09880ca828f04c40a38d77076235ba0a3c131019609fc0a38ffd1b9d051e2a082e7028e459407482cb1b45051e31e831716d60cb447181231ac103a68b284a50596369a073c0071a2a343c1658d1c819705446d84075800e18f468e8d211a560b9c2c28b791fb23fea031c71b0db21adc25280070c6618f468a8d1d19fe06cc17383a301ce087a02cc69d0eee1d4487380071a2e36d46df83eb1ae236c432984a509b613a40379004801f010c03a400d807a032a003d01700b2001c31e80e90102057c01090c70c7a03a4040800702be0054010806300b200340ad800f075642a4850911303c234ca08fc7770d45003e007805881d30164003863d215a0164003863d16ea0cf2031c11f00b3018c567800d00c635dc31e8081000e057c010815b00b236846c08db10b0a3f441bf405980fa003403191391aee18f4040800702be03b46a98133212e058402c80e9223e370c86f86830f2e1a340a381811bc641fc8548d3b077a02320a3c05900c6370c00691391aee18f4040800702be03b46a9813301d2437c34087950d2e099c03e8053014a0f841f4831a80c7405c0a380631b020cf431e8081000e057c011802103e6031605c837c80c70034003829700b2051c4fb80c5031a0b3c0a389f700b203141d4806307d20fac1f190811be9018e891823100fa18f4040800702be03b484b816101d2063402980a50d2e1e54345868107660c4c88e8d5b1a92022c0998d3500c6092c884431380fa0c4a1d9cd5f0596366a1d4c3bb0751031600680071b060cf46b98d791ade01f41f580c5052f3f6401440c5818a003402980a50d2e1e54372829707630b2c6ab429784060314041863d076200841168231052d0ec6003812c85d30ba46b543ab9b8a36b42c28dcc862708c4101805321b5051e1ff854307fe0c4c1ff800709ce051a0dac9d1139e0c144ee414780b20ffc1d58081031a001c074863d02be03b42da828500460c8c02981471b36366488e8d5b1a92369c03d83850266443c2a580a51b521a5c1079092828f01641ff83ab0102063400380e90c7a057c2da828500460c8c0a3838500ba06cc03d8a3907d206d21d5c323001a001c6bc8d6f09ce003422d8d71036601f46b980c5005235fc6d788688627003400384e7005103a600390a91bed02f61cf8a0080b300340ad80bd01d20dfc02c8585159d0166074805904f236c2074c0bd000e191c18983ab1b0209ec07483b9067a100c04283b1076620f46f243aba02e02f41898007075603a413c818d07520b3c1ddc18d001a056c2c28150875700340038d831ade0cf46be8fd91ada35fc0ff865314790ea60c683a8867b00342bd4313867a0eac05c80bd1b020c4c1dcc00d02b6001c6bd8d830afa44521d5c00d067a02e405980bd000e18f41d583f11af50cf605980bd001a001c31e83fd00520ee46c084dd01460cf21dcc00d07fa00a405e89f7017202cc003863d067a0eae0c6815f004208bc80b800d02b605441d48585059d0ea66b5839d859636aa19ec0c707c202e4059800d02b6014c31e8d83202e44546bc8d7d047a08ac03e8d6d1a6208c4052802f077a433c04743138c7a02cc00380a285d316146ae42cf80ba368a0edc0a520921a5a0dac2cb1ad105466cc814785963572074c08121c902f613f85568147057c01086d480bb0b2c6b24059801a001c31e8d771b620204864815e805305fc0c18d69031a35fa006c007028e003405e80c5018e00a402c8df71b8e01fc1e58d2f00ba07a41f885a71b5a16140748a2280bb0a2c8884059a13600a60518147001a031405f80c700b201740148d3b06fe0f2c6ee85851446028c02c837f028e003406280bf018e017469d83cb1bba1614074c05f17ed00a631e81470052028e0a3800d018a031c02c80a31bc2370c6e680e91b91028e00680bf217e003405f80c71b2601646b18007028e028c1ce80e98ca6289c006814700be2ff2051c147001a031405f80c700b20fc402ec63d1b8e377c6fa8d8b05ce2de42c282e880b301641fa912d001a0314003863d028e031c0a880291b85016600680c7017e03140a3863d1b8e377c6c5802985ce27c400681470c7a0174471400d828e001c074800d07c2028c01481b503d242cc0ed831321ea169c8ab820300b106d6014800d07c2441a014c00d028e18f40da802920e20c4c16782e716f22df42d59080859f00341678029801a00a414491028053)) (q (ReplayFast.packedGroup 6 0x11521e9c5fd08a10eee2fe844c877317f422943b38bf218aa1d8c5f90c5d0eae2fc862c85fb18f417e42f98c7a0be20acc08102b10576040815c87530e6c0a8406d810601b21d1c00721f50e8606b86d68087010c0d6439d800e34aa1bfc0071a4d0cf60038d24866b001c6914323800e348218dc0071a3d0c5e0038d188627001c68b42cf800e3452166c0071a250b260038d0e858f001c6864297800e342a149c0071a210a360038d288513167c325423d8ef61b8a119c3d30a0104c60c38130845b168c12d421f8b460f5a10cc4fd035106d60c584f5034d063606d841882bf13d480441539ea60b2c77a4151a13600a2095c4d115310296383871e81471e5435a405d80ee030411d8035011500a602e80290102001c31e818502be00540d68d211a3a01f40c2909702da0584854818d000e346468790ff1a163434134805502fe00cc051808b0d1a1e5c34c82cf014a348c1f484e51a4d028e0038231046a448c68b405d80ba00a4040863d030a028a036c63d19f5017631e8029010206140af801501b2001c02e806d1a39017631e8081030a057c00a818d00b9018e0038d1a80bb0364036821e807b075c7f240298052360401e86d30af500f6031802900ba370c0038d1d01a636046d88ddd0c8e44040368d8d04b600fc01e86a1008608cc6a98d3b0256376a02ec0071a3a034c6c0864700b9018e03180e981a601ca031c15105ce03a40148d81000e191c31e8d1900c6054c0da89f116960a4452c825b03723f420dac0070cc63fea0a9c0291fa2005c0a94063800e34840318d2a82a736040a980cd00fe001c68c86470c7a0a247e881b91a26096c119809914b206648058ffa82a7001c68c8d210c8e18f412e8d0b066a08d42728a5d14b20f6c16441518052360407480071a2e034c6da8dad0c8e4404036825b007e00f435080431a9634dc6998db302570f740b183bf12d503a60148d810c8e0364074805da202017406c827b054503a606c827b054e01be003832d1a350176843825e80b301047ff402980b200a40a8857b000e01bc688402980b235e403e805d1aee35bc19180291ae6001c68886470c7a44040378d6d1ae2096c0fe8233036900a66bb80291ae6015c6bf8daf000e344418c91011ada07f4095800d1a61016602e80591bba037c074415183160b1a074cda11bc612946e180071a3a44046c681fd00de370c6c686471b62096c11989d480b3016406fc18b1fb101d625384a11fcd018e003863d1a12345a02cc06300ba001c02c8d211bde37b4329806f000e3484880807480b3016400380e901be349c037c0d3010618f4880806f00d903a6031805901d2054c6dd82e70b0a2f240a8415380b2037a074cdfb01bf129418b405980c60174191817b00f2001c18c80591a42368c6e28ded2202015c8388d8f03fa04ac0068d3c80eb363c6e286470c7a36d412d82e70599016602e8063000e016403a8d15001a03a203ac0df00ea03a400680071ff6349c3298a2721de43f2074c0830c8e18f407380ab016a03a48808261028e08b2095c23b018241e2074c131043d037e03a8319064605ec03c80071a5637ec880907101be00346a140df9b2e030411d815280eb020c003863d1a32034c880812b00df005c01e8d2d0459016602e8007043201bc02c8d151b320a5c06f80e880df017432380a9030e0664037821f2202096c866405980ba018c10c823d07d60164066807f00c6017414680bb052601d406f82968527001c68b83f1052d016602b805d0432018c191817b00f2001c03780e91a6e345c06080d3052e0fc402c80a4847b001c323863d1a5636fc8a18dfb2202129412d8d970466296210cc0071a3236b418d829682a736ac6cb805703fa41e20a8c63d16962d4c25285851bf504ae00380711a31039e04186470c7a428c115406381ce018c142910481cf191c02e806301060a1431e822b045e06ec13080cd07fe02ea031d15d00c501be02e815101d2039c18d823c80c70174191817b00f2001c0318d211b4636d402b81b305ce00346da8dc50c8e18f412e8d3d046a030452c821914c61b643cb8699014a13546f684e51bd20f6c52b840514a9018e02e806f09ca0c4c18d80e9001a018a06fc03d1fe5018e272805d064605ec03c80071a2a039c7fd8d2700ae06cc1f480630f2e1a6405282e702f601e431e812b01be054c35d87770dba086414989f081d30b9c02e832302f601e4323863d04ba0cd40748235018229643fe8a5d094a0e846d380a50366451219ac0070c7a3fec19a8d0a86370b9c06d84e5000e191c31e8d191b921294880825b1b12296411b90871a710c4e272832302f6001c68b8dad1b3236ec02b83e9094a00340038d1709ca36ec06d80791a6e0304052869d0eee1d4418981a709d213f426c8db908ae357409680231fdd0c4e35081ac80df017403782c7052d0b3e1f190f085930e7c52b4297801a08f6323863d04ba0f6c11e82e701d20a5c6e38df3046a129452c40e98c8e097431e8d391a8212940748a58852f18f41de8a5716ba08d42528dc8847b191c12e8dad1a6e36ec6db84a5077a29f4074d1011a6501be191817b00f2001c68a8d231a2e346402b80c907c60b9c0d980a50d321e5c35b86d9043208c411a82331a16344c03f804720e60334686809901c205840a6405d800e18f403780af016a) (ReplayFast.packedGroup 6 0x40fa6acc2b301021eec3e782bf02921b9c7538eaf21da0b2c1764d57883e11ac21f4d55897a14f26a9c39f0b19354621f8d4d857e352e32787389a9301fc04180811d123c1411a8f069a8f01fc041832d04b1350e057801b0259350612e80b1014e0a9a43ec013003a079240ac87d0b2e2052169c60505a534fe81c87ac9a5f193c69742d385a634ee30c867d0f2534e620c83da9a6b132c2554d33805601946ba82e49a631adc16947a58f4a14f252bca57087934be3c986169a5b012404e47a78c6a165c2d487a6838f071c0e485ee9a5706e40fa4d29841e3d6a693c6070cad349606c81890175348e06c818b01753486766838b1d95347e1ff83829a3b3f8c30b4d1b8a12149a68cc4b71a2f17c468ac5d51f91344e37d84aa9a23196c687c2d70755343601583bd0119342e25283a48d2708d43494d0980960462349c08b0d26351a683c17901ca0532682c6330aad1b4e01d86d29a07020c14180ba9a03013c01340a187f6167c2d080a0868f0fdc1a34cff8b160c0410a82f885530954067809c85430aa405582a08e1b40bc3864cfb86163f247eb904697932cfc5dcc9eb0ad62cc25c7c5070a452e2e20f8465087d2d7620f8b5c96eb13bc5b5c6330f5d2d7623284d5087e1ccc3d64b538cba192a08bc11d002a045a5a5c3bb159f17a42284a6385060c521a3c34707090dee16085cd0a4d0dc61b8801906f52966156864f0579295e316855694ab0ab4183831d204207f415e4a39899612cc2774a018b261df24fbc7310ebe14842e5843c8963134c25842ef860a0bba4f8c65f0a052776156830705a527562a085d10b1927461b483fa92d71bfc817913290ff0c0417d48718c52155a434c75509d920f61a783ba906f145c01344ad899612b23fec62d0f2218623d4c07900fa1dac21087490f4b1ccc21f47a38c0218623d0c7890c310a262fd82888f3f044c1dc479d8a2e14540134779897e1de23b5c4b50ed51e6e43f831e8f2f042c0b5479588d21dea3c6c5d10a811e162bd85bd0c311e0e2ea861485e30abc1784781837608a23bec07d00f61dc23bdc5d50c311de603c807702d11dde3a4878b0c311dc6284858c8ed7108425742f585060bd4885476980fe033405d4763802a07823b0c04901351d6e8a5900106820f7a3acc04b03c91d4e3ac81790ea51d663ac8edd03023c623acc17f02f6060c76f475382fa05ec77f475181e644da3a6c5a307b91d0e06a800e8e83030c01b83c1011d155627f864a8aa3008c07780f1070a15442aa85ee8e7f04bc77a434b80fe05d21a4c34b069217ba39bc07b04de41420a9c1531f191cb6198864a8e570fc41c243278ce61d24254429f84fa0364193829e8e4706f40f2472181aa01ca38fc0dd054d1c4606c87108e3700ac1c583c100ca35d40464719a09a0c7238bc0b503491c56193827d19411c4e0c481a48e230c9c153470787fa0e0a382c33f0def0ff41be46f1855e0baa372c3c101191b8e20f86cc8dbb00940f24233819a08ca12bc2570c951b660f386d7804a0dd2369c439021d1b460de81e0823f047c29b46cd8a721b9a365d0110a4d1b2629886c7867e0dda361c57b0cc60c7a1a2c345068617ba145c28b06291aee16886b78de61b9a01fc03f00e11ad62ab863309d9105606d8414846710641198416819701dc06546b38c6a4362357c07b1aa11a8e0638d068d4318d486b43118c6a0c4234fc63d20350b9603b82e48d3b18ec6c3469b8c76446a34cc0071ff51a5e31a904e80cf014c033406980a601a2032c05300c901ae029806a8b1f18dc2c7458d8c6e16322c5c6370b15162631b8588896318e425844ad8c7212b2254c639095114962f985248a4f17cc293414d80f20532047c077011d086e03d821a829f01e40a7408b80ee022a1d3c07d074d07c602b81f08253015409443a580fa0e92046c07701190b062fb82c0857f17dc15f42c38bee0b0a220c5f5088111162fa8444888717d4221443f8bea10fa15ec5f70579185e2f886168cab18d432a42eb8c760baa257c639095d12ae31c84aa8d1b18e47ed42f18c760bc2177c63b05dd0bb631d82ec8c3717c430d443d8bea10f232bc6350cad14a62f985288a4317cc29045238be6148a339c78d0f0119c63c6873e8cdf1e3437b466d8f1a1aba335c78d0ec1150e3ce85428cd31e7436145358f0a14d2333c7951b9519963ca87188cc71c4c38846518e261c12327c7130de1193638986c88c8b1c4c35946338eb61d62318c75b0e9918be3ad87408c5b1d6c39b462b8eb61c8a314c75b0d8d17463bd87708b6f1dec3b445b58ef61c822d9c77b0ec514e63d485388b5f1ea43b545ab8e0e1d0a2d3c7070e55161e38387168aff1d4c3bc44278eee109a26ec79709b915f63cb87148af71e9432245578f4619122a1c79b0c8915063d086448a7b1e7c322453b8f06174229cc77d0ba1109e3968426802319cc00845378cda004229ac66900211376332801089b70fc414a44d98bee449a26bc6391a99135631a9128898f020c81444a78bf218c222dc5f9200d116606b8ff4814301fc050409d80fe027222ac5fb0a6d0ebe04283ae845f020c1174229810608a2115c08304550bee31e82fa88a717e4314444f8bfa113a04dc07f0135026603f8098813f01fc04f44518bf614d2226c5fb0a7910162fd853887f717ec29d43f58bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x38ae14e826096a717e45a947ed855a1fb2714c0b50355387e178904309b1163e28685a90b1d2dc61828b709c3306ec1fd4e0f86ba407a6fdc04f07bd36366c68fc89bf31ce432787c68f371e6c7e44df786da37d60ef83fa9be727340858c7c9bdf40bc15f4ded8be217d45844deb839a0b0a6f4c5430f122b524eac63713a90a9e13c82a69bcf1e2430a4de59a960b0a6edc5f31bb5378e2fb8dda9bc30704140822e97e311e423d846517e123ee23c846511f5376e31b85931bb5377e59b85a91681377621f85cf057d376e28489d49bb318d4300877a9bab175430d4dcf88f211ec5734dcd8c6a18dc59e4d25883e1fb2134c46f0ef50006134800099f7182c67d473782f61cda14cc0c9053115461ff855080670384019408f806a023a34ec4b50d391b9606186e484fb09f469244b1884612c2256c4b309591c6e061871a8387070c0fb495b87c6256a0c8c19102b1346e2c98d1a9b970c1c34b4b8b89762e2a3d4c4b50f510b9605f82e4800f001c8064dc980f201f4860415d8c7a05740119095016e40040c780289b8f12cc25e884e9b8b172c2574dc380f201ec178477d90f61df44144dc188020a1405d477d8bee1df431b85911026150403b807b047a090c0e987fa8f1b40c415f477d8c6e16442d088770f1a1df26dfc1d9048536f60848d569b7709ec0fc4db9804200540f24db7837207da6dac2bd0b9e10f24d1c4b5134536ce6d98ce70b3231226d9c5950b26310a4d1c4c30982268a6d8c891111a11fc44e49739292244c1af89228197030c1f380ca92cb12e482c45198bde0d1428c802692b70cdc1db83a48d27152c34944c78382131a4acc95912b625a40eb897292b7074c0ea898492b325644b281d912b536be235847108ee31c26d6c01906f936ae2cc8520878b12f41e24da9855a3f9a6d3c16f0135369625a84210879341668284f2821f07841fd40338066058c0874da38bd20ee2047c23b011d19d62898450881b19d42064da1842e3f0a6cdc64f058513ee27d864a9b33185c82a82be9b2f1f3c2944d938476436a6c8cd2f0f8d359e6b3831287530ea419144e1896a13823eac7d52265363e0ff8f369b1b1e2437487c69b171bb40ca82109b1314242c985229b0f144c22a4d519aa2393a6c2c5790aee144c1fd4d838dd20b0a6bfc6010ca935f62d1809707bd35ee3c48d798dd20af26bbc1d709b135d60ec859b0a511fae2cd87ea9ae712cc3594d71824638826b7c5a10c9535b608484449ad7107c21e4d698d9a0af26b2c1fd03fe39626b1c7cf0579358610181391d65357e70f81351c1535767348efb02663b426a1c4bb1a8535661838697063a1ec633187b09aa307f472e4d498dd20afa6a3c20303fe3cba6a1c41f1a8640d48164d4382122e2a695d04d063d1af62f485ed03951abe1dd811887a7006400f80251f8e0f4a349c3ff070909962a78d2a801702dc05681aa800707140f9400185ce08d4001814d0002002c13240038d7a42d436f86910d5e000c045426584ca1a4a681c055030244ea5aec32505f126ae07780170229234e1b7804b07f51d2e2e8874a8d631ac44698897021226aa469c10502162472358c8d3130a041c58041698d6205a2439c63d0c9521b62ce83c290571664415437b86ba0dec22085cb0b9e149c3e782be86f71cd439c85b30c9e0dea42fc5cd058120e62848520905b17042e18d5090570d642b48520904f0624681482389762d7240fc64907be13ec1dd481b8966132c25448198b46025c12e480d860e0c7a3dfc5f70f7d202e7a28f530b0a3d72400c6110ff319741d947f78a7a40bc15e47f58986041c6ab47ed8c1a14347f347eb83aa14a23f3c1231df51f9668284ee8fbf18b421e47dd8f123f223ecc2bf0fab193c3c986188fa3148c3e7c5b30dd91f2e1568105057d1f1e15682be862317c418583108f7f403c26c47bb8f121ba426c47b78a12148a00dc2dd003620ac042832500520684196865d0bf201fc04085f70c9605d42c880fd0f6e1eec400880b101a18ec89984b3201d1eee009801d1a8e16840f247b78b220ab42fb8013003a08c40f082bf0c9e21b431c857b010a020c25988390ff2074c6a488730942085c79547b5873e12a234ec47d09c3108421f413b81fa05d200dc0b1003a07cc6a1813b0036138400980a700e202bc3da87bb0f7e1edc3e781490f961f1c34e848f034d1f1e3db80a7002601c400e80811db638640f781ff040e1f4476c8ee10ae2079234ec0a7002601c405980af01021f1c34e8f0f08ae139c788469d859607fc34e47c7810238ac16583251c5d1ed608288190fea209c0a487b50246208a3dac0811c32018440d44e18026029c03887b50faa13843f38123207a1f7a270c7eb016602bc24787df0fce13843f6806102461324714413b803604ec3ec87bb02161f1a3ecc107020a207a09dc7b50fb204243f2401b816200740f987f70fba0acc3ec82bf0dde19ec3ea87b50036004c08a80a700e20c9409d80610fbd1fde00d8013022a02c400e81f3014e01c442f87bf10321fdc15682bf0dde19ec192813b00c220b209dc13b1c1e0b2c704485f8036004c08a8d43016200740f98d590566020c0408d5f057e1b9c6ae8d6102460b2c42f81491d5d358675582e71d4d357e0408827104605240918ea69abb0acc37990ed05da052442f8d5b8c1e) (ReplayFast.packedGroup 6 0x127624e8ce09e431a7c15582bc9bd7051417d449d893a32e2250c5e90a2e145480d83b8893b128466d849d202e37aa71ec1d3057937ae1b4863d156e30ec6f58cdf17fe0e7c5a98533128628b402181d300c238f2250ccdb093a405c2508d7f0bee18d461d839f096e1e6464b903b201912862fb859f07ba456c6bf84a08fbf114485d844c894318d466f8675192e347c7688cd709a61f7c86687ab0a8612847908171159f0fd41dc8623159d12766bf849d069e0da46bf85f70c6a30ec5ff839f22c137ae55b8c3b096e45526bfc597156d162620e83ba893b37ac300859f169618d42fb87890f0e1db42a18fd5093a144c82c449d9da2335c6bf849d0b1137ae31a85f71bd612dc61d4deb8af637646f48def0c9e118c2ae85e907ea101407e8dea9697186430b84630aba2d2a8b2c55b22c70ffc1be5161896e15046ec8de90b6a457e1c983c2a2bb02d40cb9032a2b717ec2cf8872a1e312cc31b8799207615042e884cb095a206c0a285cb0b821634359821521e13b7676e8cd0a2b312f42598c32a2af3f441dc4d799af21eaa806c4232019455631b85f70b2e15ec3318ce1101a2eea76dcedb0dc1454e2698c96827718d431c8ccc810f17dc29e8541205e08f41608243010e04ea8a8c1d3213545263029070a19718e48654ee18aba073477051478c621ebc6e55145897612cc632505b89a2416a8a1cc490b3a2b0a89fc4c9195544ee3a48671205944e609181e31dcd44c61a083aca25f19c43a44def87720eec07e84631bdd44b6673859b158544ae30190708bab3f242cd85d49d4f0ee41dd80fd08c63a9c2c88def9bde16f42e487d89d4f0fec22881cd0aba3a9a894cad5224f3f943c485cd1af144962e18d62a243011404c5059855a0da42cf89d108a207342ae90589d4f3a9c30d511f83b2296288ec4bd096630c288dc46f090a2fb288bc59b2219438e0ec90e29ffb132c7fe49d783b2075c4eb5115820a421a888d0a3155d443e26590cca21b076486f510b83b2075c4ed510989a6132c64c510780c2050a882cb2309662cb2881c09506d60f7a87fc2ff05f60a0c1144def8be237ba61fcc3f096612f461b50fb855a1f6265dc5f10ef530fe61f84b7197543e62f082faa1ef101c27650f59eaa080c73247838be21e0a879c14521e30c0417e50e38a7a40bc33582c121c6149a3c6c2ad020a1e340b550ef9fc61852873c04d06e937be838853d0b8637ba514c1d31451439685f8d1aa1c70d3c07e83b88fa31f441614ee1855a3b824b1c4c512c5260e8718aef098a260a871c4bd097e25ea82bc04f00960ee243fd057028a21fa86fc5f714b14366817909a9c33386411450d78bee150a828c4b320a119e633c86169a3b164c68e8838a1ab0a3c1905085884631723efc589210a43323b2c7df0ec940c68188614a1a7042421f4e198a2e3862867c7af219b16a43038654a197108452b47a1855a1dfc3d050c983aa3f92863c4b509762c6a862c4b5098212ec6174eff82123bfa861c01900e1430608388dc9427074c5094d4d9a9a111284ac53d205e4252371c2ad0dc520de226845506da20da4e9c1d713a542fe3e782c28c5f18bc304841f09a2117285dc5eb0d3d37e66fc8b8a94af17d452b50ad8a1218dc2fa82ad0c16426c37686e70b6614e42188d1aa157042444650a983b2410e8218fc89af707641568d7b0c31425e30c87890ebe1ba468d843b058536f66a68dbc951f18dc53c8a8f0b2a425a851c1d921370ab415e5099883e10fa6cdcd9b0af5425e2a085d10b1142560ec82c29503164c54045898a1a16a42c44a458b2e16545224a5994b215ea849d0930b3616645415093957216746204a818b2e16545405091855a41fa840c7cf05811d9e3b287670c9e18b484082c0a1170a3c12d4eff905a3bfa843c3071dbd42062e78442a0ab415430a507f839a0af2838c5f70ef541be26887e4a0b335ec56a5051855a108c7f34c6b860e31aa827c6090d65413617c818f02b1412631b85090b2640468088522a0870ab46bd503f82161ea26f1c8291bc621da81ec473120140e6196807100c540c63c486771f8140a61f78418991332dc2378c88a0433a9c30c501b8222009a806c4d30951402e2b48ae4a013182426986b2a00f40041f783dea00b02dc18a4ffd89a232123cfc36b0f3d20f6231883c8f370c1c3cd4d859b0a1132134c60304d13fee13c822e9fe70084011822f1fb702e48004e89816a02dc7444fd78046006408c4fd181fa0afa7c6c30105a13cae08482be9e3317e432d864a8ee3164c3b84f118c160c1c32b4dc581fa05140ba474b8c5a1d922ddd13320aa2b522dccdc50b7216ec2c6874b095d37163cc89d5207637120e4c1c903761152744c22f004a40023bbc60108f61ddc7444f0f88f611a464a4f0788d211fc5f74f0588d22c5277fc6191df71e2437487311bb93bd60e6834f07f53b866bd861a9dbf1bac3e34de98c6a37a276ecfc1195d19d62b886749a87333463d8cab12a613246a14edba05e0b0a76cc5a918113b462d48cd69d5f048c81e4c558b5231d247dc4cb09a2315244fc10b0212227a23ec47d11f53aae2d48b3697b711bc2428bda9d4f360c3c44e898842206a649c4d31925222e08581091115076e06481da9cbb142401ec56b0079393e00c81e48fcf134c3f345d38ba6192a717c47b0889)) (q (ReplayFast.packedGroup 6 0x73c11b85b901c2047c0194c61983217dc8bd8d0497b7462460c917b17b6452260dd189183245ec2fb8c1b18e22f746308c6d0c0a0e7c3bd85570a8618ac3c4915f0c2d461e23c91869deb10842fb82ad0c321e2437487310efe0af46d285051de91ff63fe8da4a31b053485a8536a31743148a45023a04618628c4d1890b3a16545485189983a165c53c515f871a457a579cfe90d1929165228af3149d461e1ab90ca8d1b1084346409d82ea033404e518588423f728c0c017004a0dca2e3c7310a8618e42e38637230210f265bc6390c6e32da60cd185097a12cc60c5185983612dc630469f9f221a7c22a4777873e1dda09dc637027517263c2864f057a17242e1877a9a6b108469a4c39987216542cb8a7e987330e42ce8ab4a307145c28a9142a30330c41ab8bf6a2ff3e442cf845108aa0d940de9142a2fb31dc2cb8a92a2f718e431b8c64a2f3167c00c809506da30fa8bbd09f03c245be15a82f8a2bb12d465c4fcf855a18141684f918bd6145c87f4def85f637bc15a91429c5f04648b74e1985220c7269ccd3915ce2cac23c8b089a7334e46e7848515b534e6570847f15fd3266057915c892301fc04280a7016634e2087c171021e32642484def810245a26d7c4bb1c5d32661b68c991b5e43fc0ab81189b5f0adc08c4c9986da13c60108118892332648ad832f021e0d2c64c817106da0d948ad8bf1065636bc27885e105f6055c24844f1a286008421684f09b5f131c600d13f05f1072e0e5822701752fc66008bf11e4224946d78c5c980338647e78c00892305c424891371bdd386662b8c7108e62f72058c081015e02c418a9168993319848ad401d8102007487f4c019802119c64c4def9df23d5c1658f90893b13442658c8a821f167c087915b0b3e30fc03f8095093a450c33082b506560be224ece19044e450a087c02500321454087417182e20da4209849d09be37bc5944b13964211bc58648d79626235c5a5842320592d2e58e84c9162505c65a5849d02e22ca426f84131bdf2b3c80b8af5163e2ce4572839f1bdd2b3e2508b2309922c62250c4d109962c320b8c59f22b62b3c08981710776188c2508450a2eb2c5426a8b40a2e72ca48b8c48908de23325a5cb4b093a2cfc6e68dd90be22ca48b585430f122c547e988d8a2df3b840c482faa2db27ac2b78ae496972d2c5ec81718b3e17a42f6842913a21a7c0b88c3e95e71674579516b897a12cc576516985f60bf4041913ea2cf0ab482051618102020c17e5155814e02bc0d55143a27e009c0ab90fea27f0ad415b8026869702041a5511d9b8e1df2250c59f0a2a128403f8c3ea08317dc82046eb8dd60afa803c6390c6e24e2790c46f091224c2770c175019a06aa647c6390c6e332a3c2c7930f0930fe80383dc986f034420c4c118f3240ec7ee4bd9892e0eea5a5c49707e9127626f849c8d430e7c87844f18bf618f415a85170bdd1276278849d0ce333e42cb8aca893b13c424e85f716960da461f8671199a30dc5fe8637080e323c2368d048ce317dc33886a10c720da41a785410b6a3b84264842308da3fac5ec46a1982211b465546718bee18e41b4834f0a82155c2da86330d4219c4770d11d06d230b2350c369189a45543504b4b969630fc66885f719f232bc338c6390f3240ec29e867109923f04211839f205a24525a5cee1202e167c1ee8f21169612cc31c9027080617dc6824f21812a01fc8ad859f1e42334a770ccf91dc20da461f8cd10bee18dc2a085b506d20d3c628911d873e0f0c2038c149dc333e47708c3f223a32bc31b912a9dc3167c80b8ee107b91e0e30287829dc3025403f859f223a12844e88ee108a14476237848912651a8689f84ec89e31a841b484f11bb3450c2ca8597150913c6350849d0bee13c46ec911d191611b45fc511da23a12f431a85570c66455c27684d11915455e2038bf8a23b0da46194dd98bee12cc31a853d21e219c41cf8dd906d22f5c236836918513766265836918521824211845c89e31a841b4849d223a332431a85f7099637642789155880e30326ecc369189120562428be68d43127480b86a11bb23ee440a90599992165c55648158b2217ec31e864b159e044c40a86430996128422883fb0c4607841dd82b5037a06ec20e814502e20be425583dd060218c48a187af0b2a165c26a8a7a9f7333dc2cb8ac89897312c2ca8597150d312e562859d189537666ec86a1093a3ee431a85f71866332466784bd0af61e64645864f1faa13448668cc50a2615c484884049f73405c2cf83dd012a01fc8ad859f199e3c862508acf13a205c43684dd98d42127480b84cb096618d42fb857b0f32155c3278fd5207618cc6ec8fb921e243341cf8c4f188e144c2b88c29080a135c0e681451e413ee625986350bee14f43388fb8876315c41d84fb98996329c211902d129d37662cf902707ba100c2768b4b88c60eec1fa85e90bda05c434f89d08d43127480b86a116963764753d1430b2a30ca6ecc5911d4d2d2e321859116951a8624e90590d4217dc61984bd191611bc6ec4def880e3ee2350c4cb096618d42fb857b0f321a84327903b060212cc6f790bb0bda37ac3465059a02e167c753c3dd012a01fc25090589697132c3008b4b0f121e1c37486771faa411c18090bb0d1a051417d85ed0bd63a9a85dc41d0b9e455a80dc4d1175d) (ReplayFast.packedGroup 6 0x4ec2fb87990e760a2c2d78c64851704ec2fb853d0e661e6439d865d199216e422985ff1a860ab4145414d827605340b8803301c219748ad8103021e17dc2ca86a0829b05c401980e10cba456c08186d1021e19748ad813b029a313460e8c310c160ab46ec828b899610842fb8fe70d661e642828301207634d40a290f90515053632e915b1bb204ec2fb87991faa1a7c09d85f70cba456c6ec853d0e6615ec32787990e7640ec289861108a605342318607084210fc37d8109028a0a2c48a46fb884210fc69a810912291b4601980e1021e05c432e915b020615c46ec85f70276150c3d586d10df617dc350c7550e6a2fe43508c148e6b11e439a475598fe1a846334735880e17dc2bd864f0a861d54276873506ae432c52b8aad144a173c71e473591f631fa37dcc77181a461c66446d198921a7e6288c33221e311a32bcc5b08da2f82315c40717c1181e60b81e11211027604e85c7809205d22dcc4630b5e108421f8109129d16be62c892103c3108c264902c829b29f484d81d3140d038609d80e1021e17dc0198171029a16bc289861103c23764081857b0c9e16e42e38ab12136074c51345c78a2618442dc85f7027637642ab863118a20e7c76e45b9827637642dc85f70a861c2c4068bb68b7317dc6ec85570c62150c3d585b9028a0a2a2d7c14d0276043c0b8862b020616bc63f8cd11bb2108467a85f70fd916be2fb813b1bb205c408187990b5e150c3d5869f198a181c2d4850d0cae162c180821505fa05142e3469fa1e2132c1cf90cd1b962e7a315c14d01c2043c0b8813b06da05143ca80810d3a0d3c34f836502ae18ac09d859f106e073486f469f8bee12cc2a185570f5618c434f8c7f0842432c23c87ed18151a7e25984cb1a6a433462a8f1117511a768bc859f23061142315c1710976319a2e3c5f70aae18c42a187ab0b72171c156862b176a34945d7462b860e3c4426a85a9190d171e5458c63174e31ac3d345b9a1e234d4265839f1b962e620a6c0e1029a043a145c5f70af6193c265828b0c92114c23187e485171a7c22a82ab20fd078601986110a26167c8bc836d08aa1144248815506ca450c8bb81b90516156a0a6c171228a04ec2fb814d1bb2171a0a6c17106da05140a6914522fa19c482c84cb1a6a1bec315414da28a04ec2ab863118ee332469a8cf881c300cc0f08dd90b7218dc2b8810f0bee05c40b082e3020615ec327814d05561a7403c80e1159638f451e40e18c6e17dc6ec85430f561b442fb86370af6193c8208735150a2ab4408860b0842038239ac2bd0bee1cd40e9842109963fac506469d8c6e17dc6ec85570c621f7434e8c7e8fbb17dc31b85570c6215ec32785430f5615c436887dd1a6a1cd671e8a248da331547888baa829b05340a2862585f6062429a414d8c6e37642ab8631029a189434ecc51230a3342312c735152d053631b85570c6218940a687dc8c4b1cd45478a79073e2a2a29ac2ff14c60bea0f0c03322b61894311859f092216e42b8810f02e245e434e81450a6a17ac15a81e107f60d9489f469da2f2167c24881711f221b441fd8365227e1a7487f45358a6a1e56321917d0ce241642cb8d3509962b0431890ce8a6b18dc2fb87950976155c318853515961f7625d8d35155914d62fb82a1029a2f3451e85351829053631b84bb0f3216bc2ab8631029a34d466247958bee1ae4549873598fe18dc3cc85af029a31d235cc4b318cd16e62dc8dd9021e17dc0b8813b0206171e2a185c68d3b008471745c799f21eac2e3862b9b962f1a2dcc10f02e200cc8ad862518ee188c2dc45c7899633222dcc2a115862f1c51b8c0d0a6b0a4423c8f768a2304246de410f99c2043c66d817118de17dc65c8c3b0842454c7f5410f99c2043c1b691790066043c2fb851119b618dc2cf8d7f0a861eac7c885710da23b441fd83651bde0c046938cd686db167c3ef836d092245fa087c511021e336c2fb8cb71afe155c3188145197233842109153095514468ae810e899b2c1457d863704d10f0e7e683c2875f0fe41d743c786ae407a1e1c3c718ed0d6e084869c86ab120c77f43518a2610120e7c6030f2905363d385a90a1a33fa070c5f70c7214f4817909b00720ab42ab86311b52144431c8feb0ce63f740be850f01c24632087c17118dd040e8628c188067043c0198a4502e234e40a6916b039e2bdc5738b0916422cec210839f020508de2108357080e040c6d2839f0e622d2c43441cf8066043c0b8814d22d6291469c8dcd1bda34520a6cd3915de2b845958aff06a22c6a019c10f0065043623c810386ae101c21e83c30b6a1cd2019c2e302c200cc11b90c50bee0d6c6258c8f02062fec61a8479080e3412081cc4b0bee15ec32785570c6218b40b88161189e2fc421085f705c610fc8658103021a0d5c1aa884b109229d46078feb1fba13340a686b90a6a073c84d435ba18a17dc23d835b1d4e171c3ee43c78c6e45221adc47b0c720d6c2c886051de90d6e31c847b22910d461ab86050ff908de66f8cb7218a17dc61c857b0c9e155c318918b08fe3c3c5ea8bf514de2114423839f055a1814210876b20820af47f58fe701c204340e7817d0a1e4632019c1711836462460c917b0bee155c3158bdb18d22f8c63c8859152a216c61082ad080e0e7c43683c706b60d4463084870bee15ec3279041057a))) (q (q (ReplayFast.packedGroup 6 0x1b3428486fb19950f0e1e18c6f0eba195453a86370b2610dc5314a75956a32540ec8469208510de32086050be6142421a81d9153611a420f87a0886b425c21a843721c9298e2f9853d039e40bc8518a9a8cab0f0c6378b0f0eba11a459385090b2618dc52685f30caa34523aec07519bd133620f85090b2618dc2f982ad0c1e1d746d443c3806618941e184bb0be6133423d8a630b9207643d381cf1541298e1e184cd08f612ec2f98075006637345e48dd4948b17cc68a44cd878612ec2f98075191e133429e902f0cd629142328ca91546076421ccd1b08720b0a522c5f3097601d464784cd0a7a40bc8888a452196147c84d4a458be612ec647853d205e4444210909b11ae076455144cd991e12ec2f98b171642373c26487e4878701d463e80330c4a1ae42f983c30999289e30a8fe30f6d10fe21f86e6908b067405d481190222ada03ac0750066335403a884519b528861568d688ebb142431b85f3083e14e43ae86e71a3610ec16049478c12108c2698d13208d23ee1cf900c908b01d44228ab6909332e425a8c6e908b142431b88118be632e45948c9703b20ab421187ab8c1e35a2375c5390eba1eda371ca09096e287a366c8d70a7919562f990c7096a0764641909b0c1e1b8a2c0c60f055a1b3211bd0a3152104ae1568f2a80eb04ac32e85f9006608dc09d86eb1ffa2cc42fb8075197a326c2598423144e150c39e902d128d01d6019812b046e1bac5988ffd09be04ec32e85f9144e216403a84b3190a2aa449b812303c628840e98ee680eb17dc3058ffd00ea3214422893680eb43c42a187ab0caa160403a8c9c8dd704ec64f8cc119d62afc59a8423099212cc2cb85f70a861cf4816894a846f00cc09582371092137c37584b319161bac259862f09a2216437584b3227224ea375c6350be619742fc88730b2214f48178a4511f61bac8518a9e8dd7132c2f986350f3240ec2a187ab0e7a108c26b8fc11022051403a82150b9a1bac81688be948b18d42f985f90cba21cc2c8853d205e142452290f100ea428c5504a458c6a17cc2fc865d10e61644521c53d205e428c5564a278b2221ca47dd0a31555021e0ec82ad010d212611b812b0cba17e44398591109204ec2f9854311f61cf46668cab03c2254a47dc5090be614f447d8a270846235a513c8dd154923ee55888dd83b2436246bc2ad0c1e19ca434c4c9195d08de019823710d2228e2598b1e90d318d42f986250a861e6439e903b10d2235c58e48698c6a17cc2848b1f162a108c03a881a846f17cc6e68b19167a164c59191050846150c39e823690b72dd482348598ea244dc01082b721fd211e1ae8c2280eb12cc3cc903b0a861eac30484d509ae01d4180814505560bea408c4d721e61352095c0330c4a04aa3fec1331ddd189689685970b262aea095c625028a04ec019812b0ffa3ff45df8cbf193a451c26b47fd993e330426b84b30c62155c2fb8b3489e30d3c293412b8c4a05143fe881102562a8455684f1118120463fe85f30c4a051440888470966127458f81d90cfd211e09d85430f5612746e5484588e21f92408c85b17622edc47984f1884613c23fec6250be60514424813b0f3240ec66884d7195d1bae0ec80868257132c095467f9b96411484d46258066189440880330c4a455442380fd0cfe2112312c0330ffa4554312867f860240cc0558e288c4b19fc42c85f30c4a455442380fd05561bac434486d89961344494486990b62ec45db86091ae5216e265901a8cff216433f830715ad19fe2f9813b163e19fc8ba48598c4a455442380fd055621645a04847908e3b8242cc13b208221262598cd0908f02d40c49032908b2cc42fb8845108e3ff42598848909712cc65f4849a09e3272423cedf1765211676f8bc08cff12cc33f424383b23b6c12147dd83ae1f72408d12d0b2e2aea3fec59322591ae625d86b88fdb075445147df8f3e0d8c89f47dda1361f3c3db47a78c7218dc5554795855a1d560ec87359ac61eda397c6e90d591bee7f484d68a8f07bc2a346d1a05a22c2359d00107b11a86221874b10711a7e0ec87f68d3b074c5174671a1462a0a317c1d91559181e538911f15c517fe1ae90ca86f704240ec837a8b730ab421182c48b5f2a0484944f1a276135a23cc5f320910db63a585288517011408c423796322374567902c82e308dc5f4846b11fd05368978fc081c30fe48a5403381c200ca086c3ef229503860708171029a0a2c2b880e102e204348ad862316522c1c5a08b390542347c7558ae508f23e245288ad7052227aa145c0e1165203840b88b07021a167c248869d069e04ec0708b1f097610841458479087a1cbc81d84f11a6a05141b644f18ce2432a145c4bb0bea03845218ae915c60db42cb84cb028a2bca086c10d01c20a2c577443fa07612aa145c171021a0384575810d01c22bb42fa817102060434145813b01c2291457c8ad309961e647ea8dca821b03840b8810c846f119c240892a821b2ca41da8a45020604ec21f83b502062c1c1da8a45046e0434571443f96462bf456f85f508f2155c3178b0c851703840b8814d8cba456c5948af5148a040c0a68ae5160e08de23c8236829b040c5918afd15be0d5c2038479161a1284825901e821b0e7c2fa842121e20434574410f802e13c2070c1710066038432e915b02061b44087814d1bb2) (ReplayFast.packedGroup 6 0x14d23d0c23708521e840aa80c506291e8601990ff05fe089c0cd83148d3f05b434f477b8bc2343a303c607150d073e2f6834b039d1d760b682fa8e7b38ec7928f3d1e6e0e5c6a38a048df712dc36146eb8ad215ac502469f87ea0f3c281469d967242a456145d5834200ca162c4d3058916062f985d4886b1e9c58e42378c4a08dc2f986050276160437584350d3a1a7c66446eb94a22ab434fc4b520e110d609d85f30d3a076421a90708d3b04ec58f84b50ef516063028a931af62c1a22fc30706390b16211902a846f08dc22f82ab078617cc64782c50d3e16045628ccb096a447a2c0c3c3058a1a7c64785090d3a10442c0469d991a107c34e469f991e317454a8c7918d2108c37d42c5991e17cc5908b0916762c5c20884b50a120b12266c1d913a5117e26680330c7a3c642c88c77199218e425a842108bd133626686ea8bff076431b8a8117f91336019863d1e32164415584cd0bfe294421084b50a1218dc2f990cb0a7a0d7446b8a6a8bff12d434f8421096a142431b85f30bfe0b1456e44cd955a2c7c0ec84cd19151bae5498c670a1218dc583864198b616e621185b88c0f0754507449b83b217cc30590df214619fc156864f093614ea22fc5f314ae0d74303437b82aa326203ac4b500e908de312875d0c821bac1bd84b518b2248430484d30846048c22f873d0dd208dc582437b97ee24e45558c6506f62c72375cccd096a31ea320c6410be614243d086eb096a316c491860909a6108c091845f0e7a1dfc1568b068dd719046338aad19162fe4304841f0fbe1bac58f47df8ada28923d0ccd1096a31fa375c5090be6076415686ea8f0b07645a0475d8c4a1d743c287a10be617fc31c807517dd1e862ff8c148f0b18e42f98c7f00ea316a3aec625027617cc5218b1e8df714242dcc5f30b711b461ae856d0fd516062f98cf7159232b437d85090b011a762f98581222113c62d28f1884d30e6c134441188424212134c08702de0f62043c411081e02ea03ac4d3145500ce0438a63010e01d4019826919d213c42378c9a89e300cc03a808704d233a455c8b2f0d3a410a134c0330c4a13c431b8087109609a464e466b855a1d748a442698be209a2278c033010e1e820e7c7df0771021e03a8087055613c40e78b2719ba2ad40ec82bd0c9e1e4c302866b0c2d073e2788087055617b40e786d10f0a118c22783bb01fa0d3c40887ab1176122c53748118f0a1b4427888d109162b823c2c7850da2073c284859309e2021c2f685f3107a2a9c5458a9a8f0b021c27886d10556181458d85090c6e17cc30c87890efe108c58746d180ea337c278c0750da213c488d8951090e303a278c6d1102213c43c284b30f4f42a45554785810e204427882ab006618942f987850c9e0af40ec87a7229113c640886d100ea2b1404383c3039e17b46478ccb096613c2408c6d1149e166c03a8b3b0be6373458e84b31a291eae0ec90811a351d762318aa5089d1b460e788110a12164c31b8087055617b436887ab09661d7452c887e8ebb17cc87146d190221b44451875c8da3292c524846f0da11d7640880750eba45c4522469f8c6e17cc34f481180ea29d428485930c6e17cc4088aa30c1e4144557481194ea021c2f681cf00ea0aac0ec82bd0dda16cc68d834f17b1021e043881119b52aa631b84b718212a9607e9040953344942914a8b884618dc32a8477117520462848637010e2042515c4230aae402431883011bd612aa335c56b145510e629e902f0cd610e240ac4d30ced16261a785888db3181454145c9809e1b6221bc6090246372c89a845e810f10dc04385c908de2a2c40a84b30c72445c54f4a59891211bc45c4437810e1724244846f151620542598639039e22e42c984630be6076429e902f0cd60b0c68d80fd086d172652c8a8b102a021c01984b30c72172454f8625225517262f9859b0b912a5e2c9887f8c72452233bc7890f0e19dc7ea887f09552a0e284859315052a2e0439171102a021c2f98a59149e166c25986391a29296640a8a45010d1b4652484c908463f243c3873b0da129162c984b30c722912510c1d90b3617cc510841d10791d76589875c907b076430282ad057a1bb432785b30f26149c41e8618902b2c7c0e7808720b21eae3d58641155a18140ec88151516142452c841d0b9e0ee41a78a8f9ac6346a545c605191235ea52cc5f31441205630280fd102a40823d5c6050f561e9c54c846f20e11eae3ae8c890c6e4432278c5f303b214f4335902f05860af407e85cd09e20ee22dcc1d9055a1eaa21bc34f07e9021e545807514ea10dc0a28086886f12cc31c83c30be610dc2dc8a58886f0f0c2e58509086e32a252cc4b30c722962043c075151629d42598639078617cc17f8215010e142454785b983b216e455140878786021c5624a8f94ea12cc31c807514b30f0c2f98a58944f164c513481588de2052545c075199d2a0e2b590c8950342b486f4a79855a182c3394a7580ea2cfa1e1c59b0b262b120e7c3c3039e298e0198cd4839f298c1e1803318e612ec53a8ab90c6e17c40e78a9c94eb298c01983c318e611ec25d8a74839f18940e74a7599ce17c431b85971a29298e1e180330f4301d4676440b8192102a3aec59b0be61d742e4c1d90b911d766e68d148df7428c59f46cd819209ac86d46558c0a1e8221bcc8f0be6)) (q (ReplayFast.packedGroup 6 0x29162d182a0832307140fb40f381e60642521c32b0c95283e507870a945744cc6a58b8a9443182469f84d4941f1bf417649e182161f1a176c2af05d91116261844493bf16846d183fa853309ac14c49dd812e1d324e9c5a31bed20e62c9883893a3167c4e8408f8182023a436c5a110d91f9e31a87e68f2b18f43ca49518be244f2276c1ff1ac10a761c5803100c90a6e2768b6b208d02ee14e829b017524f625b853c878f13041e34373809a0dca3ecc1050fb109fe13f8d22927333dc2ca8c4e845f098412f829b045d240e265869691d7024471548d780fe02141ee48c38a2a0d9c22840018182000245ac4210885228e215905e90ff0eb4014486d8a2e077422a41c9839208ba42cc18520bd1cf639e8bce90973d3c0ff8e5e907b009c0ab91689057134435a4241842e09023d6c3170f5a0a5a3f5c9e313be0d5c4f047e78c7218ec5be47d186ce1eee21483b88b87170c82346539f163e643298f9a8f4f02143d347b7860a0bb23cfc31700521e7c16647ada112444c11a83128dcb00dc372476380421d8a3d3c341004d1e861d6851506820fea3cfd0831acd1e56012802120be423c05b877ba00200a23aece671eee080c7ab44a38dfa1dfc25182ec8e7b0c0c5c846b7860a0c7a34fd09b0d6e277234ec3070d3d16062c08e3b1a8e3c922c0c69d0b011ace3598f4b041e3932359c205040e396a279c4bd09e51a7e1858b5489e7101c279469d841207f472246719cd63de41018f5a8cdf3f1c0138111089d195e04b83da8c830c0c475460790da24d4269892a88fb11f432b45ff927a16e626489328b033d1c6a38e528aab013408c44a986162d2224fc66f0f59126e07780f10bdd10e616b83b287870f0c7a382071ca510d63dd8ad4879f12dc80443c3840a083c722437b95ea101c57242a586f60a94240846712650dee62f892708ea2f92152cbf308d6241a03ac5d500e909a658a847315c908de01e8a16845307643e84075803a01d431281cf045208dc535848b117108de2398477116908a6114823717da122c4974237846e15a42458795119908de284863715ba1814510422988e611dc48241cf9e0e316c23b892280eb189403a8ac919ee323c59f8ccf19fa142424d8bca80eb0074231803300ea073c2ef85e1054a113a0e7c03308c6344203ac075003a08a45494075803a01d423180330c7a3c6432d81cf0bda0ad415b879f07760d8c1e790130a060dec27341cf88c600cc31e8f190cb6155203ac625003a08dc0e782370066196c231807505561784229855d0eaa0f0c5724075846e18dc2f9807503b209a425a843884d317fc2338481125101d613483c315d201d456e43c388ce1204466426995be119c5864237a2f631dc6338b070a1219020e7c1cf125e119c4814229845222e423388b4845312042358a6a839f12042358bec803b175400e419f8c1e108c1cf84b709a60b1489784a8803b067c31282690452067c11b801d04d23f243c486e905563f440e74269803a067c7e487891b9a0aac59c86050be614243bf8b1f08462c52114c13b0be609a42b4861b0f121e2c3af86e9093e10d4114853c84d309a41e184b7152e1604538449f8be618dc28487b71056076453e8a7b084619521e1d0a914d909a68548a68844f1424415401d84d2067c1e18237033e0074134813b0c4a1a7428485f30c361e243af8839069e089c1dd43c3a152156a134c01d033e184c80582db0af23ea200ec2370bfa00cc31e801d078508a625b867083970764894401d833e1a740cf801d0396142431b819f046e127c31285f31f921e243af8839069e0ee4113c41d0ca9072e28486370ad2156c5f785b917f1007659c819f046e127c312900b0c0a18543c4875f10720d3c1dc84290f4e055400e809504520be487583151fb60f6200ec7a702aa17a4019900b0c0a18543c4875f10720d3c3db81cd0a121db400e8fc703960be410a822704d216320e5c0a9062a0a1c05c81ca8ab715a4539449f854a00ca174c2150eb90a960cd816d0a69067e11b82a50c4a156c0cf8cf7191e17cc24f85ed0556113c1dd82e901fa0d3c66790e5208212dc303449f8c7a00cc11b85fd054a18942ad819f0b4a192c67b85f3199e066c27c82db0a6a3e9c0a2816d089e107424f8aa909a630aa0cfc69f05b6067a34fc5ed07761e7c1b180b1227d067e01988591df2066c0cf853502da0fd4767836b00e2399c09989548ab70a94019865b0ef600cc11b865b0c7a3c6415285a50aab1e9c34f81551fb1127e6698aa918a50ba658b8b211686134c58b8b2105d22bda152c237006617f431e82a5078716942aa42a5893e08dc0e7823707860be417d8155054a08a600b801906d6025411480b921d61aca152c033046e123c1e182fb167e0b6c17c84c702aa127c1a5819f21d605bc0d6855b07720d8c8a181bb044e0a942bc910b0e79156e223901707b1127e11b849f078605b4019848f056a17ac2f082fd098e08a405c82850af2156c1c1475d8736163224fc75d078708dc3d085ed05e602a41e181cf0fd605d2054c0ab01520c521e1c7a1056a08dc08981e701fa00cc24782db10b20bcc1558c8f078620f459f8ccf20821f9c0ec8f09093e3cea3f3caa3159a1f9c461483d86f6204627380b906291fae69683b88f4308dc3d087a702aa0c5405c816d16ca0ee23d3c0330336) (ReplayFast.packedGroup 6 0x1352579c30b0d2d09062cb82408f6b12dc3da4aab8ad62caa205c3e7081501d628d8074803b146c00e4a798c6a29e23cbc4c30f2d00060bd80008bd7080c69445d78bae17aa0afc3fd02bd1eb685087ac936302fc55540b180562bca00fc01f01611cbe0b9872e82b305b40ac40d181a226c2251c63b09451cd62c987348d43164c35046cd87ce1b32162c60905891d562cb875494f317dc53c4c4d8b3636fa121c59b04851e7e31e879e8163004c05847bb867e1eea20ac3f108292ff65f38bfd09a22fd2625d01716de0f6a066c0cd1b4d012e0259052825305e40944acb846a2b2a3c0c04906820f341ba45b18182364a194c3290c950a1614287808307060c2d84bb3891e196c28145eb8bba17ac2f18bb298730a1c0fc49f7897a0d7c23d89f68537134414d4c358606306a618cbdd0065308e091830b0566288260dc2b31ab53066247844e982f03ac07b844e9823168c82e4c0fa02e087a605c51313a12fb62f88de897bb168c43945ad8bf635ba2bfc57f0b59111608584448a47148c3e78bec949b33cc2d48cf69237074c0ea8b3088fb1674526417188fa05c45ee891b08ea315a48fc44b123d105627e8414835703640d54bf7967a0d2209ec12302790466026844b203a04625f6c2af05812e3e85f8b8e831f0a1c0c7831497c714b42ba4b2f8c0a19662f88658953300dc1b08a99011915062fb85410af616cc3278b2e97b7166c0ec875f0dd22cbe597852297b304245464bc59e4a3cd41658ee2960712f487b4991820a04244c8491f809a3f5c1bb48d586920df238bc0ab0e2d19c6338891f020e042c46a491f923e04145814bc1819a027a5dac65f10e52e5e181830b172d25961f48d0a90e321c44b2415981da06140ac472f819a026e022809a827b041409e872f0f8d2ece1a48380975f455c619452583ae1494161485f8ebe1ba442f85228b8b17147f247a58b8216f426187a48a4b1f3c2924bad8b4609825d4c023003204525d3cba7020e04244c44ba7935e04145834b9f973e26a40828afc973f041c0848980973327340828b3e972319241994b8b9dee3b340998e64970f321c2688cb4970b32e424e8cd0969f335c2658cf48fb30ab43ec4b4d8b420fea40ac42310292d2e807915095f3085c1754a5b855a2a2c3c48fd291bf034404c46bf8c7a417232bc5a30cad19061f281830ccd0d161e69130829f1904183830b11bd02961f280c3077a12940a786bf216a029434883a5000a02320dcc1b90689291e13c8a468ab3153c0a34553867e1a4a07dc0f901f6154a0fac0b903e9154e2a985590bdd291e12282a2828f051c0fb49ad86923fba1a2c3451a01051e0a380ad004a0df2033c0c700cd1c3670c870d1c79263657c8303170d25b65e08303170923d6183830b169d1cf61838af88c83190447a469d8d3a1cf24b4c30b1699249e44f8926910f221c4c6896d021225a24c6c105020e291a443c8b7110e042c4584987817e34ca08dc045023508361068f3d1eb607fc735420d841a081c1008e3a841b3c941068e4491330bfc0c782f88ce322644d68109130d0f0e1e18670913f227c860898c840b296c5c58b4b040a296c5c58b4b1c712da65b4830317592e2e52d820b041a08047214205840a38da5bec017004a0dda554c5951551235e2cf836911ad1ec63d88dca96eb01fc041864904bd2dc6059801f06f92dae0998ec896a3183c0918d309697081c107820d1e4520de2cf88369693362c1604b43868e1cac1ed4b3d804a008c15c4b3b8b3e114259ac3691b462742599c6370b2a13142a147dd8b261f72592d0ef10712c862b58b20956716841b78df48563097c067809a82030ac408082be949b12fc2a14a298c0a34bc84d49e993d22c940ea8a4c8dbb013c36e837693af275c5148ab2965f173415e4b238b362c8a4d8c3d10ec10a76063829c931726c4084898a8c0f15ac64e45ff8c0e17fc4a2429981920a62595c1d70869151e3068546964f0c0c7e1831d042a422a591c1d914f927de4fb8de68daf005c36b4b2183ae29f258ec5a108a92c5e1c58f7e88030da41dd427f880209fa52dca5b1aa2390252dca5b040607fc7994a5b9e5208247a6475983721d620e5c6010b36072a520c603099240924e7ca5b1482075c4e74b138ef60d040144b05809a0eea175c30b05660baa3dac4230f692bfe2cf844c95f32f141858b5095e702fc0334aef87e20e0a406c80d1e7a3de40fe8f5a901b203410582011e8d203679782051e491ec63d8880c95d317d4261854295c3196c247845293db2ec45b88cae8abf157c5708a3a93b728cc4f681d913b52b8e0e981d51665157e5718a310abe28d2571c5650ad63392570cced0ac233ca569c56d19d900be0178064959f007c1ba4acb8056022a094c0e502512b16072814e957f013408a41e78a62079a558c37500460452557c15d05252aae0158064954b00545524a5f94a244cc52f429984d641dc14c4aa580460dd211dc3e704761b3254cc5870d290a0606b807283e7144c2b884548383070414081f2952f083470443af86820eba54ac05500ae0b52545c1091a912a0624184c3197529f653e85bf153129f689386168cab17dc32a4a7b88c6410a0f3c04f03cd29d607e844e94df3f1c1dd4a638972150a52cc04f0f4d1a7e305869e94af28dc527c5951419292e3058d3f0d2d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34148a440bd8986042c6a6404b817a10ec219861316e215740c7899b0a261684436804b163a230c0e6866f14f645b20c7c43b086615740c78619132a02f40c782d3087615742898b1d039a10cc4368b7115663f1c30c8d0522da2e54156909b0cd61b9c32786e9089a1bcc3c9870b060e254450242d38866157405e818f0a26168458e8619087612bc4ce8433087602f40c7855d0a262c740e686191a0a17c4169916c895f17f43098ff705ba440403142d3a136193c6a4857a831f10ec0a9c613133502f6257843b0c26266c28984330aba229c05e85df0bda10a48b284c705f2063c17f40bd94ee29b445588a722da12bc30984330876266c16d855d0c322dc46c6904305a603f418087d1077202741b78751180229a41d684c703a602f40a948a7886610ec2ae86131336186425788ab14d627fc53b82d3855a18148218ad105a6080445344af895e068453644af915610cc2ae843b0c26266c30c9159095e2fd253bc43b14e334e44824a6d887615742198613133618644ca88ab8be210ec6b18d050f3240ec219855d0c26266c30c8a7114da22ac53b4a7188762b9421d8d050be2358c2bd864f22a22812534ca69096e29b2535cad9096e2b7a455ca6b14e110ee2b788ab179a157421d8513163a33a48b64bcd8ade22ac2b784330aba10ec30c8dd90276283468c8a24974330a462882c51865067e5e38ba1179a23cc5d8819f176d2b4669d8fce8c33144c6a34469967229445688af9168110ee2b48c86886710cc5f084330ade285a219c433087611a2219c43322d910ee8b6847f086732242ae8cbb0c0a18643c48731208643ec0e6843b0866361c2cf8cf899773bfc80386050c321e2439886e90a2632ec2c884511b0e0d3c0e68db49ac730342cb8a72888b0abc2224d618c7618dc52e4b3b86ca2cea6a8c9271671352e289833f22c93526606859517ad351e1b48b3a9a87253c2cb88c099f3369421e84c1186515967e289d88ac7158c50285651811158e2b785631469113667c859518a1012e00a836f089a157446185fb16e211442f485e30bba012a3d6c7ad005111365b8855d089a11541b7879c9a7f4404021844c9a270c148044c6d8d7a31b25f4c4bd19751eb61d487ac915711cc24588aa960b2c142274bd38c0212cc26590228097012c1dc4afb9e0a232c23b8afa8f4b041c3d2443f884612e421f49478972251a4cdcad317d126565e9899513352fa65a287890dd2301457282ad057a075c50247d597fa132c2698be88907120c3ea4a2182462882525c12309a6292a573cae7012e34a25cbc10b1b312d163028616959f344c60249ff93fe2e5c5a249ff86062b3a453c8a7024627fa552caa518d912be25b8bd482d305a4257413d88e204f269cc47717dd34d67e3844e97a712e42628bd29a67164482e4995896e2652698cd77140926764ce84c5097e2f524cec99d097a2652696c1311df902de05680b7034934a6227842b10b1349e6938d29077a0edc74e4d299f260f0474f4d279d423e741df8f94980f3bb477182091c41216642c817495cf113c1fa842b085221646934add95ce231c23b8adc97d7301c480847717d527f684d81cd13f92fee1a78655a17619525f3cbfb11fa11dc5f34d278b8e0dd2520c4b3148127f686a8bac817b02f44fe4b3d967a2352692c5ed11a9033e50190aa813f033c04f4d2382463c02501c10b020e231a05ec0bd1405346e1af88f69a2b164c6064d138b3629ca4fbcbdd00e90c7618e8215051e20623b2c5a316a51706260835f13ee16fc2e087651b553446084890488d311a45f74d0f8b46025c12f4d0b9f6e3eb42528f1c91a70dbc46983b89a0b18e45fc4d01830a05b40d24cff80fe046c0138fc719d70d8c1dd42a781b20a9a674c1cd20851f5608487d483ff3d0c74181ff1ed5216e305830b10b507b615981ed06120b4266ec5fb0b423fda669cebf1c1607fc75947fd8ffa3b1a666ce1d03fa386a665c5a120b933061568510927b18e449e4cb7855a236a5d6c097175927de2cc89f6996b112c2aa4caf8c220eaa655c2031d0532a61048e4a8b8f01342e34c9b9e5e189c79849e993ae27a264cc5851ee532365698dd685330f9c14c4a6b94d629a426987b495a72b4c644c6eb180a321e2b78a3095a7304c5698a3a92db42cc0144445888a042c4b64c7b80ee01f474549478292251a63cc291159131c603d807700fa3a5a636cfc707712d6e4e585951349010602081e48e3f1c7c05c8b5a98d7062c2814963897a258a634c48b08e624c2136ccd5193a1344677421b8896045a0d9c1b304da086a5b5cb6b1cbd31962fb84c30216366a62ccc59134a12fc61d4c6381063702630c45702512fce26584c917e531762628908973f2e9c44d810b11b1076e1f381da97070a847ba4b5b81ba1062526ca4d19f92c2e20085e913a126ce0a289b29613121c8834acf860e2d6a009c013159d283e63b8595183d26ce507831e9327264c56b810511e5249e2ca8af4913f227c49389b3020a2c2a4c5c59317d924965af85991705236e3028d98887f052421f91328d93013c364489d973e246408588ce8f6f1edc4c58107020a2c223dbc925113a042c46d45c3860a170c3db4b999732255262cc4bd098a270262bc2af03ae1cd262ac28107bd09be139826f1e8925b66a582c091eb23d44b64b2b8616) (ReplayFast.packedGroup 6 0x181402586170f121bf400880750a15040602586050c2e1e2c2f885af0202243c49e89368203181430b878b0be20044464893d119d03fe0d88039116623bc36c88a481c718dc30985930cb212e45f38473125100e607f801d0096109432a8afb0c0a185c3c486e90072278449140398c2636c2008c6050c2e1e2437487c7145200e43c386f3055a2a543b686370be2164c2848a011a3a07440718ae9165e1dfc08085c109720ce429b8011084e161c23983608cab1954335c8c708e6233232ac6050096185c3c4875f08c60ab46cc80fd07ea0d3c41c865506d219ac2e0890b08e623da335c89308e6223232ac6e90c26268c2398bea884b0074245847701fe181402586130c2e1e243748add0f96266208fc6050c2e1e2437486371346164c68e834f07ea03f43e3897f084a2c3207fc01d01fe06c432a81ce81c700e430b87890eda18dc2f88509140234740e8877f01c60ce408f86d28cab181402586170f26198c3c386f30f121bf4374875f0f16118c2f888d9055a426c3e389fd039a03f41a5844f07ea0d3c41c89490b420dbc59382e911c2238c28fc59512790ba67e385ed133608940f58f8d05f106c600e848b1a7103fe479801d091611dc5c9401d81fe007447888ad1672012c30286150f0e1bcc3c486e903620c1c4a9401d803a03fc02586050c2a1e24374866b16710076174804b0c0a18543c486e901fe2ce4095801d1326454450a401d8096181430a87890dd203fc59c909b039a00743e380fd166a0ba43c585f11bb219548a88ac2803b0ba402586050c2a1e2437480ff16720074517915115710ba607f8b390096181430a87890dd203fc0958c770c26012c30286150a3e1e2437487930cc61da416f82e901fe28da3b4c04b0c0a18543c486e90a3e1e4c33189fd0f1603fc2f88db30ed21184620893d19791da628f804b0c0a18543c486e90f26198c4fe80ff1b661e2c2f88655941624f4511451f81fe2f1a230c1d72135117e0918b14886314c46be40ff81fe012c47988af0c0a18543c386f30f121ba44ab830711b206c6302909b0cf207f47e740ff836203fc02586050c2a1e1c39d87890dd210c45a08b15058a2c7a218c12b0f3506c607f8826833f2eb41538d0e81ff03fc0cf861305be06c402586050c2a1e4c33187870e761bcc7ea87890dd21e2c2f8843108c22944148845f168111865a08769060e144c5598ae5035a018472f8b15032635c2218c2ad21361f1c0e680fd166a2e842ca893d1916263466840ff8096181430a85f113d61fec50d812301fe14fc23042e9a1361f1c0e680fd0b42277c02182e90641067e0cf81b085d30a3c2c081c104b5067e02586050c2a1e243748ad70f8e426c07e81cd166a067a0d8c1b105d2012c4a486050c2a1e2437489c50f962cc20d8c2e90096181430a87890dd21d7c31b85931b1210c40d888a911122ba446541b18862012c17486050c2a1e24374875f1b1222a42c98637160e06c44c444318096181430a87890ebe20e437486370862147c46c44318096181430a87890ebe20e46c4859305d21ba431b888f0c0a18543c486e90a3e19544c489ff0972345a174c2e91292012c174861305be327409185791a590ba6218804b0c0a18543c4875f1b1207542c98b210c0a18543c4875f0eda29441748af5044e054a218c04b1186285c21889ea9323097c7fd82609187230c4f548ed81123a8a445c88b132223b2504c11302221e72501cb3513a2044c08888d70f39257e1018f6e8f4f35f43d386569153075c21888a90f96257a4ffc6050c2a1e4c33183210c0a18543c8867b0246050410489e6932722fc0958a9092f32e7c5d38922911f2b5c4c987c68f371e6c63f4769911e3c445a044318b263f243c386370c0a0ab4218907085d3164c17440cf9406033c4bc47178e2e1da2174ca270a122c940e6834f05d11cf6261873c904f209c5d549a3962226dc3e5892c93373f1c11286bc931b0c1c6ad40ff8f121ba43c3909b01fe1f1a230c7870e761e24374846120ce42ea32acb150a3f410c1a7851f0ca917062fb8b3288f711ec2e045c5817e2b2a2dec5bd0b89258e2378a40906f20dc4aec5151675254603c8c7a80db191c130806d04bd21c631d8870918b014c83a44398cb610e20edc26b03b5171631f85c48fb318143ec40a582fa02923dfc63b0f7d0076025861b0f0e1bcc591801d14c9142e4588da1118903fe01c86f3055a2a5431b80fe85d3343c17489dc803b22fc00e8a9f186a29721a9c3530a1614823aac2ad0ea9230e30d87890dd21d7c31b850917f620e2455c4b915d91e962ef8d248d9f405c1eb45b197e23ea2287c35d06b2242226ec0770b6110c62f885091a3a10c429c442589722cba139c30b183507c60258b2e836317c43d28a8081ff03fc37981231ab60b540d8827303e21b3c26e850f084a14e2453c91d0986225a413c82715ad21ee43d8a0110ed223e6ef8b38904f296c5d846078c0e286a3e8cc17226d1cf6260888e8cd7272c3e5894e8c3313144e24563945a11bc50d44c7898e26bc25f8c6e898f12ec26189c0895f0ab405e44a996ce2da418284a8889b268c60f84c5135d10ee39e898c88672e1c2658c9287db2e941818b6085a7258c50484bf12b9060e1f681828133006404c404b8096158a048c157107a05d417f809109fe0cac0058826831f)) (q (ReplayFast.packedGroup 6 0x17ec1b3836f227e0ba41e385490aed0f1e5ba913f163a21b43ce866f02220242197c5f119b632e428f8c3a8327181430a878b032600cc6b08dd90be22adc6aa8a848207040c00e801103423f32081c01d0022040c2d085fb05621e84475804b0c0a18543c386f306723fdc09d804b0c0a18543c482ad0be20cbc1a78b4d0a0a144c1e3877e865f012c30286150f121cc4197841a878f012c30286150f1e16dc226842118fe0f1c60f444d99a233242128cc4883722b4619432f8096181430a87890e620cbc1e38da51972106c5fc43c798de319c3158bd28673178c0148b4d0602003c7e7806321fa42bc18b432f99a2369463f42d38662098412d800d1bc20cc4197858082070a0c081801d0baa0042158c28322e62bd430282831672249c59c863717d22ca2141c01d03a30684008418f8616240a044c10b105a3bec30a401d81121134025818f18ee283c00e418f8c0a012c0c786170f121ba45ad89e11aa1063e30280890096063c57a8afb15ca18543c48731078e2c520c7c089089a063c02581d0831f063c4e541d18c0a0ce20c7c04b0039027e06a82608113027c04481d10096181430b8789013e0b4c0448f210915027e0c7809f01120b4c1418c59229218dc62442838096186c3c486430dfa16843098d8506de0ac4041821506ce31441758b5f227e30a440a8c32831f0b4c141847d0b3a12f420d818e8b3b0224169804b0c361e24245c9c10b82336a23ec04b0c361e4431980890b2a336c606849d16050b4e4c48af50c0a012c30b87890be22ccc59c428385062814242804b0c0a185c1418a0d0f2218cc2798a048507022451641938c0a41548a8409f813e022402582831bb2064c169890f08fa1214682899d165d11f64b88a7f098a2cbc31c8aa685a7104c30d87890dd2454462c8ab714e62a143c184071be1064e8b9819285070224209809f0096118c30d87890dd20a0c6ec915105a631645398a85080e118c309878305ba3742169c089156d0a0e23181938be2012c30d87890326260c6e68782832718fc594898914a211f457a409f809602242ce82d317da28f2044c0110cbe02242d085ad0bca178c3d088d3169a00a4158811f20da0a0c3b083a901cd022602586130326027c390860509160b74697890122a2262457a8ae511b20224478448b93d6259c2458105115d122e3028d9113d5064e0c98bc10c260b74074848b04ea255a245c8af140a28344b389d9091623b20c9c6050022012c2fd861308c6185416e878901d21ba4480897d1722064c4b4915112f525f60318ff692f722bc3e5896692d327ac46c8b150246301a4abcf391cce08247bb4953940a27ac4b3894f89161f6213acc6914e1032e13a80ca921f074c514490194a225d43e588c091fb11c482d484b90963cd2406c20d1ffe2032478c0611bfd1b8e3718a3a911f223c51b46e398f22f2a0f8c8f10dc5040e6ec810303e123de47b8a3083e31f9c0f848f78b3228322cec9d90b3a2832478c4b3097a281a471ccf70b2633b23a2c7450fe921c625c887091c30d5c48746cb8be61b2a456cda5183d21a666a85991875212643489048b7f16fc45645378a6e130c25a89be8d731ae4424430386060c1c4b4489985f2226418a48a5914a2b22467c8f91a362402466c30b060e2d1a465d02907b9232605c900491572324676430397020c0c5de4433886622aa464c599189d0ac6158825a918f30b41838b9a9187244c2cc8948915b17cc80844338866331c2648ca4915710cc66c48a58b3633b23fdc90d00c2281a24cc57915a61262369cb6b1de116c6323802916261b4a0d8c1b11015126624c85b08db31fec36c47698ed222941c783951ef9229672b83871ca91da63b48e588fab129473d4399914a1f541cc838d072639c2454ce0703fa3822452c7d5114a0e3c1c38e80914b39dc1ca8fb2911f164c51847d58faa223c1c4838b1d09223e73e83911f7921a64348942911b013c1ba48898776235c7e345a98b523032434c4071225209e32e8cae8ffb3d5c09b8ee88ff71fec724838f1ebd1fee1ca83871c8d1f567da8faf072e39ca3cdc79b1aca38fc1018f308f373d246548f2686ef01341bb476d8eda080c3fe476d9d8604cc7754769962e3e1236cce4b1ec20e2c7b341b18db2080c0d846d99eda32647bd46d387be452a05ac0ab016a069a335d0b1034d16263ea8bfd17e6300a24ec49d0b111956030813e8b5f15c440045a99db230522c4cc9719c2134c5c2449d893a21a45c24587817243a21b6c35d06da383a2a3d015031914de63384b9135d11ce24584731259040608084c5115514862908981096a25f2290c4c309722bf2285cbad103235f432b81bb0106013c1a08a59107a3fca20dc48509e6106c7e5407f810601fc6a044278b96110a212c50d0b52151a19cc2ad172d07460e8848508e6309a0e8cbd108de2f520e7c6130aed06c67318e6d0b0a394208fc00d0e860982080c97b096e260207fc98909722c7a04cc09907b1038e31b85090a4200e62c48538802300440d8894e803b181431b8658802300440e7801c802300e400e81b10022181402586170f16118c83185970cd628a40e68b0b0be2038c239890b127a24a2071c8f7127a23f2008c01d03620044025860508c6184c08f8473111a038c5f5401181fe06c401c801d0202004481e892c8023) (ReplayFast.packedGroup 6 0xc2c5ac85f30bf227dc5eb8599127a2fe2286c6110ab51356384849f9faa13545f742d18c160b4424f869685ab0c2c51041eb97de241409181eb181230543058ae5055a143416a81ef140914360f58c09182a182c57282ad0bee341433e8c0d0a1a14ec2118bf883d72b9430885710a261cf41a886db17de352c0f5890514e6303460a860b055a048c16a86f50dd21bf454587cb15f22f844cf8b5915c200ca39ec73d0b424194062c5130ae218448b280c520d11cf630885710a2619d419f873d22c91d7e3748731057e173c869473da0d21be605c8b648a87150c5df41cb83962522375caad052228920dcc4290bbe17a42b89165085617b42f285fd08a60fd432481b903e50ebe1d78ff10a051b7e32482a11986453412f46db8ae22c7235eca8d14262c0233bc033045519be7318e69094a38b2237c46f2061196604a81e48c7f197c144462f967a0df22a5c54b1a3d18ae1f183b70d451866332895a8c2b31141838b9c8bab175430a88b289db04e427681371d51185614888c08bab0a4447945d381721b6a2e0ccc30355027e006809f00e516fe1c18381015a430a2deca85080e2ada2cec36915fd15a659a801c8ab715c41d9454394620a4455d41dda302077228bc86d004e077c41b41dd8b42145c0ee83fa86df0da41b74347868e2bbc83383d689c340d427045298bae419c22841f18a5607c228fc1d708f1146e26f837e898f0a445284499893242e44ec449983aa07644f544919196104a0e5c1cb1142075c458447b97521eea234c1130b8e0ee222cc63b0c6e239a20ec3270cde0dac08983f485ff18d44154047808e237a178d01718960f72174c2e9108d0aee35e83ba839707643f641b388b20f620adc1010021025604a8dfa82af055c17f413b8c5e2c7a080c6eb01fe068409d81b30202168c5a2878905760d3c1b1836b09221d7c41c86fd01fe04ec0d985fd0202168c04b8b39039605d40a2815b0e5a20645d6821503760bc401381571711072e07e81110396009a15dc0ff027604044ee847b1af9072e3748b391b06075c89981cd1a1e08944f9410181fe04ec03a80ff0342072c1a78b450f121d7c41c87871faa04020e5c0ff03422d143c3873b1faa1e240d9849907720fd420e84630fce18143af85f308d204042848d890efe0aec0e5449981fe03f40d08b450f0e3f54234878888f70fbc0c644698dd21d7c0808d8914be11a43c2410196722f6c55a8a5d153e2cac080441b8bb6174a0d9c6130366146c16e8498827700f40e68a29007a073409d86051fca142459c4339804a393a0e5c1cb1682128423d41cb86722cb20d9c1a101ff03fc00841658dbe06ca07fc6eb01fe2d0451481d7147904065918ac681ff156c0e581010b4603fc0b285fd176a14a44c5416595aa156c3c485930c6a17cc0b284c70a85059607f81cb0202168c20d8bb481ff147c300855b1a3a0d3c0e58ad50202164c3c486fd0dd218d45f68ae902ca14a432f8fe107760ee423180fd1b1a03fa0b2cb67160e1a6c0b291328a3f156c2c9851f1311156e59c8ad50f121ba42308a368397072c56a87890dd224020e5c60103962ce454189ea88d32b543c486fd039611a2294c529096612e44e04529997212fc4df441b8c260b7408b89791a9d040628d841b0ad60404506441b883613be24581cd1451106e57a810189160734080859909de29f2080cbb90b32122c0e681010835110e1af844289df15a40a9448b807a0042244c73d18ba224223ec50f119d11ee58a902b11b111562278b0515620eea226c36911110c9e2148cea853718e41934169897205a2022c04519fd060e13b8182846f182414d422782c22272028c3b900a231b20c7c6390c6e288a09dc59915e9040e59189d8807b012c081803d044e04ec5908a3c827716646284103807a0074677403d807a089c00e81030916063c09d847b1419063e113803d020611545bf8aab1459040e00e8c43020612f401e845515aa1e1c00e818f17d9040e22a801d19a900f622a8ad50f121d7c113801d1b6608dc226855b0c0218d423e8509007a040a23ecad50f121d7c3008cdb146e12f40eb803d0a52217c2e5834f01fa0ee424e85ed0cee3322226cc4315aa1e443198cd5129209b425e848909dd08de00e8db308aa2b543c4875f044e16f42ce8ad50f12180431a847d089a142411b45bd803a310c6398ce719aa1ddc65f459d941a075c6c4885f1222042460e455b941a075c6c48c4888ab068422a447d898211f2245c59908f623da22ac227003a36cc22a848b1642283228fc60112ce39744e5448b96422fb4262896688ab310c30c845488fb166486b447b95562d7a22ac6010c6a36cc32c4227844e2d02226ccdb189211ec63b4227803a184c5e4844d15aa1e243af8af51672089c572418f9faa21a4492818f197d113600e8b30883716f42df8658878f156c55d4339961e23441628b1a865f1f3c6ba42e986be0d645f242d384d61032158c1d31e5d0a0e05c86f883e317a450483b8832717ec22a85e30c9504ee25e8bec803b0074141813a812344fc33780270896024209dc605009604ec081c1f114ae196200ec283003a012c30286170f163c84197401d85060074008810305620ab4302804b0c2618543c386f30326168447587a10672332c5ba836f05d20b4a1b7cb4d1412277a174cccb16ea))) (q (q (ReplayFast.packedGroup 6 0x1760988ee8805702c40b08e91015a020c7a8800f1c8a00ac7a380c302663b04026816d1e1a05e40698f5b07860e5c033868321ba01742e2808b1e4a3d14118909e81a7112c7488e4500a63d1c03b85530d923d747928581047502c605680831ea2003c72280b11eae1ff409c8ec101d62afa058c0ad01063d440078e45016202ce0308038816302b40da8f5907ca02c47ad80831ea2003c72280531e8e3a4406180770aa63d7413580b309d2034c36684dd081a08c479283b50a621722059c1a7035205dc18c8298816302b40418f51001e3914055c3970071023e7ab87fd027204bc7604083815a020c1c580731c89020e74883c1069e100c0a8808f01561c5404140ab8326391402983c10e2a02c411887410d2a169c35184e90b820cc411887410d163d3c0c98d9d1b3e02ac13782490c9502ae7a780c300ee02aa058c7151e9e064c7228053018601dc05680b102c21b9434582a304c602ae333817f02f602aa058c7151e9e064c72280530782030c03b80ad01621c9415182630cce19040bf817b1eb23ba40798f0c81631a8c274866a81073d3c0408083010a45847868f4507b20b9c417408f82a239147a38e9101620f04347872905ca023c2058231046a3c940598f5c81633d1c72283c100ee1a1405880f71d8204bc0298ee90242076c2a58f5c824304845f740f79b3a367c0998ee901ea44dc01180f70a920e020e4c6ad0285064e1f383e51eba09fc7ac417d815a01c20b2c3c115310546056807281eb03d489b40d382fa034a0a5c6890b4e18ac06740e787c63d4a056c0ad0071036e0978ee881a7060405540b18bd602c2067d0171ea502b605680cf16ca3d42067c0db1eaa0e2c0698e448197010c7a840bb930e023c11882351e4a02ce1428f4481573c343a88ee88143189c0b8879a80db184424a40358c22114a00ac0cf11f2265c0828ada800f178c4e9800b02ba18f42d08007163a351c22881cd069e00541a283d1001a0cd4146803907261c1434c8c6716f626fc2228b1e802b005403887430156039c12e4015a02e1eb2003c015000e14c4125806c800f18f400a8de1001605746e485e70bc6176c2f283b50b4208c426a8365023e2abc16682cf00ae02841308297075200d41e48b73000e0cd41ce817d0195028631e8de1059e015c11883d1048e0cd418b81fd01421a4c1ce40a18d9a28940a589f4802b178c4e9800b0b42005412f80a1045a0d140a840158a620054036d0170e990056298800b076a08c400a83cb07421394014831b155e0c4c191837f223242cc19b896503d20b3c38e858502c9005629885a10d9d002e04b85a10bf6002c00a8025004600641b287a713ba140427e834d0c7a1abc42c40158016025c2d085fb002a103c28090a70ef5005604b85a107b6002c03680b9033600542e983150a1501b62d0875a8017005400580bb00da257405940bb8cae036c20c40b3802a002c800406d802a0634218819e802b0054036853113ba35f41f781a10319029e31e8e8920c101b60538097175a0dbc2d085fb0e5a17942ed85e30bce01b43ca84d5004215540ba4015814e025c2d0886d12ba145c05d8015045e064c195883c814f021405380b30342106205dc5fb0b4206640e488190e5a02ec1fb81508393067404b895d0342077c43685a1048a072405c90010833106432b41c98bf6039c0e48a4310790c7628280fd22661b9c37490ed0e160c743784505812e26cc0ba42ed860a025c35b870b0dd21bf48998dc505d90b0616087670dde149c213c62d084d13c626484b30fc913562fd83fb0c8e17ba24fcf671f0a080c73e44838af2323218fc31f13b50ec60898fc6863f0c7c571910b14a50c7e5198ae31579035e00c80d700c618f480b907d00510ace80b802881af18f40068071015a035c83585b082a718441d840398072304c0258c150072304c0a98ae50072304c56a87890dd2424457280391826180400e82b316b216ec07e8b3517c2120c48242b38072304c1598b9515aa1e3c2db87890e62180418f85050a2630242d48544863f17ec01c8c13003a167c5da8bff15ca27441fd8be1069e34446d742b38072304c56a87890f26198c3c386f30dd2281452a8ae483d709d4821403980720c7c5ca403989e230541598bff007207ac60285f90cba156c4cf89f716b2135424f86e68ab72b9432e84f1120a07ac60285f30bf204142ad8bdd17f22d6468a88708ab7241408282b317fe12fc0f58c050be634145398acf2129135657281eb1a62301218fcc1505662ffc01c84d5063d0ace159899f15ca0ab401c89050f961b9c3798d5b17dd14ee6958d5a856717e40f58c050cb613c44fb8b5917de0acc572803903d63014502890516a21182278c1eb180a2f5c2cc80390be630545f783cf17f100e60f58c05182a17e4183830b172a2d6432e863d0a7600e401989f709e100e660681eb180a3054572853b14e60764156860b1a0a267c2ad8bff0af62f842478039020a241201cc50903b217cc16087ab00721b9a2bdc5090be6341408582c10dce14e420f8bee8ab707ac6028ae50a7629cc0ec8acf055a17cc68284bf0fed0a6e21184d3053514ee29d899f182a0c1c5ca8a0503d6301457284610c9e075c1858b590c7a19742f98d051a2a31942bd8be11822265229dcc15060e2e5450281eb180a2b94230902f0cba) (ReplayFast.packedGroup 6 0x8f42e890ed189a09042c5858d0de203040b183bf04ee0fac0bd90d081a7175445740d186b216642b681d71b2e1182067ccfd060a2f2a065cde50881031e0b78716817f222c4bb40bb829a0782058c5090d9502be4e8801c815b073407e8568814b33ec47240a3839a07aa01ac571006902862608d571ada0d5c5f7409f813e4194395409f8e56138c04dc51507f5023e4af8e5e811b2984566830514cd02262618088811714e428e843c810b119431a85f520dd020e1348b1f16821e8c46c8b150f0e1cec16240718c06012c4b1846f08060e6c813406ba202027a034c56d0fb901960a4869a807f17dc5a5402f93ca0754524402d83c600b455d8b3105c200fa016c065005e12640168a2914a100b6017806500d212640f182a100d62b5c263802c80d700bc0328b2280d3040c4f54065805e078c1e38bc905b200fc2b590a9115e11dc303403f8542150c1588a30805f0a8437181e3063e00b61708f2e801f08140508580800b00bc7aa8005001e00fa002c02f1eaa00b40028f5102a23914056838f229e3d5a007c02f1eaa00b40a88e45001e36746cf8065136208cc748406597de405c7a983e900ca00147a88337001e1a0433283a509a6241a032c0d3005f405c7a980051ea20544722800f07160a74017868109d2199426f895b17e63d62016c0051ea2054472290171ea6003c1f883fd1eaa3d641c5829d005e2fbc34084c90c31001619f837d22c6419c09883fd1eb205447228b6f1eaa031c7ae83e10a7e0014760802d00a6405c7a9807d001e3ba40c0806900ca3d1c1358183118a3d3c1e185810b0e0bd4298804f0e4501a60a88e45018e3d7480b8f5300fa3d1440582710afe340a032cf5d07fa3d640a88e45018e14fc02990171ea601f403281831e9d019605c8710808b0e3401c403f89ca3d6201bc38f007100c62038038805f0a740db862a800b036c0028f51014a3d5c01b800f1b3a367c017802301de03c40768f0d007e022c7228031008a3d5405880690d021a940658128808b022c722802f000a3d446ce8d9f01460f9c2a88f5c807f03c40778023000a3d440528f571b3a367c1c3838d019d00be0028f51014a3d5c056802f071e023a017c0051ea2029401b8083015a36746cf803f1eb213e40c584f71eaa02bc8708e45005e028c74883e72242026c7ae825718c60a2c15d8044807f056478680a51eae020c274800f015a115c63086ab0d5216ac343848d085e023c01b800f1362046c7484005809a02b400280711c8900160028b6f1ea900160028e91005e0ed41de808c805f003c0528f57072a26c434485a70d06437405f808309d210241f383e31eba3d4c04280bb03263d1a002c0a51eae00dc00780ad2242026c06883cd076a3d547a983e301be39140638395007e1ca43938685043a00bc032806b1e4a0014128824b074e0f0c2a981b081bf01340be403f806e03447aa80ad013602947ab808309d2031c1ca803e819f3d547ad80b187e21532052c0cf014a3d44026844b067e1b1c1b9859f05e1029604180a50161033e0568083006e36746cf91210136168c06784fb1ea9033e05680370136448420180cf0896303a067c037022d028e01b808309d2003c057829d036e1a8a01bc03702e63a4201fc3b5079a039c2044037a1c200dc7a88161010605b40cd81a11e1a036c0078179007e13dc27e8f591eae318435390a5158a12947f88f52807f391405f805300ee3d54051803f07c6033a051cf551c8a02fc3458d0d019d00fe0bc80a30cce341c131830905c60c347a74037806e02fc8708e44806f020c05680371eae00fc0b0800f1c8a1c6c058c4fd1ea900de06d803708ae037c7ac408da0323d4a01bc03702c202c434886e5011a034e7aa83b507e202b420b40b1801e1aa4094816d1e1901a6722800f00d226c41e1820d04a23a42057c0ad076a0f0404d8e90814b029401c4083815e020c0b88f56815f124c041c00f00563d540418f57016202bc47f40cb88ae032a057c0af067e00ac7aa80831eae13ac065c6f71eb102be0458e4500563d540418f571ea202bc007814b053902c60568387072a3d44722804d00e102be27584df1eb1020e05783b5010502be0158f5508963d44052842f001e02b401f8e4500620a74341857d06c20cdc06740a5815a0e2c047c03f1c89022e056803e810700ac7aa800f109101762ef85ed135900ae1f8818c801f0544722808f001e3d5427e80ad1fe9003e007800d001e100c722802b00ba3b0480b8067a0e6087c397405d80ba3912015c00f015a36746cf802b1d820176099805c80571cbc0b983d51ff2061c10d87fc801f3a4401581851e1a019c0988ee901063d4472287fd02663b0422580e503123d3c00780af03260154061811702c2066439b82a71e89019e04180ca805704c4774802b1eae1ff409a8e4521c23b02015c0831ea2003c0988ee900aa3a4406180ad1b3a367c0218e4502663b0402687151e9e00ac0d281ab1a02058427a84ff1e1a192c7ac80e507ca029439b8f531e8a0d0413c824922d208aa015c0831ea204c477480431c8a04cc760844b009a00ac0d0811c8057003c19881311dd2367405680831ea2010c72281331d821c547a780551d22030c6cf81a702c205b43258f0d01ca1c147ac83e50e6e3d1413c82490ced003e0418f51015a003c722808f0056)) (q (ReplayFast.packedGroup 6 0x612034cd090ec636e40038fde80bf074c7578a728037006c193805ba02a0df200dc65d0bf230c400d844f07ea34a41ea8fec803700bc32e8163007a006c01c847508da24fc0348940803703f406c85f90cba30c400d841d035e00bc098816302b200f40c481e30072016c75781ca80b71894156860f1dca38fc16180550246049c09286ed0dce23a42d986f303da25248768dc30e76016c02f85f70ada0d4c0718523213a25042e584cf08b906460e981d71575000606c8161007a0c94196817302da3cfc3cd8f311d1e3c2c0e080011e59062660890e10679061632e81b50511058e14485e5080104d619790a2805f00bc01e412983822d7207bc9791c0d00be017865d0c22114c2ae8b1501ee1f7465340f7805e197430884530ae2327205ac1d70ac22e3a038c32d00e101ae0fd81c318720be2017c06b11b200bc3e386ed0b6e328c5f7856712661094497402f80d600bc44988d901fa042c48b838120ce0f4a035cbef1946018403581ef01d20454725813502623872035cbef194600bc03580e9016a2ea41c040b580c207bc70480b503f101ae58a8bef00c2328c2b3802f02c607bc1568b49039a075c0e989b712de16840358185022e2c2c07b8128830b385416384810252269a0b1c0e917de0184651802f01b2061408b8e15090218340f7832502c638240fd81c3054a0be41858b62830b03645f780611946159c0f782ad0f960c945a486ed039a075c0ca8213051e06140c485e50c8e178c06f8029077609844e88780831319742d68c9c830b0ab45f7856700c207bc5a481d31541056602190e107e9039626081d70b320d7c1604071830a1e6a017c0e50cba00bc2298611194500be5f7855d02b203a40d080710b46167c0f1819100c2069c2438e3f031200bc588418983ae06220d3cb29192a1f74648407181d201c45a9419191b222e44968755125d05660d08bef01ca328c2b8815911b2242c068892c82b3104c5f780e900c2325c2438e7d080e30a2072c65d0bf214fc5f780e5032215d400585a1036e41740358ff703ba07dc0ac41918cba17e422985db1fbe06440d08412832316fc833839881cb06840c885e50cba14fc2ef84530aea0a245f78b151262018420981a7153616f424380e4834f159c0e981ef1b1645420c8cbef01b22c5449880610ace079c0c881a703b506462278bef0ace14fc2fc8a8903de120408481b51dae3b0c30f819083cf2fbc58a893100c2159c07e8aa103b7074c16186ed032a07bc1084159882607bc01c853f02b103960728e7c83ab458400d41a781fa04240d341b781b20c9406f41b581d20cf20d5c1ab071e0e1c73f41ab9f620e5473a41a59b72342206cc1a501b1064e2339098822b0e041c1802503e90366413811519ae209c67a80d91946134423687071f4d036632e8827032606d40d58cf5075617742f085df17de06dc180830b01b22d5a0dbc82307762f7a06cc2f9066609e406c82a3148e2d320d5c03d035606dc0eb819305861bb42d9865d200615740d581d71b12209c67841b7904e33920dac115104e335c32e9003104e15d429881b50356328c5608a35007211b40e98f38836b19741d585db0b5a197480188270ae9045632e83ab0bb6177c0d081b5022a304466e8454822b19741d585df036a0eec8018c190342013408a802103ce1f442ed88270bf243840fb803d0b020a7c396852d1582246c5e241b5904e31d40d081ab104e328c4e484c3198225320d5c827166d064e41381a5166e064c0d28827129a042463a41a7889e316a083c10711b1069632e8827007a07bc0028c391b760cca0c9c65d0756177c53a418f83ae25220c5c47b06f906260e98a9c830f26ec2618c5e830b061c2768185026a33320c3ccd3115208241018eb0830b13b46af4183840a00f20c0cd8f1cc905f60918e2282f7018450f4179855a19fc1838d5903fa0b420bbc46d05fd059e4ae833882c70ab435d87c6818f031c0b780b682b3419c36c415183ae0b0c29284270ddd048639e8120829b075c01e414b8d620d641ae847d1342041457540f7891e196c2f283bb18320ebc021872f0f5903ce2cd87be81cf1cf40734071893a146a01ec0eb01e617f40a680f702a200f4618865d147604040388a30807b286c0a880f3007a28ec45780eb145a11c40a6863d0cba34cc4f585f7147a18d42788a24807b05444f5814b19d200f20a8ca1b144a27e40758a2d09921ec451e407181d628940798a2d00e2286a07bc9eb01d628b407b88ae829b27d450d80eb145a27ac15788af05aa28f20a5c0eb0ac503c62ec80f0818f061406341398982110a094c5fd1fed048628986da823718f45a94103896a22d2041c083167d038e2c980e281e317943d240eb947a03c44fc80eb115d03ce50b811b13d503c60d088af13d6259c51284b901e603c407e818f0206459a08dc8af023612d4512411d86ae00e208dc2ad0a22286a081c88f0b2217ec7fb8a370aca001c52740f792ce04f450d40f392a628ea078c96713d6286c15687cb020a1b9c37786f30c5218b46ad87f50602285c60c85ed144a12e40b3814502920bec4fa40eb81d6286a076ca210b9e10da075c307144a292c15689ea81cf15c41a840e5833a01ca06fc0d710fd036e3028307009619e2060c5951aa500ee0ec85090b2e0abc10b84d91c3e2a3c37686e70076) (ReplayFast.packedGroup 6 0x196c2fc80c301a20a2442884b710d5034643b807700f6313446e86e08187034440789f70185034614480c3900612dc40440bb817601e403e88070ffe370c3818631101212c440b40bb907601e403d8e1f03a603aa04cc0bb03420262053cff3014d02862fc8f191fbe1df442b84c110a1026605d8881018620a407180990002118c068876501420362068c07900ee1f5c3dc80d1100d038e0ae8dc8814302843d9903f0f99028603c807702121ea405087e90e7219343cb40d980f201dc3f087c1109a03463a28796818702ec4408001091e026403c8077103a1f1440287e3020a0344418863d0f1a12e42628765109d0266000848f10ae20a40008463018602640d087b28133000423180c300ee01ec084824301320004231810901a202840d087db0fde1f8431e863e8187130c06186c5205e1ccc06c810b1bb9036646c87f51041030e261807900ee1e5c083816a817721d44408079018612cc3be882901761f2426b874f0ca2370c08d87bc8177036441484b30efa01f403c80bb1f8212b443140bb8e9e19446e1865d0176214c35f8832817701f405d40d981b2236403e80bb1041036603e80790ed61d24399835b0fa5030e061885c81a325ac6e140c38f9a209432e807900f6030c42a884301a220d46e18e1f0dfe1c040e6902f0b6a174489980fd01b22cd44338a0110c9036603e8077109e371c20383c50efa0d3c82e85e50771034641287cd0186215432e85f90c7a04f43f4905d18624472061c4bb1981026639c864f025501c67628eed0266394a02fc097092235f202dc1ef19ad00ee8a08260805f415c0f2401589322aea009d17d06aa350a007c8e31272002c7dc40098c16183c65840018076197430884530a9e0364007910100020054209800902e200f40098849065a127a009c02f0cba00ec01a800f1b7244dc880805b002a00240b880130246389a007c0e901b20054004800e80b7016c32e809880b70364004865d007600d40d290e1002a003e01e832d001d00ee074865d005e00f40008015001205c401c803b02623aba01dc413109225340f780991ecd004e01e80d9065a1db2004c65d00020054209801301b20c9402d819909be0fd408981d514de1cbc0b681ad065a00ec1dd85e520ba10a402f803d075a16944a8823104b2070411080c303fe21140d583e1001100ee009865d077610a407140138cba004c01a9066802700ec32e800101a2070402f805b00261b5c85b80df20ba169412c809302e634d201dc0d90086017c0988015000200f432e9067006a104c19f86f721ce01c4061884900763d0202fc65d00be03cc1dd85330a62106c22940f380be19742ef85e508a614bc82e405f80b619742fc81e3067221f402f83bb07ea17941d8875920ba095c0dd8253220200041d68c710462005401e84130186137c1be83e1001206ac3b48cab0db1030e00a802f026200f42c48eaf0bfd002602d83f501b204c4217803d01e6047c0048e7f1ed2080c7c3400982c2030c3a0832502da0594345875300120cdc3338f8304ce3d9208fce951c06080c74d40f39cea3d8c1018f8080bf0ce4000888c80b7017c1fa8ba9002a016a068cdbb0daa00d436b4099822a18442a7845280bf005480a8b6480bb11b401c4015834200540ac802f0fa2000432e85f9013227c402f80d100ba1152068c03515dd026632e8099006a1c1a04cc0150002068422a84290ded00560d08131000200f4017865d01e6184401a845306e215740688099002a052c23a8d22813300bc01e800101e6197401a861108a615740688117007200f404c802e81a30dc408b88d90072230c08f80d108ce3b4c28788e081a32424068891c823f122446c86b103ae0db4068890881e71c1c57789f0813303a403084751c29022e1008a968077063c46c400181d2000446c802f0262022c01e4001805e0004098803b0eca0264140805f01ae1bda04cc0d90cba27c463584e7064a0fe4014408b9d5e00e201dc0f30002405c01d89f107fa1bdc0d18b65013100ee06c802f01d203cc045800100761974098803d0bf2103c5778fef031618445d480d70692114c155855d09b601c401c81cb057a1bbc316811f0d6224744538192823f0af437685b30072230439a86d1124103ce0d080008117167c32e8035068d00ee32e81e3006a006e2cf83468003022c01d8001003600f4017865d02e203cc08f8125024e3aec33881ef022a3c9a093c1d3110e3b1c10481fd1c2a051c7614125806a04944ac81cb027a275a092c9791d75047e19680d881e7419432e81e301c700d41c0408b8b4600ec000801b007a00bc3b284df000e022c07182c7059a075c35840e38b46003408f8c5481170ce46dc913700be00340218c3e80bf0dfc19e8457059100ee000801b01b219742fc8c3101c600ec04b832d10b236e45d6403b8036038c01785f90cba30c400086b90bee00f402f8125024e116447482af09b21b9c37790ed0c5a370c01d841f01e622ec45e88bf08ca183c045873481e723a407989488077247445b89210f8600ea093c03d0036038c32e802f000217e4618813100be04940f1810918de11c40918ee4824b074c0eb8bd90395017e0f1805f02e23aea02fc1d303ae275c4e78a2b1519000600d811701c617e432e8069005e04bc01e817121c20cf43b2800121c2017c0e540e382e2)))) (q (q (q (ReplayFast.packedGroup 6 0x7401c80a508fe184c2cf8d85069e012c30d87890e62004435c8d6b007211fc3098083011226e2008c01d009611fc30d87890dd200443098007007a020c8a88126814b00f413a80650096184c00e86050c2e1e4431987890dd200440418c7f22a22a4c0038c6f147201e2051c2e90071019603280108143134c03c4065820200e42398065024a028408081a1014501960ae812500f2040403280a10f461e243c386e90dfa1cec84d80df0b222ed405b82c509a6029205bca9d016e2db206fc1010f461e243c3873b00f217c409580df136e0b1444b40df83420492051c9c70fb2252a032c12503420284080804b00ca271c15686051b3204144a540658096197c05080df014603fc03c8ad5196e1e2408286fd00ca23a206fc04b0202270c1568ad50f121e1c7ea84ef0dfa180432f85f101fe263c03c831115e60c2c1758583094502860808b3080f301e405040618072018416b809981d2388203cc93b013204c409c83b50072334426f807916522c342508123080e04ea03cc079013232e203ccc8b027201e40008cd10072101c25e8113060217dc04c8493076a197406f905d0b2205da09dc4131e0504e609c80998342026209cc13b027201e209dc15d00f2197404c8131027630c4617890d184a104c0918baf01d20504712413b986601e404c80e902d2000401c813b0eca3344031816b0c4e1f7c146413b99a205ac09d816f21362c7a0b5c16b196505be01c87df19a21bb437385b31faa36245bc833b15e505ae5bb8937184632120b4c65d0512167c1b485e50772035c0b98c3e82831fec01c40a1976e028458f413d8c6a17dc0ac40db890e00e2050ccd1060e24ec156853b191501f6386803c80f301f409e8ccf176e00f403c80a101b6334203ccccf0132002c00e8b1f039a01e4514407d80fa333a09ecccf020232fc09e8aad199e2c7c01c803d03a615bc514413d82ba168404c8ccf001600740e68b1f19a2012c21a8b7b0c7a3fdc65c8ad50f2218cc6198039090a13ca05bc23905d502b61ae8038813324ec01c8099199e26fc4a78b1e813326fc0568099016e062a056c03d022e2c7c08280ad00c204f42408c66827b03a470a40ad815a018401e40ad82ba026409e848f022e2c7c05681410c42118c0a186ad0dd20afc15580e9058e02dc46a4141816e08640a08e0d1b5a06b20a0cb651a4104f66688099176e2c7c01e849d02f103fe0ae8bdc815b041408489a8813304f404c8ccf01fe32fa04cc13d0132333a051c0a30915026658f89bf00960ab4056809918cd04f60008463007204f424781411302236457e8b0d044e1fd4091873913ce191432a4141991624ec0a08001027a123c29b8cc08283000409e848f0072118c4d48919044e048c3e586ef02d2284209ec141027a33420b4c67b0ca9050601c8b0d190626d449487cb020a1bbc33d8b09143104f601c800108c605a409e898111b223f409187570cda050403089e6827b05a409e893b020a26fa09ec13d112a12fc31a87c722ce1b9c2c88fd51656046c474413d80720004231813d02461f1c377867b027e01844b04169807200042318b29137a24d408287cb02461bbc33d817b027d05760ae85fb0bf2120a0b2c3870071058e1c5803882c3020c0c8803c82bb17e416e415b860a1b0a0acc3070d85052e31e8f18828f0dec59440ad945202b465b41398926000208fc1cd023d03ce23f80f2825f00f442490f51ee9049e549812712e904ae31c8a62824f11fc044412584ea012c080861b0f0e1cec66a8949197e078464e411f8c26410c041411388da08da061c6b903b2030a086c5710c2210e2003c00719b9042e880804307f503ce2428c6e806b00d416940eb806a41e2072c36b1f8d038e141802881b30d7c0eb859901ca17342e785270e9604e2068c2890ae9030e2cd8540814f123c00040a18dd62eda04cc10b11b501f60ad8cbe80f704243af40418076010203bc00503de00f201ac03500ee0c640084077806a01dc01e86050c2e01e62b7803880ef210403b8035020221da03bc7890dd219a441480771026454401e4077806a01e403b909b0f8e073407e801d00162cd43f8879710ad00d604c884100f600d4409407b807a01ec0e9882880f70a4403b807b047e08f43878d44806b00d405087f310de01e403e807701b100d606888751102196c061807d00f600d43ba87730ca218c407580a701c612e46f140e3910217e404c807900fa01ec41f886505de376c41a84c517ba213a053c5a11102196c01a87750ca2029a01ac8810cb601e403e807b01c603ac2c7887b10f200d4435848f0ed6215a075c07900fa219c258886081c721ec3a786510b42220432d80a78bf2026443980a681a3030c03c807d00ee034443780d982d2108c43140d180f201f43bc86c1207612b443540c381421fc2053c07900f620ec17788408143220404c80a1014d02ee1568a4a814f01e403e88751082221443584ad0996451a050c07900fa01ec05d80a71e32030c12780a102de3c4a061c5f90cb6029c7ef80c3203231c2061c07700fa02840538f19049a3a341248e99007a01f403b81fd0412082c7498e010ab23a92050c0a70bf2196c7ef80e1021a2ecc05040a780fa01dc03d863d1b92030c69b80a71a79030e83d8dc8817701dc03d80bb1b92448c83d8d36817720a478c877d0176) (ReplayFast.packedGroup 6 0x88c2d1809701fe021c04883de8103020417c821504460844008803b0342017c03c81f103fa07140aa8145003e17cc55480bb096a038205dc5090be627541cd81d1010e195a040c07903fa0844041805f05ee0aac03c8145002202040e287490be6164c2848fdd03a2343c0e68639057a14f437384b50a72182c0d340818422020c02f82f7055601e40a280110be640bc0e28509057a2aa40e68d0f14f206ba02fc03b0c7a084400885f300f2017c17e82fb042a089415582b7038a142404080c10ede18e40048673015f108c0f540818b46025c057817507be1e9c881855480bf00ec0d0805f032e204202fc03b0342007c1088011010203f4234805f038a02ec10f81d0817700ec04080fd0342007c234821100be040c10d830100f200442c980c921c20b6c46480bb22960e7c09b8cb502e5032631e803b010203f40d0801f08d2017c041821b01920c0403c8175089e003427f810501be095418a82db050e02ec2c084b701d5040e088818880bf18f42d1809700be02bc0ba81bd02221e9a07ec079007618f410880110272168c04b80af02ea0f7c1ed80fd069e15541cd8157042a07143b8876f0e66040a09cc30100f218e401d81a1042200442f98213027204f40f286fb175504f601d8211042601e431c81a1002217cc1af84b50279040e08180e0827300ec0d080790422232416f914b02e6171c19f8378818303040e840c9833600ea040c03b033617b401d81a10a6900ee03c81c50102073c01d81b5037e07441cf8211002214242f980c90b9e0aac40d82fb0c620c043d78902810300ec09d866103da067201dc1bf036a084400885f30106071428482190276198410880110be606d404181c50a12086404b85a30c7a0204112916f027200ea040c211002217cc0da81450106071428482190102089c265863501c2182c1568421206e1a3210cc1c509660ab4064c1d1073e03240f5419d812e04ec2d18175033a0cc4195850b00760bec24882b701221552108c079010617dc0e286370016003c0e8839f096e155c31881b5201a07aa100c0b30079077611a8f9c83b7068c067817b83ce0c7404140938016004401e808301261c2c3748460812703fc330863d03ce025c00585a3033e02bc19080930cb102d605a85730abe076c0bd82011a3e37f20edc55f04320044101821103b502d60088213007a086410180b50105076e28380cd0452020a0b0c2dd02c102ee0ee81af0176076a096c2030b2204b40e381a3087e07aa101c1a1040625e211cc0b31c7505860b0857903c62b4c79e42038342080a11bce870faa38d2101c0a7040508d67d184a51e2d06e65b881b906ce18442ae837d202e352c05c896d000506e62248447037107d6119803c81db11c4268830701d906b601c803c80db125403683b2826f3e7c73181370e7d06ae0fa81ab099206b20e7c4b3096e073a01cc567007108ce2b6803884630e2401c422f872200e2116c39500710326304829a806b032401a4177868605da01ac3e70069021625d8084845712ac3a786310ca21ebc2e14227892e1072110c1c7097201e210fc3590071081e70382071d61075605b802e8387153c2c04157856e055a09ec6c303a903ae075813d03850876265885a80230044676421b80222552004c0110011033e00880ce811b00440464219802233ca10bc0111be5084e00888aa84230044452420580221eda101c011173108060088a4c83ff004434e41fd802210420fdc011191d07e60088fb883eb004488441f18022238a0f6c011110507ae0088cac83d300445aa41e780222f2a0f2c011184107860088a8683bb004457b41db802230aa0eac011174507460088c4e839f004461e41c7802227320e2c01119ed070e0088a3e8383004453341bf8022337a0dbc011179d06d60088cfc835f004462941ad802232c20d5c01119c5069e0088c80834b004453041a380222e320cac0111545064e0088a1c824b004452940eb802227ea070c01118f9001e00880dd000e238a06ec011127101d6008807522b633b2007c011001d03360088ac88137167c1b2809a8083003402c804080bf2eb42d181050c7a343c112841d012235f409280dd00bd02461b1809081270a3c01d406f919a0fb202bc7470b0e2e4200bc1930c8e005c130800d0326191c00b825b1b0209840498bad04620c5c03182cf00ae099c87e8319064a033401482932296038485e83f307c203aa00bc647032623ac31e806f1322005c81c406f801a01ba0c9d10100c60c94159418f8e32356a0c4c021154906162fb8798812b00ec13080951b721e9a048c36b012105ee2d1811282ef11241bb41739f323e4c2528f1482bb38c42528e6e80d30574034417182ba2fda0b7c15d135905ae0ae862e82d305742a4414182ba27da09dc15d186104e60ae8328825b05745da40fb82ba03ea095c15d1fbd049e0ae849a824b057427d411f82ba1462089c15d1fed04160ae8872820305740e2400382ba000a079c15d038d037e0ae8256816f05740df40af82ba1402052c15d0c9502260ae85ee80cb1acc01e404ba11a04b421583b8803b133435e4011802209d408f401385e20fc461b401180ca00740088013015e167446b81f08027019400e80110016012c01c81d10d7200cc07987e70c261e0c00980828023019400e80111816073c2ce401180ca)) (q (ReplayFast.packedGroup 6 0xfe01f80470092014411780af1c6501467d584a51e350126055823102b9011e02380ab046239d2023ce7f045e3ec2022c007014e01e426f8033065a03a40138003202e2bbc1c081150f7605b401f81ad169e019201fc2371a16058c0604033800e00fc00180270cba0ecc2ef83b9014e438403c84df006500fe003802710022bba013c0070002029c32e8627004e01fc01f80d1082500fe003800101d2189c01380030e0e0e0403c87bb0067405c0b680b701c9000e003800316a6046c80b8b650b0e00a2001c0070002112c22380a70cba191c01f80450c42419c00185a10a260a246a5809d0066022408080fb0571000e0038001088e191c022862103aa011c074803f16ca02e40018182808f0cb4022c007007e2004833403f800e009c5f1403b807600fc35c8047008a02cc06d81ad18ea042403d81c8808f001c2ae845b007e124a022cb1515ae03b45a0403f800e00ec2ae81ad007e18441d98649046601141368bbf166205e46774045800e06e433a403f99ea2f0c0768ca280772ca45dd8ce1192e0ab41838123031e082c34f402fa0ce2bbc7c581631f1d002600485b9128900262698008805b153c4254025800e212c00886d51b7609ec0128611085a000a008ce5f1e6a08247b74009899624aa003c007010600fc00480110016026a008c0830bee004403c4007808a01e40fc8006802307ac0da81d108460042003c0070126020c00381eb005a134c0da402d8c72061481d81c50f6a0742008c4d31fd60712003c011005e00b4003800906d2167c60580810d9e011c1ee83ef200100b600d8008802306d400881a303d602446894011807e00240038221096e00440ca81e1034a0234092860909a6280c82382af039a35e2008c1a3096e08840048007010601240e68a0303a1002601f802d036a068c00481d10012084c00885f3008a00ec25b807880130024041816100a2015c17681b480af021c01f81db010e00fc0f482af036e2ec400881c103b2086c15e86e70de609ca028c0870345012626c86e71faa0abc182870d032618240509046801305840048049036a071c03c894703d50126004803f019d002601f8009034501160f3803f80f20114041804903d600fc0da84d3025901261108639007e080c8b34045834200fe0f581b5007e01e40df84b300ba087201fc1a3009200fc041805100f207ec0e280070bee017c1108045181600440f885090a7a06d40f5842314f101160d581fb038a017c11081cd0176015c00881f1016211e402281bf04621ad202bc00703be125c226405181ba07ec0e280830bee017c1108799207606d40f5807911f6074201fc05f044206d401e8083019a18d40fc803e8097137c7d140498092012c2d085770a51012e02485770096175c8338404809741941c04049809208842af8083002200f428f81c4809302d42af80830022017c01e81a318ae0712007c46b09c20b12003c00f01c2001c0da8635009206840df808503d5012604180070191003e041800f0442001c10b81c50c6e459a016c009005900ee31a815a805f01d401d400f800e020c2fb800f007601d40e2863701c2079c0da81d109820562007c0e103fe020c156800f03ce01f4066400f83ce07fc0d18083000e17dc0bd81d1098218ec3614007800e07ac00780e1037e020c1028df8800f07142cb81eb019a003c00381c70012068c03c81e701c2107c3218149036a134c1154027814e00bc013800108261d9432e86270826151c0c6805720b900be2b8802701d2000431380a70cba00bc2a7806702be037c80b804920ba066402580e506962e2c071812f04aa0924129805081cb05b40ee807881bf03a4000802f0c4e057c80b80a701be01e4024816d016d037e05380670ae2009c0748001005e189c0af854f202e152c32e83b9085644dc07281e301be4174693824d04a600f40d88c4880cf00043138027005e405c053865d0eca0f5c1ec8067077203c480a80578276015a017c0a7005e012680a818a805f0004223844b0ae2009c0748627014e197482e8199009205d43a887050a9e05a400280f920be0ad409d82f3005e039477b82cb1f1d039642481471aba09b40a68e3b1dc604cc75a40e383c62e2c0e58f3680930f54024833f06e902de0b981630cdd009e0138001014b189c03f4027804e01fe0748062804f18f42f286270776405c0718b6480430d8c1b587650b461844052807f0c4603942278021004e03bc0b44021804203cc05b811f1a1e26aa072c5a3014a188c3b28f1901ca067c0d440e58b4601fc072857102ee1be40dd85710bda226457381a88027004c20940c9844208148b340098106002404d40b1838a07ec05840c19e3e3efc2528fba8177008415a81bd03764132057ce79094a39fa04dc1e7036a071c88a821a807718f401d811300bd00ee0f38083007606d418382ad00f9024e25b81d0812317dc041408780be00240d0802c80eb192400480748103419404d405f801200ca01dc0cd0013071410880110b2600241808079007606842f981eb036a024c1e781d0801301e4057803b0342020402f8079028a007c1088011010e0be48b785ed0556002404881c50c7217cc28486730e9202ea048c09701fe024440f40878076068402f807902aa051400f8211002208540e28509010e03043b9863101773f740e84087844a) (ReplayFast.packedGroup 6 0x134034809303ee2032006c91b0029001e003801715dd001e0098007009600e401d800c800f004c021803b000d010e383807e8027005c0098043000e015c03380390aea17742d0810a8087010c02c87430072017c2ee8b4d0ae9004e0098017809600e402b809b002d010e05280aa802f012c01c800d80ae001e0038043000e005c0278413001a405c6938c2900ba30ea027c007001a010c80b81b2800f001c009caef015a0022003c04b0072192401e801300ca0274031808503860ce40278375000e078a00bc077017a005a009c0130011001e00386dc802f012c01c864900ca027401e80170a9e1d7200bcf77001a005c79c8261093202a205ec077009600e404dc0a50136002405e80ab81aa016400680aa817b2d94042407780ee137c7d340778866045403b40ada0ce02160428165045a3982042cf9702c6399a037c03100dd01fe02b8502804301fc05680848003000405f40078042001a037c00100dd018600080608177052c00340b7800e000408640b580021c4a058c001018d02be00080d28157000436f40a98002150a053c0010b81029600085d28143000430a409f8002231a04ec153000d026e000871e81271434003409180022322046c0010605022e00089ec8113000444540879936001a042c00111e9020e000843a810300040a7407f800212a203ec0011489007e000801e80f70004054407580023282033c4a7000d019622d800680bf400c00340578cb6001a028c61d000d012e3088006809300045d5404780020c3a020c00111dd00fe2b880068077000415040398756001a01bc623000d00a62478006804f00045d840178082078a004c017001216fc7324009802e00247d0803720ce3e5200bc00700123e846e9802908b6054c01e802701d2399401b8f95067e153c00281810dba013c0108374801300e40048029002d00e62498009800e123c03c80290012012a019ccb5123e001c30e852b024d00a607482011cc9009e00080d31705005e00380010cb6374c0138f7505421c840958016804f00f40748e6521ea009c107820901723e941328f36804f399487a820f052a3e9200bc0070cb60cd42d68371002d007600080b3007639aa007c00105ad000e0d480018052001c00e8001007e189c013865d0b5a001c001800f0002118c01982ad017a04740568c428067001c01f801d0002189c01387648007001c0018033007e25e400e803d0002189c013800f0072271406c8765134900e6003803d007e00cc44d80b3000625e400e81170002189c2d08d3f1c2e00e409089c8803b001c019803d001e0004231800312f20074014804712ea074c065841f1371011e003800f0002118c2574029800e000c0198979007a00040078463135e248c3e580b30dde19ec023401d800e00cc0018979007a0004007846300520b0c377867b003a248c0598047827e048c62d401d800e0d3c0018033007e00744bc8117007a0004313811d008e02cc0b1822f12263b542cf8675013d011e003801d005203a402390650e7a0e02014c007069e007401e8001007e189c0078003039a074c57f8a93023a2a1200ec03d001e064400e81e3000600cc08b802912f208c41178e0705023ae2014c007007e078c0018033022e0004313800f1b2a3af410186b10186221a00ec007007e078c0018033022e0004313800f003a01240218b7d00523af43588135110d00a602380030066045c01e89790052083c36a8eb28093000c019811712f23ada023c0030066045c07b401d800e00cc007800108c600742578958803b003c001801c807f00cc00189790066000c08b803f008b16fc706906715de3b2c0b18ecc807f001c01e85af0066000c08b8979007e011c4a4403f800e00fc001803312f2045c01e85af001e075c0568eb50dba3b2a01fc003006625e408b803d008e248a00dc0ad02a1005e4b98f94801f001c00b80030002236424982030066045c0078043203a44dc01e80b308be3812007c00700060004249820311b2006c4f289e313de003c03c401b800e00040018033022e124c10188d90166006c0748e108037001c46c80b3000200fc31380270c42000c01981170926080c0748e170462384c577816f01ea039c00d403f800e000c01981170002124c10188d9007e3b2c0228047816603a47064045802e000c3f5403f800e000c00b83710b5e419a019c007000600040d084928037005c001823301662bc45888b01023a05f200bc007000200cc00388d90036005c32e8289166200fc5284017800e197400b812a8037011400d8b31008e001c2cf81f301020312023c121000d006e0018b07007a2c5446c80b3000e000c000849311b2011402387f500362612023c0070406000423187390c8a050a022c1f5000e000c000849304062c542908b07083e02b43508b38807f00f40038001016608cc48d81e301d239043138e3a8067029401340298116081a013c0e9004e000c08b8979058d009e00385e30c8e176c3fc802908a2035c00b80e903c6009c1d183f107361dec857879e8053010c1d1839b064a00a2001c0030316001c0539015000706640014027851a0c6c11883348007001c02280a700f2137c0198325000203a431080270006197480b8029008e00fc7f78415027605c2023c007000200cc3108027000605b41dc87bb0bd217b4451812922c9))) (q (q (ReplayFast.packedGroup 4 0x75c02090871295006688083390d9238347658fef02c6002200ac0070052004c08b8001002e3ab402b806d0aba024c00a8123004e0c1c01e8c9f1632317c0c3801a802b005c00380290026045c764801500f601ca00bc0070052004c4bc4001800216fc1c18091005e397a00ac0070052004c08b86d300f602d2000c0070052004c08b8045113e0c1c0448001020e0122009c0e900c600f400a80190026005c05d80070052015c23186c90a5a0dc407f814100fa02a404380710395006600a801f017600f4003802900ae0084004901709ea01e40118301004a0df41c18019016e01b42a783390a96160403e82a91a4e028404f802d0166058c3298914805b001c0148e611cd2134c0514025a02e002427480b907fe01d40128e611c42394c7318e6d00aa05fc1db8034804b001c27a800909d2014c0b18ef31ee205cc7cd817f0162349c01a40238046024472f81631f15008e00380630052015c1be8383004602dc03683390a9e009413e8580804313f40034015808e00f40038029002a005c3649067005a022c040812300c1005e003802900ae01b48334015800e00a402b801500da0e0c08a80b900ea0f0a00ac007008e018c014805102e205ac1c080b9016e153c03a8005011e008404080b31cc1004e0038029021e015c08c891f0066) (ReplayFast.packedGroup 3 0x104c0098009016600c461481230131001e00180070002001401e8493002a00342d1809705e1003601d81e3002e003405980e91c750046000802a8017001c01b80e90039001607480010016104c0048019000a30e46dd8db700d600f4008806f0119002e01e80e900060004003800b027601ac01b820d0786059c05283848017000c074811500c6001c00d812b012e002c2d18037041a0ce45a1401b800a011c01d808f03de020a00cc019007a07bc62340198062016c01e401783c6072c0578f2e802b144c01f8d468027104c42480088007000c000c00700ae00a400981170002024c0368017002a236401e80191d6a)) (q (ReplayFast.packedGroup 1 0xc049800b1285000e00080a70022002400080070006004c0068849016638840918c968027078c00b89e9047100362d180970129001e01e8001000e) (ReplayFast.packedGroup 0 0x78131007a0004003800501d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27649 : (runProg 6 (evenMask 217) (s27649,get4 s27649 0) p27649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h99 h100 h107 h109 h110 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s27649 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R (R (R Z5130 u84 84) u100 100) u109 109),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z5691 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6725,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4723 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),Z5262,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2257,(R Z5788 u127 127),Z2257,Z2257⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨Z446,(R (R Z4843 u76 76) u100 100),Z446,Z446⟩,⟨Z1553,(R Z5376 u90 90),Z1553,Z1553⟩,⟨(R u80 Z2500 80),Z5902,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3594,Z7268,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4944 u90 90) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z5571 u127 127),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨Z2731,Z6288,Z2731,Z2731⟩,⟨Z3837,Z7709,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4279 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,(R (R Z5166 u84 84) u109 109),Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R Z6754 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z298,(R (R Z4751 u76 76) u84 84),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5282 u56 56) u107 107) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2304,(R (R Z5807 u107 107) u117 117),Z2304,Z2304⟩,⟨Z3390,(R Z6996 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z500,(R (R Z4864 u76 76) u117 117),Z500,Z500⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5395 u90 90) u109 109),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6008,Z2581,Z2581⟩,⟨Z3675,Z7396,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z800 80),Z5002,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1885,(R (R Z5605 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6416,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,(R Z7759 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4459 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R Z5194 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2160,(R Z5739 u117 117),Z2160,Z2160⟩,⟨(R u62 Z3182 62),Z6804,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2365 62),(R (R Z5827 u109 109) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R Z7097 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4885 u76 76) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,Z6092,Z2626,Z2626⟩,⟨Z3722,Z7558,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5039 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z5642 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2940 57),(R Z6496 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z4607 u107 107) u117 117),Z161,Z161⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2213 u35 35),(R Z5761 u109 109),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6840 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4815 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5851 u56 56) u120 120) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3530,Z7186,Z3530,Z3530⟩⟩,⟨⟨Z652,(R (R Z4913 u84 84) u109 109),Z652,Z652⟩,⟨Z1734,(R Z5541 u127 127),Z1734,Z1734⟩,⟨Z2670,(R Z6196 u28 28),Z2670,Z2670⟩,⟨Z3778,Z7608,Z3778,Z3778⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5077 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6588,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4223 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z982,(R Z5141 u84 84),Z982,Z982⟩,⟨Z2052,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z6735,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z267,(R (R Z4735 u76 76) u90 90),Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5268 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2261,Z2261⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩,⟨⟨Z456,(R Z4849 u76 76),Z456,Z456⟩,⟨(R u27 Z1564 27),(R Z5380 u90 90),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2512 57),Z5942,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7310 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1830,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨Z2740,Z6360,Z2740,Z2740⟩,⟨Z3859,Z7729,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4303 u56 56) u90 90) u120 120),Z35,Z35⟩,⟨(R Z1072 u117 117),(R Z5172 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3118,Z6761,Z3118,Z3118⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4758 u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5286 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2316,(R (R Z5812 u107 107) u117 117),Z2316,Z2316⟩,⟨Z3427,Z7040,Z3427,Z3427⟩⟩,⟨⟨Z515,(R (R (R Z4868 u76 76) u107 107) u109 109),Z515,Z515⟩,⟨Z1641,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1641,Z1641⟩,⟨Z2586,Z6024,Z2586,Z2586⟩,⟨Z3691,Z7499,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5013 u109 109),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1895,Z5612,Z1895,Z1895⟩,⟨Z2836,Z6444,Z2836,Z2836⟩,⟨Z3881,(R Z7764 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4505 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R (R Z5199 u90 90) u107 107),Z1106,Z1106⟩,⟨Z2171,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2171,Z2171⟩,⟨(R u126 Z3201 126),Z6813,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4788 u76 76) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1355 27),(R (R Z5310 u56 56) u120 120),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2402,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2402,Z2402⟩,⟨Z3458,(R Z7128 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z609,(R (R (R Z4891 u56 56) u76 76) u120 120),Z609,Z609⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5511,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2642 99),Z6120,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3737,Z7584,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5048 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R (R Z5649 u117 117) u127 127),Z1951,Z1951⟩,⟨(R u57 Z2944 57),Z6524,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨⟨Z165,(R (R Z4636 u109 109) u117 117),Z165,Z165⟩,⟨(R u7 Z1137 7),(R Z5247 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,(R Z5766 u109 109),Z2245,Z2245⟩,⟨Z3321,(R Z6845 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1464,Z1464⟩,⟨Z2454,(R Z5858 u117 117),Z2454,Z2454⟩,⟨Z3564,(R Z7217 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4921 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1755,(R Z5550 u127 127),Z1755,Z1755⟩,⟨Z2680,Z6224,Z2680,Z2680⟩,⟨Z3789,Z7624,Z3789,Z3789⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4241 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z994 u28 28),(R (R Z5149 u84 84) u109 109),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2071,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2071,Z2071⟩,⟨(R u121 Z3046 121),Z6740,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,(R Z4741 u76 76),Z287,Z287⟩,⟨Z1193,(R Z5273 u117 117),Z1193,Z1193⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5796 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R Z4855 u76 76) u117 117),Z473,Z473⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5384 u90 90) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u57 Z2525 57),Z5968,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,Z7329,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z4981,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1834,(R Z5586 u127 127),Z1834,Z1834⟩,⟨Z2772,Z6384,Z2772,Z2772⟩,⟨Z3863,(R Z7737 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨Z2141,(R (R Z5728 u109 109) u117 117),Z2141,Z2141⟩,⟨Z3123,Z6771,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4768 u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R (R Z5291 u109 109) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,(R (R Z5816 u107 107) u127 127),Z2321,Z2321⟩,⟨Z3437,Z7082,Z3437,Z3437⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1652 80),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2602,Z6040,Z2602,Z2602⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2850 u56 56),Z6460,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3886,Z7809,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4543 u56 56) u120 120),Z87,Z87⟩,⟨Z1114,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨Z2186,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2186,Z2186⟩,⟨Z3230,(R Z6819 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4792 u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 Z1363 27) u28 28),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2407,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2407,Z2407⟩,⟨Z3501,(R Z7134 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z623,(R (R Z4899 u76 76) u117 117),Z623,Z623⟩,⟨Z1713,Z5516,Z1713,Z1713⟩,⟨(R u99 Z2651 99),(R Z6132 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3754,(R Z7589 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z873,(R Z5060 u84 84),Z873,Z873⟩,⟨Z1963,(R (R Z5654 u100 100) u107 107),Z1963,Z1963⟩,⟨(R u57 Z2948 57),(R Z6551 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z4648 u109 109) u127 127),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u7 Z1145 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z5772,Z2249,Z2249⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4834 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R Z5367 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3570,(R Z7248 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z683,Z4930,Z683,Z683⟩,⟨(R Z1759 u100 100),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2694,Z6248,Z2694,Z2694⟩,⟨Z3806,(R Z7689 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z940,(R (R Z5107 u84 84) u109 109),Z940,Z940⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5678 u100 100) u107 107),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6675,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1044,Z1044⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5709 u109 109),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6748,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z294,(R Z4746 u76 76),Z294,Z294⟩,⟨(R Z1207 u56 56),(R (R Z5277 u107 107) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5800 u107 107),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4860 u76 76) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z5988,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,Z7367,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4993 u100 100) u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1838,Z5598,Z1838,Z1838⟩,⟨(R u62 Z2789 62),Z6404,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7745 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4396,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1083,Z1083⟩,⟨Z2151,(R Z5734 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6795,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4775 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5299 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2358 62),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z7090,Z3445,Z3445⟩⟩,⟨⟨Z561,(R (R (R Z4879 u76 76) u109 109) u117 117),Z561,Z561⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6060,Z2610,Z2610⟩,⟨Z3715,(R Z7527 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,(R (R Z5631 u109 109) u127 127),Z1926,Z1926⟩,⟨(R u57 Z2935 57),Z6480,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3983 u76 76),Z7834,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4581,Z141,Z141⟩,⟨(R Z1123 u94 94),(R Z5227 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2202,(R (R Z5757 u107 107) u117 117),Z2202,Z2202⟩,⟨(R Z3234 u64 64),Z6835,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5352 u90 90) u100 100),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2423,(R Z5846 u127 127),Z2423,Z2423⟩,⟨Z3519,Z7174,Z3519,Z3519⟩⟩,⟨⟨(R Z647 u109 109),(R Z4904 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1724,(R (R (R Z5529 u56 56) u100 100) u120 120),Z1724,Z1724⟩,⟨(R u99 Z2659 99),Z6180,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3762,(R Z7594 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z882,(R (R (R Z5070 u56 56) u84 84) u120 120),Z882,Z882⟩,⟨(R Z1972 u110 110),(R (R Z5662 u100 100) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),Z5258,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,(R Z5784 u117 117),Z2253,Z2253⟩,⟨Z3333,Z6869,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4839 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u94 94),(R (R Z5372 u90 90) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u80 Z2490 80),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4940 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R (R Z5562 u109 109) u117 117),Z1763,Z1763⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6272,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3824,(R Z7695 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6700,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4211,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,(R (R (R Z5134 u84 84) u100 100) u117 117),Z976,Z976⟩,⟨Z2030,(R (R Z5692 u100 100) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z6728,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4724 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5264 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,(R (R Z5789 u107 107) u109 109),Z2258,Z2258⟩,⟨Z3352,Z6878,Z3352,Z3352⟩⟩,⟨⟨Z450,(R (R (R Z4845 u76 76) u100 100) u117 117),Z450,Z450⟩,⟨(R u27 Z1554 27),(R Z5377 u90 90),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2501 u110 110),Z5906,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3595,Z7284,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R Z4945 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R Z5574 u56 56) u120 120),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨Z2732,Z6292,Z2732,Z2732⟩,⟨Z3841,Z7720,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4280 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1051,Z1051⟩,⟨(R u57 Z2095 57),(R Z5716 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3114,Z6756,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5283 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2308,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2308,Z2308⟩,⟨Z3417,(R Z6997 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z503 27),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1637,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1637,Z1637⟩,⟨Z2582,Z6012,Z2582,Z2582⟩,⟨Z3677,Z7490,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z804 80),(R Z5004 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6428,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3878,(R Z7760 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4483 u100 100) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),(R (R Z5196 u90 90) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2161,(R (R Z5740 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z6807,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4782 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3452,Z7103,Z3452,Z3452⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u65 Z1694 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z6100,Z2631,Z2631⟩,⟨Z3732,Z7561,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z851 65),(R Z5043 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1945,(R (R Z5644 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u57 Z2941 57),Z6500,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4009 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4619 u107 107) u127 127),Z162,Z162⟩,⟨Z1129,(R Z5234 u127 127),Z1129,Z1129⟩,⟨Z2242,(R Z5763 u109 109),Z2242,Z2242⟩,⟨Z3318,(R Z6842 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4818 u76 76) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5852 u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3531,(R Z7205 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨Z1743,(R Z5542 u107 107),Z1743,Z1743⟩,⟨Z2674,Z6200,Z2674,Z2674⟩,⟨Z3780,Z7609,Z3780,Z3780⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5670 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4224 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,(R (R Z5144 u84 84) u117 117),Z983,Z983⟩,⟨(R Z2053 u56 56),(R (R Z5701 u100 100) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6737,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z268,(R Z4738 u76 76),Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5269 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2262,Z2262⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R Z4850 u76 76) u107 107),Z459,Z459⟩,⟨(R u27 Z1566 27),(R (R Z5381 u90 90) u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2515 57),Z5956,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7316,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4950 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1831,(R (R Z5583 u117 117) u127 127),Z1831,Z1831⟩,⟨Z2741,(R Z6364 u28 28),Z2741,Z2741⟩,⟨Z3860,(R Z7733 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1073 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2119 121),(R Z5723 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3119,Z6766,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5288 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2318,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2318,Z2318⟩,⟨Z3430,Z7041,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z4869 u76 76) u107 107),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u80 Z1642 80),(R Z5401 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2589,Z6028,Z2589,Z2589⟩,⟨Z3696,Z7506,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5015,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1897,(R (R Z5614 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2839,Z6448,Z2839,Z2839⟩,⟨Z3882,Z7803,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4507 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5200 u90 90) u109 109),Z1108,Z1108⟩,⟨Z2177,(R Z5748 u117 117),Z2177,Z2177⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6814,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4789 u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u27 Z1358 27),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2404,(R (R Z5833 u109 109) u117 117),Z2404,Z2404⟩,⟨Z3488,(R Z7129 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z615,(R (R Z4893 u76 76) u127 127),Z615,Z615⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5513 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2645 99),Z6124,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3738,Z7585,Z3738,Z3738⟩⟩,⟨⟨Z859,(R (R (R Z5051 u56 56) u117 117) u120 120),Z859,Z859⟩,⟨Z1954,(R (R Z5650 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6528,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4639 u56 56) u109 109) u120 120),Z166,Z166⟩,⟨(R u7 Z1139 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,(R (R Z5767 u109 109) u127 127),Z2246,Z2246⟩,⟨Z3322,(R Z6846 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4825 u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5363 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,(R (R Z5859 u117 117) u127 127),Z2459,Z2459⟩,⟨Z3566,Z7223,Z3566,Z3566⟩⟩,⟨⟨(R Z677 u30 30),Z4926,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1756,(R (R Z5551 u107 107) u109 109),Z1756,Z1756⟩,⟨Z2681,Z6232,Z2681,Z2681⟩,⟨Z3801,Z7627,Z3801,Z3801⟩⟩,⟨⟨Z917,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6660,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4243 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z995 u28 28),(R Z5151 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5705 u56 56) u100 100) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3071,Z6743,Z3071,Z3071⟩⟩,⟨⟨Z290,(R (R Z4742 u76 76) u107 107),Z290,Z290⟩,⟨Z1194,(R (R Z5274 u56 56) u120 120),Z1194,Z1194⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5797 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩,⟨⟨Z484,(R (R (R Z4856 u56 56) u76 76) u120 120),Z484,Z484⟩,⟨(R Z1603 u127 127),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),Z5976,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7337,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4988 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1835,(R (R Z5589 u100 100) u107 107),Z1835,Z1835⟩,⟨(R u62 Z2777 62),Z6392,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R Z7742 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4387 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5181 u84 84),Z1077,Z1077⟩,⟨Z2143,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2143,Z2143⟩,⟨Z3124,Z6774,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z326 71),(R Z4771 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5292,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 Z2351 62),(R Z5817 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3439,Z7084,Z3439,Z3439⟩⟩,⟨⟨Z548,(R (R (R Z4875 u76 76) u107 107) u127 127),Z548,Z548⟩,⟨(R Z1654 u94 94),(R Z5406 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2605,Z6048,Z2605,Z2605⟩,⟨Z3710,Z7520,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R Z5020 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5626 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6464,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3975 u76 76),Z7810,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5206 u90 90),Z1115,Z1115⟩,⟨(R Z2187 u110 110),(R Z5752 u127 127),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3231,(R Z6829 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4793 u76 76) u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5341 u90 90),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2413,(R (R Z5837 u109 109) u127 127),Z2413,Z2413⟩,⟨Z3505,Z7148,Z3505,Z3505⟩⟩,⟨⟨Z625,(R (R (R Z4900 u76 76) u117 117) u127 127),Z625,Z625⟩,⟨Z1715,(R Z5517 u117 117),Z1715,Z1715⟩,⟨(R u99 Z2655 99),Z6136,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3756,(R Z7591 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z875,(R Z5063 u84 84),Z875,Z875⟩,⟨Z1966,(R (R Z5655 u100 100) u109 109),Z1966,Z1966⟩,⟨(R u121 Z2949 121),(R Z6552 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z4660 u117 117),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1146 7),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R (R Z5776 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3327,Z6859,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z5369 u90 90) u117 117),Z1485,Z1485⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5866 u56 56) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3572,(R Z7249 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 Z689 80),Z4931,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1760 u100 100),(R (R Z5558 u107 107) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6252,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3808,(R Z7691 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5111 u84 84) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2012 71),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6680,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4268 u90 90) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1046,Z1046⟩,⟨(R (R Z2082 u100 100) u120 120),Z5710,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6750,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z295,(R (R (R Z4748 u56 56) u76 76) u120 120),Z295,Z295⟩,⟨Z1210,(R Z5278 u107 107),Z1210,Z1210⟩,⟨Z2296,(R (R Z5803 u107 107) u117 117),Z2296,Z2296⟩,⟨Z3385,Z6989,Z3385,Z3385⟩⟩,⟨⟨(R Z491 u90 90),(R Z4861 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5390 u90 90) u109 109),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2560,(R Z5992 u28 28),Z2560,Z2560⟩,⟨Z3663,Z7372,Z3663,Z3663⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4994 u100 100) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1871,(R Z5599 u107 107),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z6408,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R Z7747 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4411 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨Z2154,(R (R Z5735 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4777 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1296,(R (R Z5300 u56 56) u120 120),Z1296,Z1296⟩,⟨(R u62 Z2360 62),(R (R Z5822 u109 109) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,Z7091,Z3446,Z3446⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u1 Z1677 1),(R (R Z5413 u90 90) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2611,Z6068,Z2611,Z2611⟩,⟨Z3716,(R Z7528 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5028 u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1927,(R (R Z5635 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u57 Z2936 57),Z6484,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7835,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨Z157,Z4583,Z157,Z157⟩,⟨(R Z1124 u94 94),Z5229,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2208,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2208,Z2208⟩,⟨(R u126 Z3302 126),Z6836,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4797 u76 76) u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5353 u90 90) u100 100),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2425,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2425,Z2425⟩,⟨Z3521,Z7175,Z3521,Z3521⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4905 u84 84) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1725,(R (R Z5531 u100 100) u127 127),Z1725,Z1725⟩,⟨Z2661,Z6184,Z2661,Z2661⟩,⟨Z3763,(R Z7595 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z885,(R Z5071 u84 84),Z885,Z885⟩,⟨(R Z1974 u110 110),(R (R Z5663 u100 100) u107 107),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5259 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R (R Z5785 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3337,Z6872,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u94 94),(R (R Z5373 u90 90) u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2497,(R (R Z5871 u117 117) u127 127),Z2497,Z2497⟩,⟨Z3589,(R Z7254 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z4941 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u100 100),(R (R (R Z5563 u56 56) u109 109) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2722,Z6276,Z2722,Z2722⟩,⟨Z3830,(R Z7696 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5125 u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2019 71),(R (R Z5685 u100 100) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6708,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4215,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z977,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z977,Z977⟩,⟨Z2031,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2031,Z2031⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6731,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R (R Z5790 u107 107) u109 109),Z2259,Z2259⟩,⟨Z3353,Z6879,Z3353,Z3353⟩⟩,⟨⟨Z452,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z452,Z452⟩,⟨Z1557,(R (R Z5378 u90 90) u117 117),Z1557,Z1557⟩,⟨Z2507,Z5918,Z2507,Z2507⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4946 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z5576 u127 127),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2735,Z6352,Z2735,Z2735⟩,⟨Z3854,Z7723,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4283 u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1054,Z1054⟩,⟨(R u57 Z2097 57),(R (R Z5717 u107 107) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3115,Z6759,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4755 u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),(R (R Z5284 u107 107) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2310,(R (R Z5810 u107 107) u127 127),Z2310,Z2310⟩,⟨Z3422,Z7025,Z3422,Z3422⟩⟩,⟨⟨(R u27 Z509 27),(R Z4866 u76 76),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u80 Z1638 80),(R Z5397 u90 90),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2584,Z6016,Z2584,Z2584⟩,⟨Z3689,(R Z7491 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1893,(R Z5607 u127 127),Z1893,Z1893⟩,⟨(R (R Z2821 u117 117) u120 120),Z6432,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3879,(R Z7761 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4485 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5197 u90 90),Z1103,Z1103⟩,⟨Z2162,(R Z5742 u127 127),Z2162,Z2162⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6808 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4785 u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u27 Z1352 27),(R Z5308 u117 117),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u62 Z2368 62),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3454,(R Z7118 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z599,(R (R Z4888 u76 76) u127 127),Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z5509 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u35 35),Z6104,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3733,(R Z7568 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5044 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1946,(R Z5646 u127 127),Z1946,Z1946⟩,⟨(R u57 Z2942 57),Z6512,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4627 u109 109),Z163,Z163⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R (R Z5764 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3319,(R Z6843 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4820 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1459,Z1459⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5854 u56 56) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3545,Z7211,Z3545,Z3545⟩⟩,⟨⟨Z659,(R Z4915 u84 84),Z659,Z659⟩,⟨Z1744,(R Z5547 u117 117),Z1744,Z1744⟩,⟨Z2675,Z6212,Z2675,Z2675⟩,⟨Z3782,Z7620,Z3782,Z3782⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5671 u100 100) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4228,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R (R (R Z5145 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨(R Z2054 u56 56),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6738 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z269,(R (R Z4739 u76 76) u100 100),Z269,Z269⟩,⟨Z1177,Z5271,Z1177,Z1177⟩,⟨Z2264,(R (R Z5794 u107 107) u109 109),Z2264,Z2264⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩,⟨⟨Z460,(R (R Z4851 u76 76) u109 109),Z460,Z460⟩,⟨(R Z1600 u91 91),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),Z5960,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7322 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4951 u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,(R (R Z5584 u56 56) u120 120),Z1832,Z1832⟩,⟨Z2744,Z6368,Z2744,Z2744⟩,⟨Z3861,(R Z7735 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4376 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5724 u107 107) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3120,(R Z6769 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2319,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2319,Z2319⟩,⟨Z3433,(R Z7043 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4870 u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u80 Z1649 80),(R (R Z5402 u90 90) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2598,Z6032,Z2598,Z2598⟩,⟨Z3703,Z7508,Z3703,Z3703⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5016,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1919 u109 109),(R Z5616 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2848 u56 56),Z6452,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3883,Z7806,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4519 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,(R Z5201 u90 90),Z1109,Z1109⟩,⟨(R Z2183 u110 110),(R (R Z5749 u117 117) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3228,Z6815,Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u27 Z1360 27),(R Z5312 u127 127),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2405,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2405,Z2405⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z620,(R (R (R Z4895 u56 56) u76 76) u120 120),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2647 99),Z6128,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3739,Z7586,Z3739,Z3739⟩⟩,⟨⟨Z864,(R (R Z5054 u56 56) u120 120),Z864,Z864⟩,⟨Z1957,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6532,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5250 u100 100) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,(R Z5770 u117 117),Z2247,Z2247⟩,⟨Z3323,(R Z6847 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4828 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5365 u90 90) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u64 64),(R (R Z5860 u56 56) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,(R Z7238 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z679 80),Z4927,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,(R Z5553 u107 107),Z1757,Z1757⟩,⟨Z2682,Z6240,Z2682,Z2682⟩,⟨Z3803,(R Z7633 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z5086 u84 84) u90 90),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u7 Z1997 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6664,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4244 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5153 u84 84) u117 117),Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3092 u64 64),Z6744,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4743 u76 76) u109 109),Z291,Z291⟩,⟨Z1203,Z5275,Z1203,Z1203⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z5798 u107 107) u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4858 u76 76) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),Z5980,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z7354 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),(R Z4991 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1836,Z1836⟩,⟨(R u62 Z2780 62),Z6395,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R Z7743 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4391 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨Z2147,(R Z5730 u109 109),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6777,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4772 u76 76) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5294 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),(R Z5818 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,(R Z7085 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z550,(R (R Z4876 u76 76) u109 109),Z550,Z550⟩,⟨Z1659,(R (R Z5407 u90 90) u127 127),Z1659,Z1659⟩,⟨Z2607,Z6052,Z2607,Z2607⟩,⟨Z3712,(R Z7522 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5021 u107 107) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,(R Z5627 u109 109),Z1924,Z1924⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6472,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3976 u76 76),Z7813,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4559 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R Z5223 u100 100),Z1118,Z1118⟩,⟨(R Z2188 u110 110),(R (R Z5753 u107 107) u109 109),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3232 u64 64),Z6831,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4794 u76 76) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5348 u90 90) u117 117),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2415,(R (R Z5840 u56 56) u120 120),Z2415,Z2415⟩,⟨Z3512,Z7165,Z3512,Z3512⟩⟩,⟨⟨Z628,(R (R (R Z4901 u56 56) u76 76) u120 120),Z628,Z628⟩,⟨Z1717,Z5519,Z1717,Z1717⟩,⟨(R u99 Z2656 99),Z6152,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3759,(R Z7592 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z877,(R (R Z5065 u84 84) u109 109),Z877,Z877⟩,⟨Z1969,(R Z5656 u100 100),Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R Z6560 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4663 u56 56) u120 120),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2251,(R (R Z5780 u56 56) u120 120),Z2251,Z2251⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4837 u76 76) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1487,Z1487⟩,⟨(R u80 Z2487 80),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3574,(R Z7251 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4934 u56 56) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1761 u100 100),(R Z5559 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6256 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3809,(R Z7692 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2013 71),(R (R Z5680 u100 100) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6688,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4275 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5163 u84 84) u107 107),Z1047,Z1047⟩,⟨Z2083,(R Z5713 u117 117),Z2083,Z2083⟩,⟨Z3105,Z6751,Z3105,Z3105⟩⟩,⟨⟨Z296,(R Z4749 u76 76),Z296,Z296⟩,⟨Z1222,(R Z5279 u107 107),Z1222,Z1222⟩,⟨Z2297,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2297,Z2297⟩,⟨Z3386,(R Z6993 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4862 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2563,Z5996,Z2563,Z2563⟩,⟨Z3668,Z7375,Z3668,Z3668⟩⟩,⟨⟨(R u80 Z798 80),(R Z4995 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1876,Z5602,Z1876,Z1876⟩,⟨(R u62 Z2792 62),(R Z6410 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R Z7754 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4420 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1089,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1089,Z1089⟩,⟨Z2157,Z5736,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6800,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R Z4778 u76 76),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),Z5301,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R (R Z5824 u109 109) u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,Z7093,Z3447,Z3447⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4882 u76 76) u109 109) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1678 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2612,Z6080,Z2612,Z2612⟩,⟨Z3718,(R Z7529 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),(R Z5029 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R Z5637 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z6488,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3995 u76 76),Z7844,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4591 u107 107) u109 109),Z158,Z158⟩,⟨(R Z1126 u94 94),(R Z5231 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2210 u35 35),(R Z5759 u107 107),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3303 126),Z6837,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2427,(R Z5848 u117 117),Z2427,Z2427⟩,⟨Z3522,Z7179,Z3522,Z3522⟩⟩,⟨⟨(R Z650 u109 109),(R Z4910 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1726,(R Z5534 u109 109),Z1726,Z1726⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,⟨Z3775,(R Z7596 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z897,(R (R Z5072 u84 84) u127 127),Z897,Z897⟩,⟨(R Z1975 u110 110),(R Z5665 u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5260 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,(R (R Z5786 u56 56) u120 120),Z2255,Z2255⟩,⟨Z3339,Z6874,Z3339,Z3339⟩⟩,⟨⟨Z440,(R (R (R Z4841 u76 76) u100 100) u109 109),Z440,Z440⟩,⟨(R Z1497 u94 94),(R (R Z5374 u90 90) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u80 Z2498 80),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3591,(R Z7255 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z4942 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R Z5565 u109 109) u127 127),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨Z2723,Z6280,Z2723,Z2723⟩,⟨Z3833,Z7707,Z3833,Z3833⟩⟩,⟨⟨Z971,(R (R Z5127 u84 84) u100 100),Z971,Z971⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6712,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4219 u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z980,(R (R Z5140 u84 84) u109 109),Z980,Z980⟩,⟨Z2041,(R Z5696 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3029 57),Z6734,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨(R u71 Z1172 71),Z5266,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2260,(R (R Z5791 u107 107) u109 109),Z2260,Z2260⟩,⟨Z3355,Z6881,Z3355,Z3355⟩⟩,⟨⟨Z453,(R (R (R Z4848 u76 76) u100 100) u127 127),Z453,Z453⟩,⟨(R u27 Z1560 27),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2509 57),Z5930,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7309,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4947 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1829,(R Z5580 u127 127),Z1829,Z1829⟩,⟨Z2738,Z6356,Z2738,Z2738⟩,⟨Z3858,Z7724,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4284 u90 90) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1060,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1060,Z1060⟩,⟨Z2105,(R Z5718 u107 107),Z2105,Z2105⟩,⟨Z3117,Z6760,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5285 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2313,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2313,Z2313⟩,⟨Z3424,Z7037,Z3424,Z3424⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4867 u76 76) u127 127),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u80 Z1640 80),(R (R Z5399 u90 90) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2585,Z6020,Z2585,Z2585⟩,⟨Z3690,Z7497,Z3690,Z3690⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5012 u107 107),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1894,(R Z5609 u109 109),Z1894,Z1894⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,⟨Z3880,(R Z7763 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4487 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5198 u90 90),Z1105,Z1105⟩,⟨Z2164,(R (R Z5744 u56 56) u120 120),Z2164,Z2164⟩,⟨(R u126 Z3197 126),Z6810,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u27 Z1353 27),(R (R Z5309 u117 117) u127 127),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2401,(R (R Z5831 u109 109) u127 127),Z2401,Z2401⟩,⟨Z3456,Z7124,Z3456,Z3456⟩⟩,⟨⟨Z606,(R (R Z4890 u76 76) u117 117),Z606,Z606⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5510,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2635,Z6108,Z2635,Z2635⟩,⟨Z3735,(R Z7578 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),(R Z5046 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1948,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1948,Z1948⟩,⟨(R u57 Z2943 57),Z6516,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4635 u109 109) u117 117),Z164,Z164⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2244,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2244,Z2244⟩,⟨Z3320,(R Z6844 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4822 u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,(R (R Z5361 u90 90) u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3563,Z7212,Z3563,Z3563⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1746,(R (R Z5548 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2676,Z6216,Z2676,Z2676⟩,⟨Z3783,Z7623,Z3783,Z3783⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1987 7),(R (R (R Z5672 u100 100) u107 107) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,(R Z5146 u84 84),Z989,Z989⟩,⟨Z2058,(R (R Z5703 u100 100) u117 117),Z2058,Z2058⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6739,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z270,(R Z4740 u76 76),Z270,Z270⟩,⟨Z1182,Z5272,Z1182,Z1182⟩,⟨Z2280,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2280,Z2280⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩,⟨⟨Z462,(R Z4853 u76 76),Z462,Z462⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5383 u90 90) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2524 57),Z5964,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3617,Z7328,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),Z4973,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1833,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1833,Z1833⟩,⟨Z2745,Z6380,Z2745,Z2745⟩,⟨Z3862,(R Z7736 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u117 117),(R (R Z5179 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2136,(R Z5725 u109 109),Z2136,Z2136⟩,⟨Z3121,Z6770,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5290 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z2320,Z2320⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R u80 Z1651 80),(R (R Z5404 u90 90) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2599,Z6036,Z2599,Z2599⟩,⟨Z3707,(R Z7512 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z811,(R (R Z5018 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1920 u117 117),(R (R Z5617 u107 107) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2849 u56 56),(R Z6456 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3885,Z7808,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4523 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R (R Z5204 u90 90) u117 117),Z1112,Z1112⟩,⟨(R Z2185 u110 110),(R (R Z5750 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3229,Z6816,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u27 Z1361 27),(R (R Z5336 u90 90) u117 117),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2406,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2406,Z2406⟩,⟨Z3500,(R Z7133 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z621,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z621,Z621⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨(R u99 Z2649 99),(R Z6130 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3741,(R Z7588 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z869,(R Z5059 u84 84),Z869,Z869⟩,⟨Z1962,(R Z5652 u127 127),Z1962,Z1962⟩,⟨(R u57 Z2947 57),(R Z6536 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R Z4647 u109 109) u127 127),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R u7 Z1143 7),(R Z5251 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R (R Z5771 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3325,Z6857,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R Z4832 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5366 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R (R Z5861 u56 56) u120 120) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3569,Z7244,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z680 80),(R Z4928 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1758,(R (R Z5555 u107 107) u117 117),Z1758,Z1758⟩,⟨Z2686,Z6244,Z2686,Z2686⟩,⟨Z3805,(R Z7688 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u27 Z926 27),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u71 Z2007 71),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z6672,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4251 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1032,Z1032⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5708 u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6746,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z293,(R Z4745 u76 76),Z293,Z293⟩,⟨(R Z1205 u56 56),(R Z5276 u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z5799 u56 56) u107 107) u120 120),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4859 u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5388 u90 90) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z5984,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7357 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z751 71),(R Z4992 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,(R (R Z5597 u100 100) u127 127),Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6400,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R Z7744 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4392 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1082,Z1082⟩,⟨Z2149,(R (R Z5731 u109 109) u127 127),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6793,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4774 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5295 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2356 62),(R (R Z5819 u109 109) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩,⟨⟨Z555,(R (R Z4877 u76 76) u109 109),Z555,Z555⟩,⟨(R u1 Z1666 1),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6056,Z2608,Z2608⟩,⟨Z3713,(R Z7526 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z830 1),(R Z5023 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1925,Z1925⟩,⟨(R (R Z2877 u117 117) u127 127),Z6476,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7815,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,Z5224,Z1121,Z1121⟩,⟨Z2196,(R Z5754 u107 107),Z2196,Z2196⟩,⟨(R Z3233 u64 64),Z6834,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2417,(R (R Z5844 u56 56) u120 120),Z2417,Z2417⟩,⟨Z3517,Z7168,Z3517,Z3517⟩⟩,⟨⟨Z631,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z631,Z631⟩,⟨Z1723,(R Z5527 u100 100),Z1723,Z1723⟩,⟨(R u99 Z2658 99),Z6172,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3760,(R Z7593 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z879,(R Z5066 u84 84),Z879,Z879⟩,⟨(R Z1971 u110 110),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6562 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4683 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5257 u100 100) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2252,Z2252⟩,⟨Z3331,Z6861,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4838 u76 76) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,(R Z5371 u90 90),Z1490,Z1490⟩,⟨(R u80 Z2489 80),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z4939 u90 90),Z705,Z705⟩,⟨(R Z1762 u100 100),(R Z5560 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6260,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3823,(R Z7693 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5119 u84 84) u109 109),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6692,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4276 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5165 u84 84) u109 109),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R (R Z5714 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3106,Z6753,Z3106,Z3106⟩⟩,⟨⟨Z297,(R (R Z4750 u76 76) u127 127),Z297,Z297⟩,⟨(R Z1229 u84 84),(R (R Z5281 u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2299,(R (R Z5806 u107 107) u127 127),Z2299,Z2299⟩,⟨Z3388,(R Z6995 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z493,(R Z4863 u76 76),Z493,Z493⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6000,Z2570,Z2570⟩,⟨Z3670,Z7390,Z3670,Z3670⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1879,Z5603,Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R Z6412 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3876,(R Z7755 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4439 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1097 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2159,(R Z5737 u127 127),Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z6802,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4780 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5302 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,Z7096,Z3449,Z3449⟩⟩,⟨⟨(R Z570 u28 28),(R Z4883 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2613,Z6084,Z2613,Z2613⟩,⟨Z3719,Z7535,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5640 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z6492,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3996 u76 76),Z7846,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4592 u107 107) u109 109),Z160,Z160⟩,⟨(R Z1127 u94 94),(R (R Z5232 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2212,(R (R Z5760 u107 107) u127 127),Z2212,Z2212⟩,⟨(R u126 Z3306 126),(R Z6839 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R Z4813 u76 76),Z387,Z387⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z5355 u90 90) u100 100) u109 109),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5850 u56 56) u120 120),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3524,Z7185,Z3524,Z3524⟩⟩,⟨⟨(R Z651 u109 109),(R Z4911 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1729,(R (R Z5539 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2668,Z6192,Z2668,Z2668⟩,⟨Z3776,Z7607,Z3776,Z3776⟩⟩,⟨⟨Z909,(R (R (R Z5076 u84 84) u90 90) u100 100),Z909,Z909⟩,⟨(R Z1976 u110 110),(R Z5667 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2956 121),Z6584,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4720 u117 117) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2256,Z2256⟩,⟨Z3341,Z6875,Z3341,Z3341⟩⟩,⟨⟨Z443,(R (R Z4842 u76 76) u100 100),Z443,Z443⟩,⟨(R Z1498 u94 94),(R Z5375 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2499 80),Z5874,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3593,Z7262,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4943 u90 90) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R Z5569 u56 56) u120 120),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2729,Z6284,Z2729,Z2729⟩,⟨Z3835,Z7708,Z3835,Z3835⟩⟩,⟨⟨Z973,(R (R (R Z5129 u84 84) u100 100) u107 107),Z973,Z973⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3018,(R Z6721 u28 28),Z3018,Z3018⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27649 ok27649)
