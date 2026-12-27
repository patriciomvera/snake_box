import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s36301 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473779) (lf 57349) (lf 57349)) (node (lf 86322065875085) (lf 837764092986343468) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 125358956118106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 7305703374689027883040) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 684626317392527492) (lf 12482723851) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239321546787) (lf 900819985864589366) (lf 30239321546787) (lf 30239321546787)) (node (lf 13960323212) (lf 7674566185375712411656) (lf 13960323212) (lf 13960323212)) (node (lf 8121147479) (lf 104465953177642) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 9329164408) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 1026922976333447226) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106488855) (lf 7453151215494289850380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 1071975470918910040) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 112160655638556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752216242) (lf 13422477384) (lf 12752216242) (lf 12752216242)) (node (lf 14967062734) (lf 8781623037976501747732) (lf 14967062734) (lf 14967062734)) (lf 3547567))) (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 6375858207) (lf 94566456229932) (lf 6375858207) (lf 6375858207)) (node (lf 12101460473106039095304) (lf 128658296356966) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315693613) (lf 1044943975939096608) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000833945388945089052676) (lf 954873081225707592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652230) (lf 8486457137089800208438) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 909801896485928968) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 972888576092618794) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 8633977029991542095896) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1035930177333149754) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 828753600296828940) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244321) (lf 972886377069330500) (lf 3244321) (lf 3244321))) (node (node (lf 88520954929289) (lf 10470015004) (lf 88520954929289) (lf 88520954929289)) (node (lf 96111964126363120197550110) (lf 1026932871938097228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 972878684648833046) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 1409392645) (lf 837755296490422283) (lf 1409392645) (lf 1409392645)) (node (lf 35736342700049) (lf 8486457131592242069548) (lf 35736342700049) (lf 35736342700049)) (node (lf 50033081294923) (lf 5460866824533992112136) (lf 50033081294923) (lf 50033081294923)) (node (lf 1076488969238724782) (lf 972881984123240510) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647185) (lf 112159515197516) (lf 647185) (lf 647185)) (node (lf 1351139265060642828) (lf 1035927978309894198) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 114912724066449) (lf 7969849198544423469064) (lf 114912724066449) (lf 114912724066449)) (node (lf 3318163) (lf 1071953475719954480) (lf 3318163) (lf 3318163))) (node (node (lf 5704491029) (lf 10201579544) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091763) (lf 112158642372672) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 828744804740546580) (lf 52233044189259) (lf 52233044189259)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867))) (node (node (lf 6789122479188201341064) (lf 1026922976333217832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033730115) (lf 1053954471447314508) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7969930271034297679894) (lf 1892455) (lf 1892455)) (lf 3211609))) (node (node (node (lf 1237127) (lf 918828887084204043) (lf 1237127) (lf 1237127)) (node (lf 3422904355) (lf 11543756844) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478226456714) (lf 7674512142180183867400) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1007699) (lf 127555698212902) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 15301640203) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 900822188511789114) (lf 7449600047) (lf 7449600047)) (node (lf 51132995625029) (lf 8191327221019652587528) (lf 51132995625029) (lf 51132995625029)) (node (lf 3244301) (lf 118759604551748) (lf 3244301) (lf 3244301))) (node (node (lf 30238650343447) (lf 7527109337371195686940) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 983104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 972878684514615316) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 1044957173300052048) (lf 3424567) (lf 3424567))) (node (node (lf 120409073868947) (lf 119855223881768) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 1053958869493825620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 101165404864538) (lf 131407143526567) (lf 131407143526567)) (lf 3506533)))) (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 86321998758028) (lf 8633913990591875072044) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646665) (lf 14630764634) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261412394) (lf 972878685319921696) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900803498022609030) (lf 1053944574500093963) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 30239724199971) (lf 100063611715638) (lf 30239724199971) (lf 30239724199971)) (node (lf 6376005711) (lf 6494001586253917896712) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 122058139484202) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 10200875032) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1044916486805815308) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 891817184522174526) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346069) (lf 918820094346887196) (lf 48929945346069) (lf 48929945346069)) (node (lf 104466155454618) (lf 126457259802696) (lf 104466155454618) (lf 104466155454618)) (node (lf 14966964382) (lf 828750302432985110) (lf 14966964382) (lf 14966964382)) (lf 3227973))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 14966595743) (lf 109962706092076) (lf 14966595743) (lf 14966595743)) (node (lf 128107668906183) (lf 15704506474) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076833839) (lf 1044953871543894048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293082253) (lf 1053952273028038728) (lf 95118293082253) (lf 95118293082253)) (node (lf 162730472685576) (lf 100063611895862) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040714439) (lf 7453277314084833198088) (lf 16040714439) (lf 16040714439)) (node (lf 208915397443676) (lf 1071975465952673834) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (node (lf 20669939732) (lf 918844280247222336) (lf 20669939732) (lf 20669939732)) (node (lf 66526426767385) (lf 101164465553420) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 127556905418820) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507017) (lf 1035913684256079900) (lf 119307280507017) (lf 119307280507017)) (node (lf 860289795624386718) (lf 8634058123372137234508) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 855766397136388118) (lf 15772442819) (lf 15772442819)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 981870486713761803) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 11543429164) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291179273090748661770) (lf 7305541231908302716936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958097) (lf 972888581193007178) (lf 1958097) (lf 1958097))) (node (node (lf 647215) (lf 14228217940) (lf 647215) (lf 647215)) (node (lf 11611177100) (lf 900822184887844922) (lf 11611177100) (lf 11611177100)) (node (lf 1728595) (lf 972852292208853000) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 8781541988576371720240) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 704576) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 7674539170375017906196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178801) (lf 8191327255104513048646) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 8053588008) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 116556286312532) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1044957169407737878) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359067))) (node (node (node (lf 22541666164741) (lf 11543085063) (lf 22541666164741) (lf 22541666164741)) (node (lf 12013854883) (lf 1035922480751755308) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 675614715459846152) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 936839987327434790) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 15704342535) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 8486421110491804434490) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429731908) (lf 1071984263790706696) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3162383) (lf 936857586492899398) (lf 3162383) (lf 3162383))) (node (node (lf 84022336846697872777953286) (lf 837755300651417628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515702) (lf 126451891093568) (lf 1515702) (lf 1515702)) (node (lf 6241820749) (lf 936830091722784788) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 1071984269562069086) (lf 3440955) (lf 3440955))) (node (node (lf 8043618171440365453450) (lf 983080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 119855223881814) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 999900282681540634) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 2214846487) (lf 918828887084367916) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 1035947769519194202) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 7305766425083811184672) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 352267) (lf 1105984) (lf 352267) (lf 352267)) (node (lf 88859811120685952419553286) (lf 900819989488533558) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 7453232278088559411208) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 108856349327402) (lf 16577781943) (lf 16577781943))) (node (node (lf 14027071633) (lf 774702706844860440) (lf 14027071633) (lf 14027071633)) (node (lf 417811) (lf 125356808634426) (lf 417811) (lf 417811)) (node (lf 103367511405016791359471638) (lf 7674521151578461880332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277083) (lf 8781541996272953114686) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 1026906483659030556) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211759) (lf 1026930674257133640) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 7305658333195195957270) (lf 7181475939) (lf 7181475939)) (lf 3211591))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 12819095703) (lf 918828887755554860) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013001) (lf 125352782266468) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503584176538449985582) (lf 12349374506) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112710479093893) (lf 112159514869836) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 981884782378696758) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396576851988690042896) (lf 855785093397463048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529086) (lf 972878686393663536) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 10201251864) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 954875276826345536) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307448473) (lf 999900281742016524) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326247) (lf 1071971067906097220) (lf 3326247) (lf 3326247))) (node (node (lf 119307817394325) (lf 837764092583575592) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015575691422) (lf 128656551526476) (lf 105015575691422) (lf 105015575691422)) (node (lf 195719848542276) (lf 909809593067536406) (lf 195719848542276) (lf 195719848542276)) (lf 3260753))) (node (node (node (lf 11074183301) (lf 112155286634507) (lf 11074183301) (lf 11074183301)) (node (lf 88521290514584) (lf 8486484153190006341676) (lf 88521290514584) (lf 88521290514584)) (node (lf 129206509478091) (lf 5534689829625983565832) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908913) (lf 828759099599880230) (lf 1908913) (lf 1908913))) (node (node (lf 1302673) (lf 9329115222) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1035930175722225722) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 7674737322161552801800) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 8781623053369664536624) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 8633850931400998748188) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 1026940568519524416) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 101166076821524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 8781650087062056714310) (lf 3375413) (lf 3375413))) (node (node (lf 85232590957989897477251082) (lf 112158239719464) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1017928978064261315) (lf 125358553464916) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 128108608643239) (lf 720660607338283034) (lf 128108608643239) (lf 128108608643239)) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 900822189115768890) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565637) (lf 837769590544482358) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162629) (lf 1044917586049024008) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023603) (lf 7969885243834116915238) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 983047) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 954865381355978810) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 738671712144621580) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 1071965575314260038) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 10469507100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515672) (lf 8456699968) (lf 1515672) (lf 1515672)) (node (lf 52232909938767) (lf 8191246162823429537812) (lf 52232909938767) (lf 52232909938767)) (lf 3277119)) (node (node (lf 18143888236557) (lf 128650914381864) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 983126) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266164902) (lf 8191327230915257237530) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112411) (lf 11543248940) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 126459138850916) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 936836688792551456) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 9329115200) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 8781397851398063046664) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 936857579513495594) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 837753101628162072) (lf 1543675923) (lf 1543675923)) (node (lf 3959840803) (lf 12483280954) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882133) (lf 7674539165976971395084) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440925) (lf 1044953873557159998) (lf 3440925) (lf 3440925))) (node (node (lf 88520954929301) (lf 125354795368476) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956063) (lf 8412670172889455689804) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459523) (lf 8781442895090918227990) (lf 7181459523) (lf 7181459523)) (lf 3342663))) (node (node (node (lf 1089541) (lf 10201653272) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 918828890439909420) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 891787501265010696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943823) (lf 111063023779914) (lf 16040943823) (lf 16040943823))) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 12214796342) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010118275088) (lf 972878683709308936) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3187075) (lf 891809487940780080) (lf 3187075) (lf 3187075))) (node (node (lf 5704425491) (lf 125354526933016) (lf 5704425491) (lf 5704425491)) (node (lf 11437260579116744491030) (lf 1026932871938015296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564262040) (lf 8191327223218675843084) (lf 14564262040) (lf 14564262040)) (node (lf 3162411) (lf 7674755370644922777670) (lf 3162411) (lf 3162411))) (node (node (lf 101715631349897) (lf 100064014286888) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028256) (lf 1026932873683042380) (lf 175926223028256) (lf 175926223028256)) (node (lf 15571132642) (lf 1044943975268007958) (lf 15571132642) (lf 15571132642)) (lf 3490133))) (node (node (node (lf 188423) (lf 1105960) (lf 188423) (lf 188423)) (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 6493920521460625080328) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007735) (lf 909828290939273254) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 1026940568519524363) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 900822185827434554) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1044946173351772168) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 1071961177267748926) (lf 3293449) (lf 3293449))) (node (node (lf 954846693886673028) (lf 7527091322972686172188) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322647) (lf 119855223881792) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244874) (lf 7305703368091958116372) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 8781623067663315697738) (lf 3506485) (lf 3506485))) (node (node (lf 102814874558611) (lf 8053768232) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 14228111444) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 101166076870682) (lf 135805324288199) (lf 135805324288199)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 981886979388424203) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125355399856260) (lf 102266795671606) (lf 125355399856260) (lf 125355399856260)) (node (lf 13960323274) (lf 828750301493461000) (lf 13960323274) (lf 13960323274)) (node (lf 135255098540210) (lf 1044953871946547238) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5435957257) (lf 1106046) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 954865383637680186) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295908500) (lf 828743704692031500) (lf 14295908500) (lf 14295908500)) (node (lf 3227925) (lf 127556906319946) (lf 3227925) (lf 3227925))) (node (node (lf 6715326495144419672198) (lf 85770363207708) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 918844283200045128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418591) (lf 8781559987581718446100) (lf 69825364418591) (lf 69825364418591)) (lf 3375425)) (node (node (lf 51129505521677) (lf 7527091331768779194412) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 126452293746774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257865) (lf 7305658338692754096160) (lf 15638257865) (lf 15638257865)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3506547) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 8043618180232095678508) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035937878814244998) (lf 126458467762266) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084331) (lf 8781442900588476366880) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 7379382255801213173892) (lf 12483387450) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56627600613411) (lf 100061330014262) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1044923083607244808) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 12348588074) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 6346382606463792283672) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 1053944574500323386) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 7674512144379207122956) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 127558248497246) (lf 3227927) (lf 3227927))) (node (node (lf 1253401) (lf 8412634117704157593628) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 119860189937736) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 1044957169273520148) (lf 122610177917086) (lf 122610177917086)) (lf 3457347))) (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 7527172396562072010796) (lf 10805829787) (lf 10805829787)) (node (lf 119311039013063) (lf 15436021862) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315497005) (lf 8781541979780278698016) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 954873077803057163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 954863184614424630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 936823494652805128) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 972891874627551274) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 900803496411463704) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1053944575440011322) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 891789696731267084) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 999907975236206660) (lf 3277089) (lf 3277089))) (node (node (lf 101715631349911) (lf 8634103132980131954716) (lf 101715631349911) (lf 101715631349911)) (node (lf 96114251522628260181950494) (lf 1053954470104973388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 999900282413105174) (lf 15772475619) (lf 15772475619)) (lf 3260747))) (node (node (node (lf 4630618117) (lf 918820090991050759) (lf 4630618117) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 8634031084182186917932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 5682227753418909384712) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958121) (lf 936857585150722118) (lf 1958121) (lf 1958121))) (node (node (lf 385035) (lf 116557292945492) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 1053942376416755766) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 891787497708224520) (lf 14027432081) (lf 14027432081)) (node (lf 3326211) (lf 7674737344151785357360) (lf 3326211) (lf 3326211))) (node (node (lf 83418980732527781374738436) (lf 10469310492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 116554004594752) (lf 101717107957927) (lf 101717107957927)) (node (lf 52233044189211) (lf 7010438369321756573716) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326251) (lf 8191291226307494019142) (lf 3326251) (lf 3326251))) (node (node (lf 7969714099905612644488) (lf 102262634922024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5033746499) (lf 112158642733132) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 8191327228716233981974) (lf 61029808136231) (lf 61029808136231)) (lf 3227993))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 1368199) (lf 1368199)) (node (lf 11208532131) (lf 1026915281094344748) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 8191020976244990836744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1007667) (lf 1071957877524906022) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 15301959780) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 918836584336949306) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 1044953869933281288) (lf 51133264076821) (lf 51133264076821)) (node (lf 3260685) (lf 122058139484228) (lf 3260685) (lf 3260685))) (node (node (lf 47830836387863) (lf 837755298369716252) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 1032256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 8781505944386189901844) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 1044957173836922968) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 15301640232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 116556689244244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 909811792090578970) (lf 127008828350631) (lf 127008828350631)) (lf 3359079)))) (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 87971467526284) (lf 837764096744439852) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535120453701) (lf 8486529214475047567450) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 999900283084193824) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1138699) (lf 102263910498362) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 828753600028393480) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 15570763818) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 7822194189957278826520) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 8412697184591615311930) (lf 450611) (lf 450611)) (node (lf 65427317907479) (lf 8781316788803793485836) (lf 65427317907479) (lf 65427317907479)) (node (lf 3162395) (lf 972881979022803006) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 128656283091016) (lf 1564735) (lf 1564735)) (node (lf 122610177917086) (lf 7305631311597431685142) (lf 122610177917086) (lf 122610177917086)) (lf 3260741))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 10671579287) (lf 8633977040986658373676) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125705) (lf 1032312) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291535) (lf 8781623044573571514400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112710479126669) (lf 109960223457352) (lf 112710479126669) (lf 112710479126669)) (node (lf 162730942472200) (lf 100064014549046) (lf 162730942472200) (lf 162730942472200)) (node (lf 16040845519) (lf 7674638242969750470664) (lf 16040845519) (lf 16040845519)) (node (lf 69826975227999) (lf 127558247759914) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013723795) (lf 8412670144302153367576) (lf 12013723795) (lf 12013723795)) (node (lf 20669939732) (lf 13422362688) (lf 20669939732) (lf 20669939732)) (node (lf 12691760790363645214744) (lf 909828289194442764) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227943) (lf 972891874627551300) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007063) (lf 1053928082765594652) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015844192430) (lf 981896877006602316) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442787) (lf 7969849206241004863510) (lf 15772442787) (lf 15772442787)) (lf 3178833))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (node (lf 88521223381137) (lf 94566053756972) (lf 88521223381137) (lf 88521223381137)) (node (lf 99740291233317385788735498) (lf 7674476113383164837896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 1071975469576732760) (lf 1958065) (lf 1958065))) (node (node (lf 81605370723245044590002182) (lf 1026937269984591883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634421388) (lf 918836583665762362) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839167571) (lf 999873890375729160) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 7969930285327948841008) (lf 3514795) (lf 3514795))) (node (node (lf 86321931657349) (lf 7822194192156302082076) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 128649974693952) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357895706) (lf 828750302298767380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244337) (lf 1044953874094030918) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 13422362664) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 116556688965716) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 8781650060673777647638) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391835))) (node (node (node (lf 40134925950981) (lf 900819990092513334) (lf 40134925950981) (lf 40134925950981)) (node (lf 15235080355) (lf 1053936878858616876) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 7305586267904576503816) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651140118577370775602) (lf 972868784883269670) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187857) (lf 15704580202) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 8633995063081749282874) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731860) (lf 5534689831825006821388) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3211535) (lf 972886383511928902) (lf 3211535) (lf 3211535))) (node (node (lf 84023517438318590189256710) (lf 900805692213428252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416630936) (lf 126452293746752) (lf 12416630936) (lf 12416630936)) (node (lf 6241820701) (lf 127553281490964) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 8043618172539877081226) (lf 1032232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 47833655337027) (lf 15301640278) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 1071957876719599642) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 4228128799) (lf 954857684640202796) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 1053962167626055770) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973834978) (lf 7969849211738563002400) (lf 15973834978) (lf 15973834978))) (node (node (lf 614411) (lf 524299) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 7674593206973476683784) (lf 6375989319) (lf 6375989319)) (node (lf 16577773750) (lf 118753161936938) (lf 16577773750) (lf 16577773750))) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 693631311247785996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293467) (lf 7969903271426765963326) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233365) (lf 1053928081825906716) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356211743) (lf 1053952272424058952) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 7674593214670058078230) (lf 7181492323) (lf 7181492323)) (lf 3227975))) (node (node (node (lf 1597587) (lf 9060401163) (lf 1597587) (lf 1597587)) (node (lf 14966579351) (lf 112161729380396) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035209) (lf 1053968765098475622) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503584176538181550126) (lf 101166882258992) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552835717) (lf 981896874993221643) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 125356540198966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 101164197117960) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902398014) (lf 999900284157935664) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 1026904284635775000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 112155958018112) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564360392) (lf 7674737324360576057356) (lf 14564360392) (lf 14564360392)) (node (lf 3375401) (lf 999917870841004100) (lf 3375401) (lf 3375401))) (node (node (lf 101715094446217) (lf 94566053412904) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 13691191372) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603340847750594628) (lf 936831191234412566) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342673))) (node (node (node (lf 738671712145571973) (lf 116553870016523) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88521290514576) (lf 8634058105779951190060) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410282221763) (lf 5682263782215928414216) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638077617) (lf 855785095410728998) (lf 15638077617) (lf 15638077617))) (node (node (lf 1433745) (lf 8456421387) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1053944574500143162) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7969885227341442498568) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 972881985465417790) (lf 3211529) (lf 3211529))) (node (node (lf 702645114753925252) (lf 774704905868115996) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015642841239) (lf 1035947767908483136) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 828753600833699860) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 1071984267951456326) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897410068490) (lf 14227767336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692867) (lf 126458065109076) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726957799) (lf 7305631313796454940698) (lf 135805726957799) (lf 135805726957799)) (lf 3277151))) (node (node (node (lf 79790579942186610048679940) (lf 918836583665713163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 94569074278532) (lf 7379535399074901999670) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 5903651732698609958920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1044943976341749798) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 1106040) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 8043735281518988918842) (lf 35737416622121) (lf 35737416622121)) (node (lf 14497259730) (lf 6124985642184786214924) (lf 14497259730) (lf 14497259730)) (node (lf 3326223) (lf 936859785516154954) (lf 3326223) (lf 3326223))) (node (node (lf 100615582834835) (lf 1035913683047809052) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 7822338331533634011208) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1044943975133790228) (lf 69825364451415) (lf 69825364451415)) (lf 3309887)) (node (node (lf 15944730714125) (lf 128651317035048) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 1032278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 101166076919840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 6375596059) (lf 1035922479140831276) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 128658162139236) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 127554086797344) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 918844280247222279) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 918834387595395126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 101164196904968) (lf 14027448519) (lf 14027448519)) (node (lf 25233924184) (lf 972886377069330474) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812111379) (lf 10201071640) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 8486529196882861523002) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603545) (lf 720652910756888588) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 8781623061066245931070) (lf 3522845) (lf 3522845))) (node (node (lf 84122774184073) (lf 126454307012636) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705591) (lf 8634031101774372962380) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 855785094336987158) (lf 15504023779) (lf 15504023779)) (lf 3457353))) (node (node (node (lf 872488965) (lf 83571944390680) (lf 872488965) (lf 872488965)) (node (lf 35736342749213) (lf 954857684774584364) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044949476249747592) (lf 666609718919331852) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943791) (lf 118759605174360) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046280383705464964) (lf 1026932871938015243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 12214845494) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448525) (lf 999900281473581064) (lf 14027448525) (lf 14027448525)) (node (lf 3195139) (lf 936845484885573680) (lf 3195139) (lf 3195139))) (node (node (lf 1946361877) (lf 126454038577176) (lf 1946361877) (lf 1946361877)) (node (lf 11437512784544503578662) (lf 1035940071326974016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311240331416) (lf 1044953870201716748) (lf 119311240331416) (lf 119311240331416)) (node (lf 3195179) (lf 8191264204709729747014) (lf 3195179) (lf 3195179))) (node (node (lf 119307817394313) (lf 900822184887795752) (lf 119307817394313) (lf 119307817394313)) (node (lf 175926222913568) (lf 8634112166567665778764) (lf 175926222913568) (lf 175926222913568)) (node (lf 127558718603428) (lf 8781541974282720559126) (lf 127558718603428) (lf 127558718603428)) (lf 3539285))) (node (node (node (lf 319495) (lf 9060679720) (lf 319495) (lf 319495)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 828743704423596040) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 936849888703545382) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 1035947770391609434) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 8043681238323460374586) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 7969930263337716285448) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 108863999754308) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 100066027552796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 15301640256) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489244826) (lf 8781442893991406600212) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 8191327260602071187536) (lf 3522869) (lf 3522869))) (node (node (lf 120407060603027) (lf 14630469672) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 1026937271326900308) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 747682203357724698) (lf 135805324288167) (lf 135805324288167)) (lf 3391845))) (node (node (node (lf 79791760605869320014209030) (lf 981886982677020730) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1026915284114751620) (lf 8412553067204515938358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362968260748) (lf 720650711733633032) (lf 114362968260748) (lf 114362968260748)) (node (lf 2023543) (lf 8781623047872106397734) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1032203) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 954865384040333370) (lf 35737416572945) (lf 35737416572945)) (node (lf 14497259668) (lf 7010429357724455305228) (lf 14497259668) (lf 14497259668)) (node (lf 3277077) (lf 972891881070067792) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 7527172387765978988572) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957843482) (lf 116561655005256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913148743045081579550) (lf 8781587009179482718228) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 8043600165833586163756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127007083520195) (lf 128650914381910) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638241481) (lf 891800691847544864) (lf 15638241481) (lf 15638241481)) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (node (lf 87971467575444) (lf 102266124582956) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035941177416278150) (lf 128657491050586) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 855785095008075808) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 900799099506311300) (lf 1026922976333217803) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628003282983) (lf 12214337590) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 101166076723208) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 108863999754282) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 102262635151418) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 7969660049559096819724) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277079) (lf 1071978769453793374) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 8633995046589074866204) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752216218) (lf 981894677983346760) (lf 12752216218) (lf 12752216218)) (node (lf 14967062686) (lf 8781650059574266019860) (lf 14967062686) (lf 14967062686)) (lf 3178821))) (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 7822320301741961707564) (lf 10805829783) (lf 10805829783)) (node (lf 128107132035271) (lf 15436071014) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 7969930276531855818784) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 13422878792) (lf 95117487743109) (lf 95117487743109)) (node (lf 26940786663433) (lf 12214517814) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 792708305771692040) (lf 16040714443) (lf 16040714443)) (node (lf 1007725) (lf 999917870841004074) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 112160387203096) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 1053944575842664506) (lf 12550824083) (lf 12550824083)) (node (lf 48933972287513) (lf 127552744407052) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326241) (lf 127556636950596) (lf 3326241) (lf 3326241))) (node (node (lf 119307817394327) (lf 1026906485001322524) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911309487) (lf 112158239801420) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 127555698081814) (lf 15504007363) (lf 15504007363)) (lf 3293515))) (node (node (node (lf 4630683653) (lf 918820090991050763) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 954857687056285740) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 58829174300739) (lf 5903588682303826657288) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040927441) (lf 972886382169751622) (lf 16040927441) (lf 16040927441))) (node (node (lf 385055) (lf 981901273039798283) (lf 385055) (lf 385055)) (node (lf 11812577444) (lf 1053942376819408950) (lf 11812577444) (lf 11812577444)) (node (lf 14027399313) (lf 909801896486141960) (lf 14027399313) (lf 14027399313)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 85769960357916) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 14227767360) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 7305586274501646270484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 1044949476047454278) (lf 3391789) (lf 3391789))) (node (node (lf 7969822190145161576584) (lf 102263037575208) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97322144410151951708749891) (lf 14227783764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012121219142) (lf 1044953870872805398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3277145))) (node (node (node (lf 1630343) (lf 981879282806915079) (lf 1630343) (lf 1630343)) (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 8781316786604770230280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7969849215037097885734) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8043699252721969889338) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 8781623031379431981064) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 15570763844) (lf 3293453) (lf 3293453))) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1035953265466703936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 891794094777991188) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 8781650096957661364312) (lf 3359035) (lf 3359035))) (node (node (lf 8043492070650799079562) (lf 15435874344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681115941660810297348) (lf 14630469718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 7969786158045244817434) (lf 135805726941383) (lf 135805726941383)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1302559) (lf 837764097147093036) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1026940570264436826) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176132714901618730) (lf 127555698163744) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 106507) (lf 102263037575179) (lf 106507) (lf 106507)) (node (lf 88858040197222780681601030) (lf 8486403093894271664182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 747672309497905160) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 130854232637482) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 774702704563159064) (lf 14026940553) (lf 14026940553)) (node (lf 483379) (lf 8634058113476532584506) (lf 483379) (lf 483379)) (node (lf 65426780905495) (lf 675616914483101708) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 1071961172301348926) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 954848890963263516) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244535) (lf 13422755912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1044923084546768918) (lf 1859683) (lf 1859683)) (lf 3342661))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 12819095707) (lf 900814491527741484) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147913) (lf 1053967665184194660) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 101166211170342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552868493) (lf 109960223506504) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 119858981978166) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 7969786148149640167432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438225983) (lf 101166881472560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 8634031073187070640152) (lf 14161207443) (lf 14161207443)) (node (lf 2523156) (lf 109959216431168) (lf 2523156) (lf 2523156)) (node (lf 103972048106303450790821912) (lf 936849886958714892) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260711) (lf 999913472794427460) (lf 3260711) (lf 3260711))) (node (node (lf 88520954912905) (lf 1053928083168247836) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844192414) (lf 125358016593996) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876069) (lf 8781505945485701529622) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 10000375941) (lf 1026906483658555403) (lf 10000375941) (lf 10000375941)) (node (lf 725166411895472272) (lf 94566456410156) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 113813212455107) (lf 1044912088490803208) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040730801) (lf 127558248333406) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187979) (lf 116556688949259) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 102260353269818) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 127552476184584) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 8191327243009885143088) (lf 3547567) (lf 3547567))) (node (node (lf 117108525703317) (lf 774704903586414620) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 8456421440) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 7305631310497920057364) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260721) (lf 8781623065464292442182) (lf 3260721) (lf 3260721))) (node (node (lf 85231410240267290920763402) (lf 109959216431144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 119860995244116) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 1071984264730230806) (lf 131407277777123) (lf 131407277777123)) (lf 3440987))) (node (node (node (lf 22541666230281) (lf 12214919222) (lf 22541666230281) (lf 22541666230281)) (node (lf 1017911383462019235) (lf 1053936879261270060) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 59928551710789) (lf 7674521149379438624776) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023651) (lf 127554489450534) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 15704342539) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 918836586618650682) (lf 16040583343) (lf 16040583343)) (node (lf 12544200348022960848916) (lf 5682263784414951669772) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3244303) (lf 999907981276201030) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 918820090991345692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416630936) (lf 128650914381888) (lf 12416630936) (lf 12416630936)) (node (lf 6241755165) (lf 7453376399873705295892) (lf 6241755165) (lf 6241755165)) (lf 3162431)) (node (node (lf 1286173) (lf 125352782102568) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 15435874390) (lf 47834058006599) (lf 47834058006599)) (node (lf 8781695141208057757862) (lf 891797393312874522) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441003)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 6375612447) (lf 94563771875372) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 1053962168028708954) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973834954) (lf 8191210140623480274976) (lf 15973834954) (lf 15973834954))) (node (node (lf 1155211) (lf 1138752) (lf 1155211) (lf 1155211)) (node (lf 100617059360931) (lf 918834385313693750) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 7969741112153366380552) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 130849266237482) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405347) (lf 128655343566906) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 693631312992616460) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7969930293024530235454) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 85769960734748) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956087) (lf 109959619477576) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 127553415495702) (lf 6913024067) (lf 6913024067)) (lf 3260743))) (node (node (node (lf 1597603) (lf 1105931) (lf 1597603) (lf 1597603)) (node (lf 14966841503) (lf 8412634126500250615852) (lf 14966841503) (lf 14966841503)) (node (lf 128107668906121) (lf 126452293894246) (lf 128107668906121) (lf 128107668906121)) (node (lf 110621361574202983892762670) (lf 127555161325616) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552966797) (lf 13691314252) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 126456051843126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252525584) (lf 891813890416492552) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 14093884496544365527102) (lf 127555698294832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1220629) (lf 83570937479192) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 981896874993221696) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 8191246158425383026700) (lf 14564360344) (lf 14564360344)) (node (lf 3457321) (lf 127557845057604) (lf 3457321) (lf 3457321))) (node (node (lf 119307280490633) (lf 837769590141796392) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356162593) (lf 13691240524) (lf 35738356162593) (lf 35738356162593)) (node (lf 195720318328900) (lf 127553415708694) (lf 195720318328900) (lf 195720318328900)) (lf 3391829))) (node (node (node (lf 1105927) (lf 9060401192) (lf 1105927) (lf 1105927)) (node (lf 88521290481808) (lf 981879284820557868) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206375243971) (lf 5903624711100845686792) (lf 129206375243971) (lf 129206375243971)) (node (lf 1712305) (lf 101166210383910) (lf 1712305) (lf 1712305))) (node (node (lf 1695889) (lf 9329164374) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 102262634971194) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 8191246156226359771144) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 999903583229689918) (lf 3227913) (lf 3227913))) (node (node (lf 7822122132367603810436) (lf 774704906270769180) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 1053962166686400576) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 7305658332095684329492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 8191291228506517274698) (lf 3424565) (lf 3424565))) (node (node (lf 102815008792731) (lf 116556286296104) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530236715075) (lf 128657088397396) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777095) (lf 7674566195271317061658) (lf 131407277777095) (lf 131407277777095)) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 954865381221548043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125355869642914) (lf 7527109351664846848054) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344827939107644646129676) (lf 693629112224530440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 7969930279830390702118) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 983051) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 116560715481146) (lf 35737416605737) (lf 35737416605737)) (node (lf 118761551708308) (lf 666609713483513868) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178773) (lf 972888582535184458) (lf 3178773) (lf 3178773))) (node (node (lf 100615985504407) (lf 1053928081825726492) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 112163608428616) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 8781541973183208931348) (lf 69825364451407) (lf 69825364451407)) (lf 3326271)) (node (node (lf 18143888187405) (lf 8456699944) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 125352782102614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 828753601639006240) (lf 15638257893) (lf 15638257893)) (lf 3309935)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 4228112407) (lf 1053936877918748716) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 15301804132) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1071944679626932256) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217805837) (lf 918844284475113544) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 918834387998048310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 74771354435592) (lf 14966989007) (lf 14966989007)) (node (lf 1040507) (lf 127556636950570) (lf 1040507) (lf 1040507))) (node (node (lf 3422724115) (lf 7527172385566955733016) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 1026922978078392378) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 7305631306099873546252) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 1044957172092092478) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462613) (lf 128653330300956) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705567) (lf 954875279242330188) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772459235) (lf 101165136642070) (lf 15772459235) (lf 15772459235)) (lf 3490121))) (node (node (node (lf 1409359877) (lf 83571944439832) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749209) (lf 116559775957036) (lf 35736342749209) (lf 35736342749209)) (node (lf 1044953874766045320) (lf 891789700288266252) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911023) (lf 15570763940) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980775231620) (lf 1035940073810214988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351139265060642858) (lf 8486529194683838267446) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 14027448521) (lf 127555697967112) (lf 14027448521) (lf 14027448521)) (node (lf 3227907) (lf 972874282441408560) (lf 3227907) (lf 3227907))) (node (node (lf 5704458261) (lf 128653061865496) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578646) (lf 1053954470104891456) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 8781623033578455236620) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 1044946177512521798) (lf 3244331) (lf 3244331))) (node (node (lf 119309428072601) (lf 102260353220648) (lf 119309428072601) (lf 119309428072601)) (node (lf 1597507) (lf 1035940072937799756) (lf 1597507) (lf 1597507)) (node (lf 15369781412) (lf 7674755344256643710998) (lf 15369781412) (lf 15369781412)) (lf 3359063))) (node (node (node (lf 581639) (lf 9060728872) (lf 581639) (lf 581639)) (node (lf 3422871587) (lf 128654404042796) (lf 3422871587) (lf 3422871587)) (node (lf 8043708269824413548682) (lf 666607516205088776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 972878685722574886) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 15301640199) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 8191291192222633558024) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 111063023042628) (lf 3178765) (lf 3178765))) (node (node (lf 954848893111279748) (lf 8486322014807327686684) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7010591510958326464662) (lf 15435874368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 101165002424340) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 1044953874765119568) (lf 3359031) (lf 3359031))) (node (node (lf 120409073885339) (lf 1053962166686400552) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692805) (lf 1026937271729553492) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108608413863) (lf 828753601236353050) (lf 128108608413863) (lf 128108608413863)) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 12482723847) (lf 110511187370117) (lf 110511187370117)) (node (lf 125355869642884) (lf 8486340043499488362550) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362968260748) (lf 7305631303900850290696) (lf 114362968260748) (lf 114362968260748)) (node (lf 8523817079) (lf 1044957170481479718) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 125352782102539) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 981886979388653626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 666609715228344332) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326229) (lf 127557308973136) (lf 3326229) (lf 3326229))) (node (node (lf 819738705199775878) (lf 109961632350236) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104749883086422042) (lf 8634031099575349706824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 8191327227616722354196) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440961)) (node (node (lf 88521223397525) (lf 100067101294636) (lf 88521223397525) (lf 88521223397525)) (node (lf 127007486189767) (lf 128651317035094) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 972865486348173344) (lf 128108541542600) (lf 128108541542600)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 87971467575436) (lf 8486340038001930223660) (lf 87971467575436) (lf 87971467575436)) (node (lf 1035941177349128326) (lf 14630715482) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 891813892027105312) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 900803497552822404) (lf 1035930178205564986) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 56628540153895) (lf 1035927976698970166) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 127554355789832) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 118759604551722) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 702645112806801432) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 102263037804602) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 8191020978444014092300) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 130857454469230) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 918820093944234012) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550815898) (lf 125357748158536) (lf 12550815898) (lf 12550815898)) (node (lf 122610177917086) (lf 693636808805924886) (lf 122610177917086) (lf 122610177917086)) (lf 3195205))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 12819112095) (lf 900814489246040108) (lf 12819112095) (lf 12819112095)) (node (lf 114912455614601) (lf 15704457322) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 8191327234213792120864) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112709673787525) (lf 1035937874518523976) (lf 112709673787525) (lf 112709673787525)) (node (lf 162730942472230) (lf 1026920777310191670) (lf 162730942472230) (lf 162730942472230)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (node (lf 893021) (lf 127557845057578) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 954846689658306584) (lf 14161191059) (lf 14161191059)) (node (lf 2523186) (lf 102263038083130) (lf 2523186) (lf 2523186)) (node (lf 66526426865689) (lf 7305703363693911605260) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 1071965570347876420) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462601) (lf 8634112140179386712092) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911309471) (lf 119860458373196) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 1071957876451164182) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 954848888546885643) (lf 9463472261) (lf 9463472261)) (node (lf 10625612834976808763408) (lf 954857687458938924) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99739700883462732043010058) (lf 630578719186059272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927409) (lf 127556637720646) (lf 16040927409) (lf 16040927409))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 11812577420) (lf 100064014827574) (lf 11812577420) (lf 11812577420)) (node (lf 941365585509941392) (lf 936823494653018120) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3416479) (lf 1044943977012838448) (lf 3416479) (lf 3416479))) (node (node (lf 117108257235091) (lf 6715389547731715719196) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 116556286296128) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 8781325800401094754324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3457325) (lf 8781587036667273412678) (lf 3457325) (lf 3457325))) (node (node (lf 7969822190145161560200) (lf 524328) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 13624729795) (lf 1026937269984608340) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 8781623039076013375510) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342681))) (node (node (node (lf 1122313) (lf 981879282806915083) (lf 1122313) (lf 1122313)) (node (lf 15235063971) (lf 1035922480349102124) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 828744803935240200) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 891803990382641190) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 15435874315) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 112162668904506) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 1044957168468213768) (lf 51132995510293) (lf 51132995510293)) (node (lf 3326221) (lf 130854232637508) (lf 3326221) (lf 3326221))) (node (node (lf 47832447049751) (lf 8633913981795782049820) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 125352782102592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 909808493555908628) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 1071984269159415896) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539944263818) (lf 15704342568) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681115943860034904068) (lf 119854821228630) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 972878684917268506) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 2214846491) (lf 900814488306450476) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1035947769116541018) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 1071957877122252832) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 109960223064128) (lf 221195) (lf 221195)) (node (lf 88859811084653856798556166) (lf 900819989085880374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 7305658325498614562824) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 972881979022753834) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (node (lf 417827) (lf 981886981401952314) (lf 417827) (lf 417827)) (node (lf 103367511432038939215151174) (lf 7453160222693544607756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 7969885257028256448574) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 10469687324) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 13422805064) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 828753600967917590) (lf 6913040483) (lf 6913040483)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 14966579355) (lf 7822338316140471222316) (lf 14966579355) (lf 14966579355)) (node (lf 128107668971721) (lf 1053967665586847844) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503516619794991923246) (lf 127554490236966) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 954875276826345483) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 8412697182392592056374) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1044931879700398088) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529118) (lf 891813893100847152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 954846691940007960) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 109959619084352) (lf 1499191) (lf 1499191)) (node (lf 12691900403601361141784) (lf 972878683977744396) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3309863) (lf 127557308121156) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349909) (lf 85770363666460) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015844126878) (lf 126457528238156) (lf 105015844126878) (lf 105015844126878)) (node (lf 195720318328930) (lf 891795194289618966) (lf 195720318328930) (lf 195720318328930)) (lf 3244369))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 119858310889516) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416455883) (lf 8781280757807751200776) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908945) (lf 101166210170918) (lf 1908945) (lf 1908945))) (node (node (lf 1187975) (lf 1106006) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 12482773050) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 7453376393276635529224) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 1044953872617635888) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235077) (lf 94568469331996) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 14630469696) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 7674566191972782178324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309873) (lf 1044957172628963398) (lf 3309873) (lf 3309873))) (node (node (lf 85232590831888008332066826) (lf 13690830888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 8634058127770183745620) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 720660605593452570) (lf 128108608643271) (lf 128108608643271)) (lf 3490139))) (node (node (node (lf 40134926016521) (lf 1026920777309929483) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905692565667) (lf 94566456688684) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 7969669054559328321544) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7674737338654227218470) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 15704612970) (lf 2214731789) (lf 2214731789)) (node (lf 1071961176731410598) (lf 918836587021303866) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544200349672429617172) (lf 5903624713299868942348) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3260687) (lf 127556637884486) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279848181766) (lf 85767678853148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416630936) (lf 128651317035072) (lf 12416630936) (lf 12416630936)) (node (lf 1826911) (lf 7674737328758622568468) (lf 1826911) (lf 1826911)) (lf 3211583)) (node (node (lf 18143888236565) (lf 126451891093544) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 15704342614) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 7674737332057157451802) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 2080595991) (lf 981879282807078956) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 119855224127578) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772434634) (lf 891800691847757856) (lf 15772434634) (lf 15772434634))) (node (node (lf 1269899) (lf 125353386082368) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 8043699250522946633782) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1044926382142177288) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 909835981346619434) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 8486340027006813945880) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 12483231802) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 7305604284502109274124) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391773) (lf 8191327250706466537534) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233353) (lf 119857237147676) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956079) (lf 116561923440716) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024035) (lf 7305703369191469744150) (lf 6913024035) (lf 6913024035)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 83571944112152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 918828890037256236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044953874766045382) (lf 128651317149802) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040943847) (lf 104465954013246) (lf 16040943847) (lf 16040943847))) (node (node (lf 6346382602072256233604) (lf 13690830859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 936849886690279432) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162371) (lf 7969849220534656024624) (lf 3162371) (lf 3162371))) (node (node (lf 1946329107) (lf 119856968712216) (lf 1946329107) (lf 1946329107)) (node (lf 65424633159703) (lf 13690830912) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311240331416) (lf 1044943974596919308) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522857) (lf 1071975465952673860) (lf 3522857) (lf 3522857))) (node (node (lf 119309428007061) (lf 12214255656) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223028272) (lf 1026932873280389196) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474425509) (lf 7674737329858134196246) (lf 128108474425509) (lf 128108474425509)) (lf 3424597))) (node (node (node (lf 73735) (lf 119852807553035) (lf 73735) (lf 73735)) (node (lf 88521156264080) (lf 981879285223211052) (lf 88521156264080) (lf 88521156264080)) (node (lf 129207314784459) (lf 6124985639985762959368) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857454665904) (lf 891813892429758502) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1302667) (lf 14630871130) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 102263037624378) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1044943974328483848) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 127556101013566) (lf 3260681) (lf 3260681))) (node (node (lf 954848893111279762) (lf 819740898383806492) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105015642742935) (lf 119854821228608) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8781397857995132813332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 8191327257303536304202) (lf 3473717) (lf 3473717))) (node (node (lf 120407194837147) (lf 704552) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 14228062292) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 7969714100451206758426) (lf 131407277777063) (lf 131407277777063)) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 102260353220619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1026915284114751620) (lf 837769592020877366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 7305604282303086018568) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 8191327237512327004198) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 1138808) (lf 3288473609) (lf 3288473609)) (node (lf 26941055115281) (lf 8634031091878768312378) (lf 26941055115281) (lf 26941055115281)) (node (lf 118761551708308) (lf 6493920523659648335884) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195157) (lf 999910180299456586) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 85769960554524) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 8633995070778330677320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 7674755343157132083220) (lf 69825364418639) (lf 69825364418639)) (lf 3350935)) (node (node (lf 51129505521685) (lf 6863008545114027376684) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821735768226848774) (lf 126451891093590) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 747685503637438496) (lf 128108608659657) (lf 128108608659657)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 94566053576748) (lf 6375596055) (lf 6375596055)) (node (lf 12101460469257547055112) (lf 15301853284) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693645) (lf 7674737335355692335136) (lf 7315693645) (lf 7315693645))) (node (node (lf 80999653353768227677749252) (lf 954873077803057159) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981061849222) (lf 116560447045686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 891787497708011528) (lf 16040730831) (lf 16040730831)) (node (lf 1007723) (lf 1071965570347876394) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1035930176930496570) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 7674566187574735667212) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211553) (lf 936857579513495620) (lf 3211553) (lf 3211553))) (node (node (lf 119307280507029) (lf 10469965852) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216672815) (lf 13690912844) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 891813891356016662) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 4630585349) (lf 774704900767711243) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 8412670155297269645356) (lf 35736342732825) (lf 35736342732825)) (node (lf 1663051) (lf 101166210834470) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 130854233079918) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253969) (lf 112158642372619) (lf 253969) (lf 253969)) (node (lf 1351139264859291660) (lf 1026920779055136822) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14027432137) (lf 1071957875511640072) (lf 14027432137) (lf 14027432137)) (node (lf 3260675) (lf 127555160539184) (lf 3260675) (lf 3260675))) (node (node (lf 1946329093) (lf 10201530392) (lf 1946329093) (lf 1946329093)) (node (lf 11437512784544503480342) (lf 112158239719488) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52233044189267) (lf 1044957168736649228) (lf 52233044189267) (lf 52233044189267)) (node (lf 3260715) (lf 8781560015069509140550) (lf 3260715) (lf 3260715))) (node (node (lf 119309428007049) (lf 12482723880) (lf 119309428007049) (lf 119309428007049)) (node (lf 4765294659) (lf 1053954471044661324) (lf 4765294659) (lf 4765294659)) (node (lf 15571132580) (lf 1044946174291296278) (lf 15571132580) (lf 15571132580)) (lf 3178841))) (node (node (node (lf 1122439) (lf 837764092583575563) (lf 1122439) (lf 1122439)) (node (lf 6644097059) (lf 11543707692) (lf 6644097059) (lf 6644097059)) (node (lf 8634004080183119200394) (lf 7305577260705321746440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 15301927012) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 900822188109135930) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1044949471886704648) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 114361557975108) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 819740902141902876) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 15704342592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 891813891221798932) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 8781623070961850581072) (lf 3408183) (lf 3408183))) (node (node (lf 120409073901723) (lf 119854821228584) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 1053958869091172436) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 792718200034115610) (lf 131407143526599) (lf 131407143526599)) (lf 3457381))) (node (node (node (lf 110511187435657) (lf 12483354682) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 837769594302578742) (lf 1368103) (lf 1368103)) (node (lf 13758972044) (lf 7453205256490795139080) (lf 13758972044) (lf 13758972044)) (node (lf 8121147495) (lf 891809487940616234) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 128652189565034) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 12482953274) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 7305577262904345001996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 999917876880851032) (lf 3162391) (lf 3162391))) (node (node (lf 819742003801809030) (lf 900805695434719260) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015911276699) (lf 954873080219074632) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382309134366) (lf 1044953870738587668) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3522881)) (node (node (lf 88521223397517) (lf 819749698637578284) (lf 88521223397517) (lf 88521223397517)) (node (lf 927851487757353094) (lf 8456699990) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 792721499911225376) (lf 1925227) (lf 1925227)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p36301 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4322397c3350e5d432608f833520c543068608464a18f00ec05146f181961bc43ea87f50c650c061528300a187121402b83c32185431602b90c388260fd2180c30120111bb637680caa18300a407446ed8dda41a403b46f38de6032a85fc6ad074542f602b818b02d542ee2fa8278a173181422550b7a0d21eba85ac6e9019542c613e828e9f7b42c406543019f7a0c023fec81f0ffa19aa859c18b01ea0a94168872ea08f0ed418050178d5a18ca397c057208e1f54397828d0026001c80b504780ae1b643839046a07740ec14850b18dde1dc63f98770a15f047c10b809106ea0cd40e690a30e061c3a80fc0190196407c35d47418faa1d02856c121215505f6030817ca1570184119817a8f13201c3c447998eee1e62393c72701951bae37580caa0430dd4065902103993e5606584b71f2a1ba2854d06b048540ae131902aa14f015c076809f00ea429683486e0a147047c0b442b186ea0ac2800c0632001428617283aea13f0244158509da1060a9c39a8810a1370bd41dd5099871e0eda84bc82d0ecf207c3b350958e061c82849c7f30e7d42463d987770dcd1b963a087d50dc9423e08282c3060d414e04a81050586414a846c80d0ef9422e171829aa1131a5c843c6a91016207c40e47358ff21cd2842c061024205f2365c6cb0f7140061719000a10719f434b5081905a1f2e40f87ca9fc71a0c34b47659fc61d92406c80f101941fe37880ca8f6b207c3da507d861a0ca283dc30d064d1b1e36386a8a0f30c4c1cd8378a067040c8194829905620a47f946f78dee20643695077861a0de43b2882b10121a5a83ac10903420202839c4ab0b0d1b1608086c4a00b034406b9004a0e30184118834902f1417e186905e8e5b016c377872d019618ac149506f85661cee065901f0e751ce640b87389f87012c7e1506d84b6170c149472b900e1caa835c72120d3201c36a506783de090a7fdc05b054a3fea832c18b0485418e02c80cb207a05c2830c0ff0195417e1938fdb06f141764158764a0b7044412a43b381ca0eca82cc32720af3fc434b4ffb807a01ca36fc8190dbd3e1e33586a91f0e1fea359cffb0d6541567fd8ff28d9f1b3c4148fdea0a7013c05b504b90321cea81dd03b0e5540de02d904a8e4f1ba440b86dc8d8b025402380b68d831e6406586c50de51ae6393872f0d721b043688797206d414637680caa06f40dc03b504f877e032c1fa86ed0f27201c3c9504d8e5e1f543cb504b84b60a3a824c3c30a120fe2823c073000a05a2822c04b1f35410e04c9041893203a281fd03d019540e681c80ca8e07201c381503d8e0640ee40386eca0731bbc7d981688e9f1b043a7503780120fd281ac04f04e540ce04a820320091bfe40b86fea063016480d502f83060202816c073200f032c80386d0a0570ba40318347053540a63f98710a027404c3935027842e05a2812c8170e4d408e02f80808e1b2064386478f902e1e3a810c70d203f206437541e7812e079a80ec0d1060d406e06590198dd21ae438e82448e0b1c143f9872ca02f05a403990158dfe404e40b86d0a0231c7c807c8190ded3e9604c8fa4a01b1b04397500b905a1fae40f87ea84fb1cbc06586c10de109d613a802104f907ae04b81eaa013096c14641eb825207aa803c8170dd1401602680b6a007018c174900184c60a6a043c05f010d3ffe33e86b11efb3df434a4ffd804600d41394ffb90521b3c40dc81b0d513dfe04b81ea875b19f47bf43ab875a038c1d5476381ca0eba366c6cd0ec53f6e7ed876484d709a413586789ff313ac34cc7b90d321b2e36588129fef02ac2404ff58cfe1a527f9c67d1fbd3f4e7e987649fe3202c3a9c81f0ea51b2640686c90efa0eda7f7c2f1076d3fb635c87ab09653fae34583ef0a1d3fa611a83af01ce16227f3c267006d3f9634486b29fc71b3c3bc83b89fc30ee419e87790ebb20ac3ae4fdf8d3a1aca3aac75507721b243be4fdd90523f6e41587509fb30ca47d4c6a91f521d527ebc16506791ffe3ff866a8f6f203c3db47c990561f227eac7c91fa720ac40447618d921d8419e47bd90561ef27e8c80f0ea93f3e22b84789f9b1a241ca833a9f97145c7e4c4cb09d13f1e13283869f8b017c08580809f87017c21a80869f270f1c7c94fc1813212841e384649f7f04840a94fbd8e4e205c3a44fbb81a203542c1476d902e1db27dcc0d501ca093a7dbc41119ad0ffe03283fe9f6b1e547d9c7f30e093ec620085d98b9e176433c4faf81b6038401b4fad8b6a3eae35487dd1f53203c410426784ca099c33c4fa780ca12841ff4fa5894611927d1c05f022206ec21880829f4312ac0744f9f8452160a7cec109044a068412741b98212017c0dc808084af06c429d425184ae03441284f9b80be10cc0424f9981c6094a7cbc05f021602127cac8170f553e4e04c84a108b91616114824c8b03161407285809f2312742c34f8f8936109c1ff4f8d8d520edc40e881f0ef51b1e41086c90eaa2074363880b1ee53e2e2b286a10886186c7c4c5470d521f247c3c82b10353e1634b85af10161f6e40f87da9f071a842b28623057a1aa43a387f910453e06093813104093dfe34b86b11efb20247bdc82b10513de609881e49eef1a0c34c4f7589aa135c01b4f738d323dc632f83269edf1a8c189838d06ed3db65a4851d16553dae552851d1515) (ReplayFast.packedGroup 6 0x456c00982b4a2b70dd410c81cca2b30ec48abc31d070d4556172823521d93e8611a8fa0a2a7168c30b5151877e0fca8a7c63901d145360908180a297091405086df0e3d45261ac83530cf1451e2538406878b0f143c14fa185da3e828a2c4a70809450e2ce8616a2831be4370513fa0d6091289ec4a707fd44ee01d80ed0dc944d607d81f5008244d289cc30d06ed44de23980a09f3704347cd513585721b92899c49b07fd44c619387530ef60eda897c5d5080d44b624d84c6a2571b447fd5129865e0da2893c7d90de61b443cc807700120fca84ac4ff048a42540b551258a1205c2891c4e5028544862e08406a23f41a403b511d8d861d4288dc04b204544661df83f4a22f0bb41d751019f5616ca1d4c37307511b9604f86e5056543fe35490fb8efe0ee2879c21b0fb143c617683b0a1bf1d743a850d58aca1fc2865c109035a43260249022a18f044426350c5824205ea85ec3d709d142e62148404a16b062c8134365881214e21aec35d0ce20d92826d04d07e9405e24b9016a063086c8184727811a1c9a858c05b216140ee02d903a8d671a7435950778d0641da396c2df0e593ec60328fb0a167123486f430185a20c0235cc05d0d71429e16c910085630244158507981f2432a836c489096d411e1699046a0bf024c85c505581264352824c2dd21913ffe02e906c9fcb123c8244fb78d3a41527b6c08d214d0eb634e83ac90573db45b04827842243fa412c06521e5208e03290f09043084485e481f842242ca40cc4872189205e04690c6901f1a8c82f48078d4641e2402c05104e51ffe34e8ffe8ff31a747f247f7883a3eda03bc05700ed01ce02b807280f3015c03c407580ae01d203dc05700f5183634f860c8c131a7c304460b8d3e182a303c69f0c0d153e350854e8a971a842a545478d42151a0e6c08f03990a3602d828c8147023405142b381220aca0e7c08f039d074e04781d287eb01741fa409f811a027a224c09308910fce02e83f287f301741fc43f780ba0fda0e8c08f03a10a4e02d8292851f016c147429180b60a420b8c05902e105ae02c816a82db01640b6416f80b205ba0b4c05902d1111e04984468143023405042b581220ad2225c09308951abe34e86ae86ef1a8c1bb454d8d4215322a4c6a10a910df6351837c86f71a8c1bd43798d460de2358c69d0d611ad634e86b48103018404047f5834643ea3f9c80f0ffd1f7640787dc8fe3207c40247a9903e1ea23a2c81f0e891c5e40f87168d7b201c35e47c3900e1f0a37cc8070df11f6640b90b48d6f205c35b479f902e1fc23c0c8170f3d1dfe3c0877e8ed71e043b5475b8f021d6a39bc7810e6d1c6e3c0871a8f9f1f643e747b98fb21ee23cec7d90f390f163fc83c48fdf1fe43f747e78ff21f9a3cdc7f90f351f7e3fc87de8d8720ac36147e990561fa23f1c82b0fc51dde3bb87f68faf1ddc3eb47c78eee1f1a3d9c7770f651e363bb878c8fab1f543fa47d38fe61f4a3e2c7f30f891c8e3f987228d77206435d478790321e1a354c8270d51207641286a8900b2074354480390461aa2400c8210d5119ae402866a8ff7200c3354783900219aa361c7fb0cd50f163c183c480331b0c00c46bf8d7e006235ec6bd00311aee35d80188d6f1adc00c50a981ea015c854511586ea086416c83a0a013016c8045027823e0164813510b841e442a889c101008e408a86cc49b21b1422e031908a9f1f01947c7445d8132117205ec095017902ee04a80ba8537018c14d445f8132117a231c09908c50a8e03182a2853f018c14f429d80c60a72150c06305411006032840082f301840bc418180c20602041c05f0105022602f80888173025405c40b7812a02da0bdc06102f5021602f80849ef3025c7bc41e5812e07920f1c09703c507a604b81e888070194201440580ca10127d3c3c71f4d3e5e0258f96a08b0434822507580c2011c83a5111832e0912887c183210944362cf83d0a15342a4039510b811e046c0f781cca21316a401b51078eae1d1e3fc87468dab1b54403874b208d441615290469ff703dc7fd417f80c205fa881c061044a06840bc50e780c208940d090e6a203024410c837522020732817c0470202017c81750a38432016c19a90a285ff0ed417f4fbd8f5612d22b8c5730ae23ef41d1440780ca101a880c7110569424e11485889f733ee42c44711a1261c423b9c7d50ee51e9e3bb87a69f8b012c7e2408180920202830c4bf08f11c2e40b870aa03303ec049901920c143fe08c818502d143f604b822f21d943ee0318225069a05e287cc22501d143de1318278a1eb05cc099473b8e760ad2377c05f00960212065c6ef0195418624290608373012c0dc50af80b642ba879c42d010943c6089849b01d143be2678f8aa1db044c875c49d01d11c9e39380a2a1cf439c0bc50e9834201840bd90e7803e41d2040c19b01014396074802b02f51bee3f986faa1c70adc17e4243876a090a870c09120c53fb63c786d08dd3032c7f686e8a1bf015c04986c1218543763868790a1b73f042f9430180ae0c0286cc063084a177420250d7a12a091a86ac3c3217140ee81d80caa0130b5c80450d38f5612da3d0c8190f41118604c8460a1a3015c06586e9102e1b4403b80072161433e18280e8a07b032c81e816a88cb026423250cd80c60b8c07450cb883212c2864c219011e)) (q (ReplayFast.packedGroup 6 0x352c0c38d88a5ef0a4c3828170a5eb062c7054f6981ba033c12a4e7d9cfa3d3c2e18f68a5e70edc978c77f10614bbe0ee8204a5db1d4c19452eb80ca018402f8d9f196a062c7034e33854a38ca974c06500be32d41528eaea5cf006c0138278a5cb10d404452e38dae1e5420983f3001201d21d0c21307414b8616891c0a5bf0b4485846b98d720a3a7f0c21704323f8296ec31d07054b6e11581a902f54b661df840d07e54b5e16f828ea23f447c3d752d5808e040404152d3804600a401780351eea13da968cfaf08014b3e2548400a59b177493152cb81aa034c32052c9821e094a963c2d501e241423d2c4490c5e1f543d252c58a8a074a961c091194542fe11082e1217d4b0610b811f02e14afe02c821f20fd4af61e78678a57706640bd52b98aaa3e4a95bc2d705254ad60968180a50b040404242f780ba170c049860504b60bdc1478743a50a1cc217bc2f705661d0c942c7770c5d0bde17b92850c5d4ace02885bc8c1f129430783cf08bd4ac640187ef0c0d439603090e4a55f197432f9276a55b115c23f52998b364a62955c59d0c254aa6228847ca54f02d416352a58c420bd416052a3872a0ee2950cee7197e103c778529f991639542078e56a53b393c72c86051cc54a6e4008fd1064d46168c28076a53317dc2dc4d118132025c2ae4d0da53234442348d0ca53311ac2378db28ff71fec3dc84e8a52f202c3a9907ca52b04f4194875b102a1a52949c095003a00b4948c27905914a3e04a82c6a51b16bc945c7df0ead4a26185813b06514a1e1858328a50b1f5483f520fa41e1aa2941cfa920f54a06405927f8ea641ea93ec5910b5d49ee26684eaa4e3026404b92709faf1a3c7eb52798996146c275527789d649d619487bb8eb61eea939c095012e081a938c4d30abd17362e686788d9b0cf43668696a4df1a8c3f847618ec220ba936c33d0d9b1b3440a526b807601d485288169a3307d40f78d18a4d3482427446c18d820fca933c2e324c5499604882cf20fd498e131829ca4c3170c1fb525f823e40f292ec093091e1f6292dc2dd0442414292cc6850d61495e0879255844e03a2929c10f24a308a4074524f9dc2106477d524d895210127b9c3b90ef61df43a9880d1ee5492e0258082905320a440452499ece39e42e18f4aa48f16442d9524588d611a467e51a9a3520fca921cd05031e33aa840d0810a9149063d38018867f04440818d0286730ce432f833e9aaf0b4416a8d56a47f1514223523d80a2056291dc5e7054548e685b84b2a2470114891523785d20a6a37bc41b09ca1bdc03a52358232047c67646f78dee050a919c12f1efd48c635d86d2a07b016481e522f857248b612d909ea45716943488678a45302b4163522781ce035414e8021010948961158129030148462509210a07f084481f816ea4470e2c1c05221875e0dfc8b1521f9fa21df290ec31d0701486e05a820aa4333dec35752178b1e16ba0aec12303c5055e0ae801f02ad48568fc84f2a427134c2795211878e1002907c71b03f5483633385b2a4170c2c3ad8326a4131ee440e520789a613d28e2c619238911d62b483df08e9153e2b9854ea40b0e3c1bd52038b3a48062fd85b8a3ff02d40ee8208a3fb134c27c46098c3a206c3f48608a3f70c2c1ca833c8c17200c3f7860aa3f319cc2dc51f783ba47d622b855ea3e71da48f8cfd120f947be28c8ff8a3db167430851eb87160e0a8f4c4570ab1479e0ee855aa3cb0c2419451e38cfa1a528f0c7870f59477e4058694a3bb054427c51db8b42167c01b51d989a61562867c303219d470e2b191c2a3af42341dc51d5828207ea8e9c7ef100547461c583b8a39f06dc10251cd8d52196434a51cb861a0df28e2c09301224712843d0870d2947263e691c7901a1a528e2c5910c15470e266854ca383016c3cb8793201a46fe828800f051d46f604984910fb146ee04a810301d146e600f82728f07171c3f3878287470dd41d151b787ea3fb403b51b58452044487551b380b214247f28fb502e146c6020805901de46c441386ff0db946c60fa809e87430b4c1da83a0a35f168c30851ad85a60ed483f877307411c9e078846f00861c9a8d5c03f081e0fd48d4cfed00e9469e75e8ec508363ae275ec40f082a3af28d2c0470171468e115812903c546862a98f78a33f0b94183427b8cf2099c01b859f04f542a61da82132151467610e833502d1466e15282d704b63fec36890250e72402415a8335101d4666091822303fa078a372c2d704b61b928cbc0f3008611cc051519583c6079c0988558a327012c21a80848f8f084408c850102d614b43e38708a323080c128518f886202228c6c23102f544262d591089eab14f42c14f3b893a162279ccf3b0912124c79c4f3b9eaa121c79d45df8bbe179433c518b8b8210128c4c34506a20f2e1e583c90cf1408604882d920411cee04882d906ea1cea8c3d04b05694616809828ea307126c200518188460ffa8bfc7f30f9a151a8becfc704f145ee2158082a2f312243ec517780c208c4074517580761064239807522e742940505171883a01d48b7c6db0f6612da8b6c23302f145ae23984b2a2d318e430a5071834e41c48b3c01f204545962ce85b8a2c745641d750f985ce0c1a851c06121f11cf639e87032145458616d9050a2bf0c1c07384c6a2bb0dd416c870b0e72) (q (ReplayFast.packedGroup 6 0x1a543ce841e90671474479436580be019420492ff0a72334a12fc40900ca017c12f8833106e0d946af8c51263a317a628c40918a2018c02f8c970c920194031805f0bda33a42e188e498a3018402f8e1b263a314462a850918ae060c29c4d5f86ca20dc02f8d558c9e32f21b2c83700ca017c1b28cb51a8b32cc2058cb686cb20dc1b24c8180ca017c63dcc7b1902102c63e4c6f80ca017c66b8ccd0816337a1b2cc6f06ca20ca655c40b1925312e625840b188d31b6652840b195531a6030805f18d2102c6364c6f80be4c446304837906610240328063106e31bc72b931d1aa931be41b8833081231bc6a280651c364c746a64d45906e20cc0328d5f1ed2381a637d34508124b8401f88371066097c0328055047203d410a8c6f267a4ba4975864500e63bc4368849705be20d43ec4c6f842a03d407080cf098e01940308055263a35146b9818b18de19143298d751ab2125c15280730da249743ec8d6d011a4d029a2d2e1083220dc41980651dd24d146b752e7866a207a970c065106e3b6c4198d6506cb06dc1b24d6b8b3616e241bc83703064b9a41bc413081e097c249806500c6017c02a934d043e142441b933b267a3954322865325423ab42e180f7054a4b846c848379066103c2098837036e35aa41bc25f081e104c9a68509106d35ae6b4864f1ad54d360308db31b6b193c6da534b8ca63ab2973c36510653b2e0c1832f06d5386e0de853898df018c0328d5505a20b7c6ac86471ae931963ad832c98c7318c65a841b1db5318e20a840d1965215634086948d970f5c36584e89067097c9738c6510662154637935110ab019402f80612696334a419c06500c220cc6318e1b083a36dc76184ff10a9386e0328dc19e821064790483380c6018420a84131cea37047658e1b10653196973825f18ca4d3273cc6971b2f3fc41944c658c9e3192419c49300aa087c28488331b2303dc15282d10fb240f4368800500e53196632806300c236447678e79269e37126c8c065266d3196467841500ca018c03084ff1b2e31946c8534f8a1221561528854a69b097c9a6934f26a313f4467534f80ca018402f934aa69b017c3278ce2a69731ac27f88cea5cf019402f86550ca24b9c62c8cd6a5cf017c7de92e70822337a99bcf2508363d2a992c40f082a3cd27dec4151f7931be030805f18de4c8e28488cea5cf017c6714fbd88263d72762c25b21613af616b90369c330cbc1d848299052420a6cfccd7081a3332653c40d194d360e3ec8fbc9aaf077496e483b8ac649ea2f8ce170826386212fc25f0be2367c47245f18be2097c6ab8d831076017c75e85f525ce321275ecd5708124c742f84d839076102402f931d197920ee03284131b0620ec99e4d83881e104c032806310b201c441c81b72676395432993369aaf097c6ab84151b05355e07080dd00be355c757c58919c1367e1f788ce9b07103c20980631e6a3cac735865318ca3af212fc8f300ca018c02f825f118e148c9918cd31ce23c8420c8f411e96194c6328ec484bf4d2c2f893250a2a23cc032806300c2097c0db81b1261e4cec99e8e571b3e381c46786530d023abc34a8d83103d4d2e2f893250812019402f931d19694c9607080dd00ca355c7a4932509e54c2632f83289aaf355c4794d8390161d4c9434d578a3a233a631c06500c639c49848e6e98b33d1420e8f4a8be317c46c18c590c9e318a632c2a510b1318e20784131ad1097e41c807110b1097612f825d0d85316602f930318c5315e030805f18a208440318c5700ca317c02a86530c8a31646328d5701f612542e1934907f2004400a903ca6931e543c98fb320a200340b553478b2218642d75345836e0dc23cec79d10254d0e3d08728a6030b743974e1b80c2370406e80cf0306062c12a8e24907b1054980483b80c601942f6862500c206dc41e840f1b6a39b4797864d267e3afc41d8e1a907b018c03285ed0c4a01847a28e731b72193499f8ec71c4220ee07b82a505a2062c108872f10760eb441e530181c24c047b14d83a606360a8a0c753065917c607080dd00ca45022f6c5f10cda17b29a0c47719fd4cfe06e80cf26413da60d88f68a67b3b942078eeea6773ba499cc40f1dbd4cde1528eaca5c34b8400883f8a5d301940318e5725d2194c77753358286137c29951418b1235c26e9c1f52281345e68b8dd303e6347268bc1f503de345a999c06500c2362c0c38d4ca66319f4357532f88ae1842996c33505ba40fa995c05f00ca4c0c66a53298aaa161a993c0b509014c962698582a64710242995321837a095298fc38f1fe54c760db8538a52f0f0c223525f842e497a639c80b18a71d4c1934c45a52e1a6a621cc4318aa31040f88c529887310c62281f318e5310e0fa81ef1885362606e80cf030609546c45141814245040a1531ba61e32d298cc017000e46da98bc03f00ea0f8c3c386d2a62b132c7f5531180ca4c44989c41308323592988c06500be317662f840b18b93626030805f1b114c3e20984191db54c362098ce6a61704f42775131861644c28d5c3bf23554c26032806300be104420e8c8ea60f229428b88cea60b4a2c193530381c24c0606e8588a5ff20e4467851f11494bf63c383e0a5f721b4472828710b136266a08d8918b6018402f92f9830a319a6c4c0611a82017c63c4d419b12062c0c88d409b13) (ReplayFast.packedGroup 6 0x313a144c0e1019e131c23b805f1186038406784c708ce0844031805f00aa07d40778289187a325c64482d50c8a3262624c0190b3220cc41c84d110ba0a040de818304be0464031805f00aa312463f8c91198a32a410883bf008a03ec16883ed18ae3282636c21101f640f2635c2730b79312600c82810b3220cc41c84d110ba06f40c18c4904bd317e23f84c69893046402f8c4b0422317c62480fb0c9e32ba62fc64f00c6017c65782d1192d312e02f864f1905312620480e1019e131c23383c3091a037402f8055207a0fb428487a1088e14f42c1864f19cd1346624809300be134423b864f19b13126046805f1187193c6264839803220cc02f885d18da166414081bd1902060c12f88c310720b4407d805f2586017c6638045077e084441c811900aa0fb462b8ca287db1c041f686ea91870064419883900be217463682d10b320a040de8c8101f608440c1825f019e015400d840b090e230c12281ed193a02440fa8d831896119c05c48c38422046402f80551186024464e4c3d82321f6437a933491871c8438e87030fb20fb61f6816a90bb20cc32a865118dd216e7da83f89073018c02f8cab191920ce41c8019081e166414081bd00c637dc419865510720064207825f0b320a040de8183023237fc7fd82a50da21bfc42d8445233a20a442e483990660064207825f0306015446188390caa193c75f48c39066006420780630c9e39b2419c0190826103c12f8599050206f40c18063106639a4207841300aa20e446186511d75230e209883d881e3cba41cc21101ea04647fd82a505a21b4483486ff204a20841f783ed237d20ce20780650be1137626e86788b3320cc3278019264620f42cc4833803216642098415081e3caa2ccc59900321404467459980be03740708eaf26460062140c28104be04d46c442818032017c14085991a891af62058cb28b33017c1408d548513010404681190422314407786e10dba1c0c35e87d9051205a2268c40901c2033c26342818032104c032933b04be0a0400c840f00ca018c99e8e551ff64d2a140c06505024cf2222c21f078b14240b542818032103c0318e5508263b7c368902500ca017c322865325423ab42e182d5054a40dc741401980ca0064140930f267a193c7744333843e05a2140c28100320194199933f266d0cce1408019081201943278e1b06650cde79284191e890cce6e0841d08363c7a140c06505020ccc70080650ca23882199c25f00ca0a040318df9026a006499980dd004a3fec16886d10e720ccc0f683371a3a345c0f18dfb06e648ba19bc25f00320a04032833303da04d499980631bf23fec36c874f05a20a9407b80cf0036438c05b433380ca01846c58119026a4ccc0318df91ff61b4c807803d00aa050c70b83d318ae37ea140c01900ca01844618281066e0ccc1088db7083236ba199c01904be0644204806500c601841e28e6f1b6e3b0c08c8ffb0da21bfc410883306663d021e2c01904be064407a806500c61064122872120d20f147fd8e66878b019475c433790720064140825f032203d402a83370422091439087032252209a19bc06500c219446dc43338232064401e86d3201e4cd2140c8c30032097c0c880cf00ca006c0f681f503de0a046998def016e0adc19990531c850cce01280dd03c60dcc03280631cde3b0c62f8ffb0da21ce49168e98850300640328061083236bc00c841900ca018c733821104be04640f68019083231240f781f5032203d401e806500aa0a0461e8d370ca2349c62f8ffb103e1b44369833706661bfc4108d230122466c62b87d909a211142cc83c48503006412f8281083201943288f248503009406e81e306e6019462f8c7d18d631dc14084851e7931f662f80dd004a07940f18373083201942aa8f23091220d41404c7798be037401281e306e601946358281091612143218f3e98d702440498e9698bf019416882d71cfd0a06067801b016e0adc1088119032203d401e806500aa1f6437590390da2412c0398ffb0502427c73f4c4983de01946f64c39871e20a241cc01904be064409a806100be070441c48c39186084403080650c9e36e2461c01904be102407080cf098e230c61c846700ca193c32a8191007a34dc7638c51214a3fea61cc0e1019e1024263847700ca193c32a86491ea60b7c0c880f500ca015479e8ec7237a44aa461c06500c6193c739401980be01940308c6b04be32d400c88c318fa084408c818502d61c0c3908701081230e466880fd048a07b40fa8c4900be0194067801b016e0adc64f80fd00be01940308c6b042204640c2816b0e061c84380904b00c6323c06e802505ae096c84f8373048a078c0f78c769873017c0328c7d01c2033c2638c3908ce1b7c02f806500c231ac08c8063191e01546288c49198611dc62f8cce98a307d46284c5f8782327c62bc09104b61aea62ac04118a303bc05048c380ca017c461933f19a5230e2049307026a145427d88c298730114661483783ea452a3cec04101de374a00cc0190c9e017c0328cd68a1716e4282c67309f10d9632785b88033017c0328cd104be32d41b2806118d620cc66981bd18fa4cac24485050a1603f410881830232018c6478c3911e61e740228c6f0d2a202412e883500aa006446f85f511ca4bec42c832f050a40e200cc3d907aa12d43d980188f3b)))) (q (q (ReplayFast.packedGroup 6 0x77c0e490cf058e026c9ba93771332307c38c8c1ca6ef1a7c2c886191f573eac2d75375985226746138719a3aa1c648415373861631ca9b8d0cf006e4dbe05982c6a5631a7c2c8861925614db6867922901d14dae24c84f309aa134c2325369826a13e29b3c23f12714d9627c814d097e14e29b1d2610d294d8604c935f9eea13ca9aec149006d3d463138f50a6b715cc2a353598d0e15cc3595357804602cc9aac465097612029a9c0e507614d069a08b8a9fab3f542a653518446094c0f280d5006611928e4cc2717de301461486812392153a9a7c01f00464d360f280e508c9471e3b4867d238d4d2e28a84f2a68b4cec09184f8a68314745f748ad803222b299fc01911494cf600c88aa911f006444748a9803222a299dc4f309f214c40a95311845a0eba014c02926214cde11c83b8a66b4ccc98ec4cd26394cce28c8beaa65719a419353258d120e543585323849203a298ec69510161ed43e584eb23864c6609a81c904114c460708464a5ff02d49938c8f09324bfa984c3cf08c94b1e34f85930cfe1ff4963513982824c1a7edcfdb22713f4e1c790831fa644e2983d07d1fe2420a97fc465079e16e2895d12b105d4bae2918b8aa5d314645f752e5845604a40f250558d2a202c3a987b520a94b8e639869aa5c307941c152db8d3a429296bc51913254b1e4058696a58b19f469b87eca5871fc4400880b1fa24c2434b52bb83920e0a95bc1410659482690484ec9ea315cc1f78f50a5431fb47e8832ca50b189c95051a5a34a2f62930d1411015497631383aca48f469492383ad24b720a431392579806493e2b98beca48f2e346038bf11846145c2b986271ec946966048c2b17e646944d0523b8716466a917c97712f248ec4b9519b97aa466c6028c27245e2fba91dc6270ffd48be2b98828a3373054266919aa34b13348d2522d81fe1ba290bc6550901483e2dc8c8f8c9e1202633c1c118ce323c498893f120a47be26591a4a3c3493c65c51cb804609e238ac71523aa266238ac7150f9246fe8e18c00994332840e251bd87de1712306c5930c4e18328d9c3db1f95204e3dc881323c5466e4d68141233546960a09174a3431a64274519b97fa30dc8bac68123dd452e4cc8beb1566452c60e514d97aa2fbc4ce8c27156e452e28c830b0282365c7bb513784e216f289ac4bf0bf610ea895c80d2105444611180e8a1c7166c2fa85b8a16712fc24050a990023f4494350a58fe2427e405908298cf319c48f8517126140fe02c903ea12b0e3c40750778cfa3e12450c019114141c6091815aa0db2c4c3138b18a0bf237c475884b118e186434f90368c171a7c30c860aa0ab13ac823c66906511c6640687188c17164430550378282483a810c69d0cfa421a7ffc22304a51e9624887a485ef0b3c17b4ffb846606023e3c1930f8d3f9610a90949f7b0864810473b84321cea7bec6a320ed3db607c92e29ed302349634ef980b6496a778c0f522213b1e10f91b287470b641d14ec3859e44d275fc0f921650c0607b830099231a046484337895e0cda75dd325266d3abe10d92c49d3312549304e9781e644da745c2e524ad153e267854e9cff03cc8ba42b185b20ac2739c0fd20d939b607d90469c87124482f4e21891a4152703c2db1ffd380602e8fe49bff00ec7b64ccf84d2333a63bc48518ed31be1178c6e87db08bc1f64c51808231426fdc225257537e630c92469bef04a496d4def85d648ea6f6c3950ff1374e11a90f09b83042c838482780b2209a412c10b1049205e0768816989b17446264db9808e4a126dbc22f2341357e6af80b89b6b47f42304db38b861ae26d7c1dd0ab9362e0ee8d898ab635ce33b83869adb023c04891ca9abf008c02691fd08c5355634e88029a8b04d41964d37901a1a5a693c1dd18fd348e3e4854c9a3b098c14d4d178fba16ba674c621242d339e17182a099b300c400f8278999f0d0c14f4cc584c60a7a65ac59d0b7532be07b86b8995719dc1b14ca9a02a01d2651c191007a42a2650c17f229a071a35cd3190d71327e25582350b0d327612d92b6993301440ad4c979df23c1c3028e8a992314642658510991f350465c4c898d161a043438c3498cf35046338d41031a31e219bc413066d3166348859b0bd11fde62c8cdf0fee338a62ccfbd18b1320e02384332509320608091a498ff134c2ad415d845e057263ec5a7006d0a0633e828098ef0f04234844698e317549674c6f89464ca2634c5a908aa184262bc10f04a90d5604c806106b60d541358679079e00da62acb450a322d82627c23107613136336867304d6312e171829c9893105c23980f3090e0efc62492d90f261ebc2584c49882e11cc02180f30a360f848f084b0987b146c2908bd69187042c972485d80460ffa41cc61f1f09097e2e192d68033097c00c885d081e01846da883890bb097c00c883900be01843278c7090730184634840f082636ca41bc40b19b920ce0ff80b88b33158c26684e885033df4357425f8502097c1b844d18d921a6a1f6c55503c90a2602080ef106d097e4198599050206f40c1825f0232006420480e1019e018c02f805510ba20e42688c4918960844263846708ee0a246468ca5188e0b4407d81f518aa1b7c1f642898812038406784c708ee119c108811900be01541df804505120324060849507da1b7c6288c4d0c8a) (ReplayFast.packedGroup 6 0x17ec6c485b903ba19d41c350378d220d8a521c1410e2a40dc273856b1486297c34e843f184e187435488030eb61fbc943860715722a3c6114a439852290c53050378282026438a85b3248e139c0f68d890ad64abc7d4c5190a462e026c4c4bf0bf612042dc86c50cea44d403288aa97bb12fc2fd84810d8a10f25cdc6750b712a3e2cd8691063a0e1c2ab8678915717ec24085b90b7e19cc336804f04f50936087830701c60932273c4e71156362c4cf44e18b221a7c185868918aa1d5c3a887df0d8613846fc44e79156139c6c5899c93474dcc7bb44e79156268c6c593790c321a7c36389a10cfa1a5440587db0ea637e4273832c9347362c4cc48ab8e2a22ac4d181410ad630b45358621272a30da4d1c1410ad64152455c5b3134622ac60e869f0ad6186440087dd1fa205046c481c9206e37e4195809b07b60c2c24084bf151d22ae2278099183a1a7c2b5861910021f7418e8d8923920e040e483a5206e37e404d83db090212fc26188ab01d1290e34f856b0c3a4e22520c1c923d5269e30c92c2934b1a7c0a0856b15662964943861d1f51268e4d1856b02821a7c30c8c64934705042b59333255d26163469088918f19fc34b45b39b1616cc463898b0b664e44463cd8b271916ce38a85b3118e290c5cd8be10c464b6c5ef48c78b66466c38a843f0d3e231c425845f093212948008bd9130a264630e88030fde181c5e949858d3e28bc4d28a40918f16cc38a88c69307013c05e48c7918e25469bb8bda918f2544463869f214925469bb8bdc8ccb0bc432b45b39b16466c38a938b130626144d689510c461a742d989a31096117c24c84a52002269c4d5867f13564b5c84345b38c460f7c4d5869d103a20043dc87dd0b66199496b84e893071c546c5938b2336260c425845f093212948008990934b186c9cd49918d3e10fc4a7861d10061fbc4d086071335260e6c5938b13061a7c4c3939f1349260e6c5869f2702260c9cf89910d8d260e34f938110021f74354875b13060cb436393a189ca37e29cfc61b27054e2e38a938b18521a7452e8d8917620724311809d206d4af61e692bca72b1a74632538ba3361c549c5884b272a117a9cec61d2737200c3f78606a72b126425290010d3e4e5430e88030fde4e6c04e9037039236229cdc43f176a181c5d750018bea49742f6865718b240029cac69f1466186c9c4538b8e2a4e2c463c619118d212e01a80231095181e2c986270c0d482e1c58384946b482c35448c78c3a186c51a484b879e31aa38ad395089e114c38a92470d4e36240ef81dd109602645ec88c717aa2f5c33e871927322f42425c6a70ad60264425899d133e268438c867d13324e662c88f84a72f013c05c53959b161c549c9d38d13164e462b68b96a71b15a42b58980a2eb4e3c1d84c5586160c9a38acc5517aa1c5462a8bd70d3e2e5c30d90a98fe2202c8418bd898ab362c62a899d184e050482ad2e9255d315638a8d8b18aa1a7c4cf89a1130219f430d9379210d2ce630d86191671315682a8b6102824abc62a8b48a0ab1a7c38a814120aa2ecc30d8c6598ca1aa282ac1410d3e45d433e90550a324e345cf8aa50c3642a29c6c69f063a0e1c1c08b9f03920e2c30d9037271a3e328bac1410d3e2ed430d86a90eb60ca4334917517e54e3e06980e70606117c163802301714e3604d82f1058d4e2e34f93898d52050463253878c3618645d653858c3618645db538390060f7c3ef8df8a703186c30c8982a6fb14cc72e535182824abe9579362a69f02642fd85b90b7e0f3c1388036a50b19442df525d8b3617d42dd524789b607842ad49918a32264291dc49908bd411e82384eca34b0c74915519b878e128422f4c678cee0e0a38acd8b004f1c540138c67071648ec0728465079e16e42fa86430bf614cc8cd9247234948ee633838b0e2a4dd4013802924762f548d2928501321294176936ca34b17d48d28bd324ba2f5a91dc0270e2a4dd4633802901324d3c1d2936d094a48ec942c657229a120291dc09900524db4252838b0bea17ec942923aa69f0e2c87883b10606195c2fa85fb23364a162999246a2b3305c60792851709453632890530b7d319e38a9375004e3f041c083850cea0c74192934f03ca4d44838822b090216e42fa86430bf60da46dc853318ce2f545ec8b7b250a2f4a8a5c1e522b13ede30c87f08e2b009c7db91c90e2a2f5434f8bcd17a22f5c5ec8a9f178a164430c867d0616133c7c347159f6e009c9ba84810136472421f914d0d3e1c541168387061246949be84cd2296164430c8f8726ff19f43448ab8a6fb265c5f291ef180d4dee111822707091c561c281c90d3e4df48d287150cfa1864843903726f314644c7514da29a472618e83a707013ede0138fb7070a0e1c191831d0762039c181846523960b127dbc02703924d3c0f2832507020e2c8e48bd5179a2f445eb8bd9178a18642b98fb6a39300c421f91c90d3e4dec9bc82f104f20b2404d8f8d0c321c529bec69f183a267c30c9036a6f72d3c5a48b5b16c615cc343937aa39347249748c26a6f71864359537999b20b12948c38120bf08b40f240278132114c2278d8903c2077c013871900be019489a933e8e33433c9b8826f0589009e0138bd526ee2f42013cd8903921c64013809b20bd009e00d802725214dd623b8655058d1c6604c844f1b12)) (q (ReplayFast.packedGroup 6 0x11941e78364804f139c09c89e71ee2438c5eb90d5027210fc01386a7249e2f4a013c69f027210fc01389911479435609c8bd89ee33dc45eb509d8c3626927b8c69f17b2420c4058b970c3643545e64c3387620e024f3c13913ce2f5c2c8861920ee2f62610c39522612f9e04c80e701ca113401b83b117270c941c049e782722f424d2c6072016452a4aac4cb17cd23a62b589548d970a6c2f941398272269427386cb1f822e4c425846308ca12ec2528483241230a44ce8c05184e400421f867d14ba30845af88e90cae0bc44f386950a2a10dc97549e7887e202c40a87cb0efe470c1db81c9241523a6474867d0bf6420c4f392eb1016204440a82f5213a4c743a287cb0e6a1dfc1dd83b705560a0c04d91c301ea1cec15d4b93a412306c614869d184e297433e92750c421aa440190870eb61f7c272920d064d29463ad8f708d97139c09c920900523f04528802708c2118c24c84a5006a00cc800934f172630142668c2717622e2c97586cb21052e4e9048c15186e2f046198b93099a4bac3658ff494a3139c09c9209134a306c528899d23a24b1632a9326a413158c6024a51a72230a49048c2692ab158c4cb47f38c3618645dc4139934a139c09c87f31f82212c23284a508c612ec800843f12aa294435385631806301c927d2c50c0d294621f869f26e610fc34f8a51099a4e3430e8803103a1fbc3e78607249e151a9c6c67d14b6427c2c984cd0d3e1f2c3fe91bd2385294634f8a4f273a300a4fdc67d142e2944313869510123dec99286b113f64b5e1c5921c92ab212c2328fc1094a118c25d900101ca039c34f843f271625545378c170c3a20743e7938c92ab4e2c7e089550a2a148c5c785fb086d255621f92d712aa1a7c843881d0cfe1a0c3e78ac12746470a4aac43f0c3a29a451089550cfe4abc34a813510161f2c8e181c9070a08141c582391ee54b5e34f8a5718222a3e30e867f210d1fce09c869f09ce3f0421f87f3151e301c2b1802708c22ecc24c84a50c36400496b514b8c4e1a143574a8f934a139c547856327224bfc4cb4a8f89ce00a47e0802708c2118c24c84a5006a00cc800934f22962a3c30d8fa920412a3e2668baf0c4e2a3c963514b974e186c96d4a8f875a0c2491147f3827230ac273938b004e118c0148033006a4d3c34f8bb5171e186c29186c6804f009c27392fe8d57151c305c57317d507361c5939f0fe504e654789a509ce10fc09c860b099a158c34f81cd183a18642c892b110361f242a391c30d5607248a541cd8ac61a7c0e68a590c3a4ccc810460b8c161a9c60389531801182e3058c31a6ee3072305c69f1802073630c89a7100240843ee93a0827310fc604938b0d3e04e461886191002206c7e887c918aa470c9d18ac6827313349c5869f06e6307c30c92b10c16269c400881b05b604e440687c90a8e470c24b821b039a1c4c3ea88c70c654e8e0e49156a297452c7c3538da386072499ad163070947469538026951f1a7c4d284e7087e4e345479335133e2d8460e8c070c32158c26692b110364a9c3e482f123a2151a99ac4e70cfa4cd435385632732300299ac4e7087e009c05a93770cfa4cd4600539f86120e02547d39f270a30745478bb2a73f4e449c392daa73712fc99353958c324e629c8c5630ad22e9a9c6c4e727064e2e2b18c08a7074ddc60f4bdd8a322fca5c4c13d255d269627389a517124e0c4258463184e05042b581ed255e14545ee92eaa70726942738b890ad605049c18c1b24eb1a7493a8a5ca70730546178a6d0d4249d63108c64971326942b581ed09ce00a40138463006a00cc5c4934f184e4bac9a84b89934a309c27389a50ad607b40138b89183648265d8861f25b52e262b58c15185e2f0435084cd0282187c1ef9208934b15ac0f69275004e1a7c2738fc1087e26945c4884b08ca12ec2529001270330ac9b9ca5f0c3a4b5e40d87e91a8f181c6114b89934a139c21f81410d3e15ac60e86191002206c7e887c906560c241c381c92386301a4d2c56b03da49d4013814109ce10fc4d38b89094a119442589a49713139c7e0856b028249d40f68027134e1a7c21f92d71096119407380e5097640049b98d470c3a206c81087e90a2a148c3038bdd1711351e0f681411f82296c3138fef064a0e1c09181291aea36146a3850914914dce34f856b03da298430e881b0f923fbc19283870392470c60449a78d3e269a96bc43f134946fe18e8387239207924d2c69f0ad6269418e8a590c3a206c3e48387039246fa93ac4e723d7118c019846101ca039c0f68feea3a31ab47c651bd8392452e18483869fdf07948a583849b1333fc2848d0689df49d42774a8f8ad2290e34f938292a30fbc28e89510d291f8e3f1880892a320443f385c48fd708e48e8471586161a3436145b38b26189c8de44e792a2139c5ec8bd70e2a28f45ea80990e2a16cc9238d890c3a1fac5bd851d178926a61c58fee8fd719f421f869510161d4c3f58c550c0e2a7c5478bd292a31c542738bd913522f5451e895113571a7430e90a493531a9c5ea8bd117ae254e2c8907689cf1c542d984e71b1602649238d89148610fc4d089530d4e25f44cf899d0a4619f434a880b0fd6181c871899a92a7254c8f5852312f9254e34e843f1356254c30e88030fde181c87189a8a3d719f434e908720ab253c30e899c9b13) (q (ReplayFast.packedGroup 6 0x3f5624c936b08ca0f349b24c1180520d944258c110902119418e80b117cd30461b2884b090211941c380b103b23eba5acc0e726a5073600d81cd08c60f3401180350052009c5ac93610a2a13e409a86190d3e4a347fa8c0d976a15946044b59803607345ac802697d32cdc2b28b4e96b3118c1e684f9026a00d4014802326c2145434f8b59251a186c7fa8bb496b30f3427c8135271a2d4e5d68565180127ee231803308c203940738fee839b254c0e649e18cfa27824a9c61912a6225a4f0c68117d1225e9ca868117e51aae33b84d723a2417c1c341cd804e3fc400d81cd0d5625c444b8b5b087e0d94871848113c227ec33e8c1093f71a7c50b939d16a527865ac8b6b0cfe3042355c01b1fe2073421f8c0d0d564d5c05a92ff254e0b2417882791f8e0c8c0e4838107160edc3bd87530f960c9c334854d18011aae00d8ff1181a073401389e113f610fc34f8c0114b2187440d928d0f921aaa4fdc67d0d3e10fc1b290e3090230449c78677070e080427d90890a2a18744fd49e1983e10fc1b290e313c2120498e8c11a71e132433b838703923f5434b4c0d804e00a404c899913420d94950848126ae4534162826f21063dd49b94897a5fe2d6a0e6c027039a225c9ba9326912f1a9c21f8999132e2684871899b134a15cc4c741cda0ee225c353869f087e2d6c5b18b4f21c619f45ae85930c0e26944f387ed0a7e073252bc5a70d2217ca4f0cc0d14ae0d948718481182219fc9c7867707020e2c9a689e08be70a5c2f94897912e4e02976c69509f2202c09a92eca7031a9c21f8481270219f49c7867707020e1c1c581c90402279c27d85150d2a202c40487cb1ef63f7c9cc90e31806153c5f6538f89e613e428a813504021a541c3880b06124bb29c0ca61183e438c612867f271e19dc1c0838b13d64d3617a86c8912f12649b5836508ca145460f83cd2702469444b5077a54226627f8cff1003641dc9bb51eb8c3242928e8c67709aa135c9a68388a0ef164430c856720ee30227f8c01b23d6009c21f91d1273e4dd47f88c1f1802427c3e583290d57132435551bd99b23fba194c7530e2e120427c809b026a0ca48de81faa70330649c088091ef64e648a553a18cea0e027f8d37526ae07b4014809921c612048a682c504de3dd427984f90a2a04d47f88ff58cfa4d8a7f8c515184a0cb47f88ff4a73f10fc353856718123004871924f18054e064638c18a3a307b49c092a1183e474496d53998c1630029c0c1ed0ace3004950c3651096120423280e701aa039405b801f1fdd474e4008d479fa21b2e9b4832a8037009c693801b27321b2c86a90e3087e1c6634f8bb30c36351a365c02709a6349c2ad86cb089e114c9cc801b248e02648e9933d0e31474e950843f21c61a7c9c04d47a3a6351a950c4d309f21a9c09a90e3087e4a846a353998036009c269938f89f204d42798515271b438c8a0880b0d2a4dc633e931c8e33077c38c531d8cfe3092906d34b0d292ef633e867f1779006e013920d0036349c4cf401b804e006c906931d183a297c5b093710ef64e3484d89e8a71b07dc0fc832d0eae1d1c95289e8a63b009c98e861909a61a7c9b6c801268b3f449b6531d983a48369a2920d263a009a9c1c51d14914dc62699370a68b009c693920d09a6156c9a286cb170e4e0c28e8beaa707134c60f867d0d2a4dce40593718ea64db69b4832ca68b49d498ec5910d4e484c28a92b19f0a197c971520d8036009c269869f241a4a36400880d26961a6a906c61923a3187452c51758a2a484a365d345097e13e402684808037009c00d86cb0d4e134c60e859109f204d4946832c8d9730c400dc6cb004e134c2ad92471a4e4744353844f08a6077c269809922ea164400d90cf26e20b14133867b1f09006e00d9345267d45d6227845303be134c8ba51d18d964744013520b863a0e941c051d1889e114c269855b03be491c9c191750c324d2c81051758132237c9b8936d06460e0427983a50a2a225e4d18ab28d97009c9238d270d96225c86ac99f0ada2eca44bd385112e1a7c7bbca351571357e35683b8912f1a7c9c2881b0fd210fc44b8d479a8e30aa44bc31d09a61a448d2867908be169c06a90d51f5d1b2e01388970d952d9629884f48d97009c69386cb0d4e36d433e931c8fe7129432b46cb804e134c2ad81df1a4e1a7c36587f30c32408440085151fa245d49038381026a47923f9c69f270e2acc8108801061614547e88329026a481a365d19b004e134c2ad81df1a4e1a7c21f87f310023f444068b652562231c312938f22ea0e04338867506461b2c6124b65957e4a1c9058f76912f349c6af889716732cdc2b68970912f10fc6938d5f241a0c7492384d30132225c44892b10c4e47445ae489796720c74269869f013210fc44b881b0fd2181c8e88b64a41b2d044bc8b670ada4dda6afcd271abe19f490686a7263b4e6493a52eb939e15b44a15275975a15b44cc520d8cfa134c34f93872696421a905c1350a2a13d26afcd5f1b6b2ed42b689a09abf1fcc18e869f10021fc47e8877b07020e2c1db82f1058e357c19680d5026a36d28e8c691234a19e422f85a701aa00dc86acd5f0592402e2698a4180a213e209cca411fe5009e09c802717a93dc617a8f8c93cf189c303900b24b126465e6856713151b26364869689cf18744d243658932) (ReplayFast.packedGroup 6 0x150492753e3a01e1e429f0c7c90a914f6e9cf855ea39f06f48e747198ae62e7a013c02727b61c629efc7f1105a1aba9eec69d0d3e30da9edc1dd1b160e1c33b855f10964f66251845ea7af0f5c7e553d58a4e2e2235bc6b70f0a0f8a9e9c30b06794f467a8902115754f3e28c8b9ea4d34e4493453cd840a082408180baa4d32e5c2b28bcc8cbb19749344c158d3e30528e6d1cd0eb64dcc19353cba5b64f269e4861b0c3a28ca9e4cbb10c4629729e3cb970c362f528d0c6690cbe4682550c6830cfe2a829e2c5a104e54f0e0288208a78314945c653bf86460e029dec30b0d060cea9ddc563180d4ee617a83b6a76f301c9dac4cd17ad4ece54f852315154ec62b18b4e804f009c6c581dd23be4ebe9d58588a75b2e346158c2717e2308c1f786271e994eae24e844f08f14ea69c683809f534eac7d493a8a7572f145eb851d16f54ea65c6851717e14d866d08e5d19723ac470492e71da54bfe77f8f011b423bac72e8eb11d0e3bd410f82f6804f4d842c092ff004e41829d3c67d0d0619fc56052ff8b024bfa9d2c17b06b931ae01a80230b3e31aa97fd361004e4bfc23f53a3945a13ca9cfc4a30b114e769ba8383044e08129ccc097070949ce06680d704aa49ca9cac1d9070d4e3e9c785210a522e029c7c91f0a3a24c29c6c323064a00da9c2c097012a08229c0c6950d061a045415375840a08240818254a39b20548e653738cc6197c8435355a6aa11fa9b4c6810d062a929b2c143202209129b0c71926b7134c69381dd26af157c25191df0b114d4e9a9861b0c3a28e29a9ca6d0c462f029a7c627244649625dfcbbf0c36187451b4bbf94d6188c5df534d829a4d2e29884fa9a633bdc771846f1a6134de26486690d95269622189a4981b1a0428e90868e331c646158c2914c2187434f92a12696438c6068c25100219fc69b52f3a5e61ac2852c68717e123be2b993308e331c646028c070cfa2d3c8718697180620243138f7b24b24c941c5921d15591c66950934b0d3a23bc38c8a3314be186c2b290a48e33187438c8443269a2eca2a0d08325b61504404534d8cfa110c34e90e3175e1a5c40588090fe215067bd854122951c669a68d2321c61c629a6d0e30c3a4d345d7856525b54d3630e869d134a181c2b987ef100615945cf534b88f211fc25f92ff812a4cfc97f48ef984e23ac52e88ef25fe2ec42b2862325b54bfe23c92ff0c9e2e6a97fc47908fe193c05885b90b7e19cc336838703b209ea950c01b094631bc2c391df846a0e128a6caad0aca2a6283bc1c90a993f56267935a9f0b1df491183b6982b1a743508c149eef08e41024f518d06421a619c13b065930c634090869823420c4fdcf851016199c62946ab8cbe4c12014c04d016d006e61880290036009c3558c2691573cb47a1840f19b91aae23183cd09f213cc1b2c1350a2a0ca6930869a8053006c6138027186200a41b286ab003630144ce8c290ace19f49ba84f3065214548ef43658052009c6188f51186500a61b2801b004e30c40148c29184e30144ce8567182100a66148c27005219f49a5936913f500a6014809909aa119425d8ff11eea096461388ab1823297460d862125b522ae455851517de148449e8be7829a13ea455c6a70cfa07b421f8c0517de22ac5f38695026a026c40582090f9607242a74be78cfa301452e8bef0d2a15cc40588090e8a1d4c3e58f7b057e0c9c2a78fdf0622429a1b2cc3106ca009c24090e3003600a46089357264e453435584f909e60b1409a905f0a2a09bc5f38465079e1a4c33c830906561d6c40a869b184d30466148c2706ca12049508c1106460e1c10084fb0a2a072421f91e310161f2c602854f17dd30c600d802709a630a427c84f3026a145445549fba6c6309a455cff5184d073626785468037006c4558463079a008c019803508c200a401381cd13f64d8427c8c3101ca039c13c82c904024cd2691cc070aca2eca618c14d269e14e24fdc01b115627ea0e6c01b11560734013846310964e1461883cd10961a7c21f8c1d0b224dcc18e91a51fa922ae013801b20ee22ac6918f5189aa119425d93269a4741dc4558c33a64e009c9b2936a945b13e40a68538915741dc01381cd003600a404c8f770cee135423280e701ca12ec7f88f75115630cc30c84d508ca129433b8fc1087e17cc7ea48ab8036009c26a8465094a12ec26b86770992073445590e3183922ae00d81cd25fe00a47e08099087e30744558381070e0e2c0e48d230c3a29545378a6714963d445164d238d3e206c691934ca5ff10fc3538c1d21c63f5691193529eef1a7c7ea92ff183a18642c88f7726e7301c5b08c2b15720e5418586891a8e315441787511fbe14fc36152ff86ca304419192fe9fab0c747ea92fea6a730ac4f38c22a69b303c4f38c16a6771a442d38678a5ff13e4240915984020e1a83bc027039a006c8ac9076a51b20047e8928ca2b31aac8df869f0c3220047e8915909f204d4946d2871571456682f84f8a0ef006c0e6802720ee1aac60e84f920be04d49ba8481015a4d5c8df80291f8210fc871914d06d20b141378be708ca00cc1e7933b0b72021432186930cf20c248ac832b0ea23dec3e48c2b23a2452c2a384cf17ed47462b98bf0a37f301c2b3899ea0ef073400d92a1183917ce339866f0be5417e18e91bf02460e1a7f8c0b10901))))) (q (q (q (ReplayFast.packedGroup 6 0x3822936c67d24da478aa25c1d5074e09240ba8236a8930abc7ed54318d223a3433c53d1a7a250c2539c38f14e5511e83d8acea88b00f403a4ad7a0f62b5a56ccb2b071e2b62562c38d055e2b12719cc851c6638b27c1d30d17862dc44fa8f83182d510e17a82baa8832c5c1c78b60a87f41ec57a543d86c650ee0968678a873034c06883aea86f3a341af49eba13627aaa1aca45285a50ba986cc37055e2c9a7b0cf4f261a3d829abd35706ce0dc4094819c940f281c1404e8d863e3a32904c06301be4822a19ceeb1dfe379c7438cb91d623bec780805d092a023c10d82db01ee360a50dca4714d2132c5264a07943630e45034a0984660712503ca070c4e2822857ca61215e286ca168a6b0c4e299a50dca1b143942be1408a5e9ecf05cc0e14e4b9c9629b63568e4094d328345378a6d14d20c349634f198c8647b276ccf671e321ab47b14e8d864200da744c6410cad0bde10a82f69bd33a2472f8da31bd242bc76a4deb85d60a7235acdeb1d1a398c76c90af1b4d1abe35786b50d0a2c7c1c78b689b23016c6c84eb39cbe32ec7598da3103e382aa18cad507362a22a17cb5f0c4e2d72a13d427285e29141868ad4a85f0c3456950a58cfa4292a16c28110520e3c836542ba832071aa14c61b1649509e5b090830502202c3b3837d15a72b4c3138ad0a0db41b458a54259646189c58f542395c23dbc54854219b46397c7598cbb1daa4b9c705541fa3a2301a75ac64b058932f665e8eb5283b0a94730541b899e15cc7f544f59eea00dc0a484f4a82330aca088bd8a8330dc41b4817503852be6a0c8af8a4b34964611541995da0f5c56f541795de2f0ca0ac30d25c52b6e05a847c95b32b6c2b98ad894ef0e3c1ca8a76a8272d845a28523165550462918b8ea80b3b4c75883b51c114fee1c78376a7d72f142b98bcca7c324dc2b98930a7a30e541c78a7ea78304940938678a6b703540728254a6af0c841af532384964c8a6ffc227075d1fde2998fa90fee338c6ff8d3a9fb741ec1c78fdaa6670c341858a78a6634a048414fdd9fba4c92995c2871f994c769718c2a8e77096c39d52ed96562d3c5ae8b490ae60fbc77652bb864e1d6c40a8bc8a52b2b3c83d875b102a1a5c841867f16d5488e4f48287184548362b29358a413018406e83af06b9474e26d855aa2570dc49d24bc98d2e420c98e4b7d871a44c2522d12b2661289e39c871c944b1674496c6130c8616e2491d1e71b5e136422f491192464f044884921925a148c2938920925b2df4294892c921b289428c85271219289651d8521121524d649a85230a32289a49aca3b0a3a2892491cbc9125e147c5bf49119246145c49a451b948a292c28d8910a23b07742af4bf78d0a2fda71fc0d301a20ec271cce311c7e181471c4f5185ca0ec26a3c6910bd530c634e869f17c113861ef84e0896b424425a48e38eb64caa40ed3e110351f3e3d087ac89c30f6c5bc4027804e138460e87cf103a2fac28e85211ea1207661887cf89c2009c60e87cf103a19dc184831d15661a0c976481d804e138460e8c1f0cfa1f3c9ad8c0117d61a544048f7b0cfa15cc9118fde8f9f1f3c270802711be238c60e8bd1183e15a42b1867d175a30040ee881d0cee0c242af93eb252a24e240ec4e1004e1f3c5e88563280a3002367c56f0d9d1f3e40e851509c2009c60d869f14b2187460e87cf0cee0c247ec8135266613d45e847cf89c2009c60d869f14b218746a3935b1802307c5f585730f9d3e1649c852117d53d465c3934d1271351e40e8c3189c2009c60e8897a6662f4240ec4e1004e306c34f8a590c3a30746188bea8a7f0c2c44b8f5089c3207433b831d09c2309c55b920d103a138452e8621063a2adc5ea8c290d3a28d49ab920889c3138440e831d25763e1488e44e1903a19dc2708619061216446a3882f063a2ae434f91d318561a2495d8c0709f204d419587510d862d8429f8dec89c34f44270881d063a4aec9fd8f8527154fee30c869f27f628d454f53d189c2207418e92bb27a2268ca07ca9f0ac62ab29e8c6190d3e4f4244bc515112e13d295dd357103b207452e8621281e309a44bc1351fb11aae35585ae903b207444b8f858cfa18646084897912e207263ec5a518f9207652f8b610c3227a417a8f848f9f133c40e93590f9e0e2c95d8548a81f30a433e8c10a7f7186434f88011fa21f749fd4bdd97ba2f62a06c1dd0705502e2b98a48a81315cc09c527d8a4225027c2cf8524f94db6310936c8273202c40487cb1ef604e42a4540781fa1ba2906c68306160c9c3ad8815241913860138c1d27ba2f5ca018c2b184e501c18e8ab909c228d2a03cc2717ae50149dd9376a80b07741c353578cee4d5aa01c6210c3229aaa00d09109614ffe07f84b2a7fb1e0436e53fb9bf2139419653f98a4e146449853f781961f4c2bd538ba7162f62840c687099e15cc8408fdea7eb110c7ea511d9812164434f8abb17e60c2c267868f223a31529f9c0b10415430604c90c0a7d7077422993eb2719056612a8158a7e30bd44e953ef839208127c1c2f51f054fb66f68fdd9fba315250dc62714354d5e0ee935723cd4fae0a580b104114a2e62a928b24f94c16982927c833b06740d18204a7d3129495e84649f0b1f747c253e78796101a0acc205040e01340ac47fb8b261fea9f2c0e5098d493e096817c8a83) (ReplayFast.packedGroup 6 0x1ab432182ef1e0203a41248370846f3bfc8948a8e833b0254356864305de3c040748371033a08da273c533267e139c1c58b6f15a608e41dc877d101a478c9d64b6f85da1902569c205026a14cc19493ac89cf0254273864305de03a412483711fb1139ea02837106d206741b344dd971e47841b8836909ce137434d880b0ea62b5c98e838b06ce068c569837516312b4e6f283b51bad139e74d8e9308163a8a0ebc2631b720254133855b03fe075c074864305de1a4c1a58359065e14cc6d04281a42210fc131856f0aa2099c29986930b123fa419780e3045208cc6d08b6f0c82506409a8ad3050243ec2738a1e850314cc1c793ad20da0a02569c533171e0ca461a84dd17fe0fbc74d42f7809e09cc1318db903da02ec06880d502060414a1c92cb08be100429987590b1215740e4820115a6384c17b8f1b1da239ec7158d8119ca0a946514e139e1642ba569d0df05ee2b4c78d42f78d5a125c7098eb71e1e3a3c73282f71e252b6687186af144a4cfc0ac927b1b7202542de85bf0ce6168472080ab01621fec227803703b6156c56c867303b6156c33a85331fd21624071822904660a740999361028a0dc2720c7590ce63c542ac855b08be183c0eb80e7075e39042998e4a9e2b15bc9ec855f1c8342bc0e48e411e17509ca1a8b6d055e2b52720d42d212a2c5a56cc30701c61622569c38f162e29b61d6838f140a420c4058753075a0e3c573943f25c6188c2b4937294433aa43568ea489bb4c3453741599c8229b40278a2524f61abc87182730b4216e40ac84dc93772d848418ad30759137694a8b6082b31374027827304c600c40558db90c9e11e490884651f4a039c0728483094a0c1c1d78f7f02b23ea40c1853313763c5475b8e651e163c6c78793b7198127ce284925e93770e3c4dd86ad15b23d7c67284191e6d26ee4dd94251ec91376027827304ca00c4327847908ca03947bf84dd047230549c59411144230ac50d869b101620543bf89f29f072c9c1c68ac689bb081426e8135282219ec9b18c2a9c8329b40278a250d5e02ec068827300623dfc9e68e41026a49a460a832d0eb620543549083177d3906a088f8294db5134a238a6d144a16fc2de80b10b4249ec871864f0cda19d423c930901ce03947d7829d075e4d5c1b48fa90a6638ea536d0e30d5e28942df944d0c863054536838b1c8208e47d4926907721dec3be880d23c62efc3f84e41a87202ec02694512622081257cc2350b0e039c1d74a6d9f5214cc5368b17071e3902536d42d27d629b457c545181a6038c05d801f009a3dfc1024af99e362be479b544d8b7a16842df8a2524f61abc87186750cda50447c188ad012a02c401b864f08f24c2407380e5075e0a74299935706d238ea7c1d38b182a29849a986c71f0550a61c783b8a76b0e5453c531da822283434d8a6f13ea2c9c95dd44d2771283640588150ea61dfc1db907b138a0bd4506527b8d5e31aa8fdc45308f12dbe7328eb71982384c40f8daa951f33847528ecd060239da510cb6f14422dc45478b6aa3434ee44f444e796da139c5b449bb9e2e33847a48f331d9a281c1c7840f05ea26ea4f9d09b0fe218744f950df9c4e3c5c1da8ecc8ff7193c23c46af9f521fec2ce85a10d5d3f6e7d78037098e037c74448718ca20b123fdcfa90b7a24b413786af8ff602bc05a90e3012a21c420186ae9fb33b4c77f86ad1e0121c63ac8871267a00dc7bbc4db03b63ddc4aad3d90abd21c6a1a856f1eee136c01b8019282a21c23acd42926391abe05a92690eb22f5c4aa927b0d5d25569da89548eb302d49348759288e50b49f592e323422be4a2983ac8eb349a498e875918553dde2ac855b08be076c7d747fb9f521fea5efcc5521be47ea3fdc59f125a00cc05a90e31fb20f1c1e48bdf0ff649ec33492690d36202c40a87b50efe4aeca23942d080a4fac07291a109d63dfc57c81351eee0ee27ecd0e30b3e16f416185b9125a3f6c26c83d10c863f6429993ad0a664964a14942d0ade156c0ff945128a70c3483654519c563b441da83aca8530c3458c52ff83ae156a7edc033006a02a405a8db91fb650a41e6864324f61604299866924d21a6c3ac880b102a511c3da877f285a4fac8d084eb15f204d41d68497077208e41028f7f01c608aca0c829d25fd50a6019803507a2118407380e50906126414e83af1efe05640c1927b24d24aeca23942d0a664fac8d08af9075a3c546608eb71cca3c3c9dbc0ff0b8646aa95dd2690eb13f6e05a92691fb613243574fdb816a0f4423084a51fb549ee1868b1695f32b641c783d715cd1d6632f8c15282e421c18694288d5f14cc98e944725c60c9c3a887591ef61ee4357862527591abe3578af909d24faa92cd3b70d3543ee34d828115a7202c3a9907b15a53f6690885331fb13f6e90885331f523f6695d93ac97bf45142ac47fba4d2305498e94470ff649640e490fb0472081409a92e3284a41ec7ed8fd90eb2180c3dc8bdf24f6304a87dd0fb284a513e1c783b9289b49fc3bd50fba10650b440a86ad21f5496692c909528494966841942d10161ab43b3837920d91fee3fd92e315f32be483d838f0ea23dec92c544796c2420c9dbc80b0ea6511a3fdcc1525c6309c6118bd7276e1a143fd539d89ea05240ec8133040a06949ce484f803238cc4274da19b4232e47588e5d103e)) (q (ReplayFast.packedGroup 6 0x1a1431386b115a749fc4164a6d84f628940138a5f14372d84506cb172892309a503c38f277128065eb8569176527ae96586568fe72f642b48bb488c7161c6378307846a0e0a13dd0e304f627ac512830701ba29b450d427ba1c6289401389eb060e037413d856f14da281a13dc9eb060e03745368a25004e118c56c933f1a2227ac3f985bf1736119c8f188150efe202c3a980dd140e28042dc84810ce619b4261827b0dde01442998a051a76338c6bf94290322085414447f3944a2832231c9eb144a0c1c06e846308fe1fca536c5331d9e34ec15c8ea68fe727ac5128027060e03743f980e301ca2a3c74447f38b7e16e445385a11efe4f0c13944639096118c23284bb0fe529a683d8b189437009c50d49eb94d227aa52ac38f06f1283606e8a0d004e2952506ca2514d927ae512869b0bea03745698b6314c227ac11c8a0c93d720543bf89ea95a7009c5368a55a85a283434d88150efe08e452a4a6d804e4962534c0dd191d280683d8a0094ab357c53649cd88be0e5e2cf85b8860f438c1cb80dd08fe1a6c1838a5515a6484401389cd10161d4c2df926720f62c842999248860f0c1c17880dd23c620543bf83bb0472478c40587531a8a082a52acaf9072d0c1e8718b6315a627341cb8307004e295453480dd15f611f4329858915ad2bee56989cd004e0c1c52a8a6915f6043c12a86510b123b640de8f031e0e1ab476b4afb95a627341cb802714aa2be406e820718de2b5e2998ed89443195423e4a0d84161d6609a8328872f2fdc5698027060e2b5c87189cd141a0bc406e869b101620543a9877f076e0eec1cb9353282e473483d856915f50f360138758872f084ca1683970ade1ab42998405144234f47af8f591e9a0f3404880ef08d601746c14bf795a6009ca238b6295f30374329848095b3076c8e94ad79096117a183c0e7060d2b4e2ce86510b712b169e59410951f03449f2488f845605ea435c8ad111e4cf400c83ad072a21aa534c0e320392956a1c919e941b044c8af49cda59643e2183c0d5060d27160218e96937708ac0948178924708b47bf48a7806246e2450cadd0a462bd2427c59d0b791dd631887770ee91ad60b5800d0fb11abe08c816a89bb167430986170c72212c22e43cd891e3ce211bc605056505661e6845c81bb03740ac82ef015e025411b826f09ba4e8a124c363231a0d7a06ec159046e037433b93a2846f36e404a85bd0b7e19cc2cf85a109f205340a881490ca20dc401b8063109d03760ac8095009e08dc137877d144a092410084f909ae3dd406e8f7e849308dc161826f015202d4027815921c6025412485b90ce6167c27c81491fb509260ac82370efa09bc02790e3012a09241d586af0a7205348e784f924123dd2357c4f309bb4cfc7ba42498c86013c04a8249267a0bde7ba93a2849302545e4880b102a1d4c3bf8249115a2b5c7ba8a2d124509262c088a10a72053427c84d51eea018c35a4237809e056413980310b42098c2dc86430efa08dc3098248846f36e40ff82011efe13e427d822d045619bc29c8237038109260ac804f04e61df487180350b4216e43218db904920e2ca1c80bb09ba30ac871828113761abc8e88fdf10621dfc17b44dd87162f24453880b0ea61372453d083102a1dfc1c58af92872100c4538539029a473c102933725d9229e23384fb029a193c8cf8371271e50ca124c2491856092402782730efa098c01881ed0b02229c29c8183029a473ca0f8205034a37a2453cdb909e613ec3378203029a0dc4328835f02fa4d84a10882b23a21aba124c04f04e61df401a864304c6229c027827304c600d46dc84031792202c40a87530ece1dfc56b8a0d124614e40a691cf09f20814264866f047229a41af909b04922712491c4fb040605341b8938f0ca25012453d083102a1dfc35ac1ed0b02100c4508539030605348e782050472069435a8de90d5a0ee497648a189f605341b8938f1fb11df626993a28d5f29545879449182513765068ad6846f08dc1b442f7a342297a0accfa902b20bbc26e82f70a661aba3aac755064d1abe17784dd0c9e07fc6dc86af1dc232e477d91e1007e03e471d82031ac207fc6f3811b011e015c057809504de0e1c1c2937b1d0e0c9418e922126ea400c06f81831cba00dc03a825b077a48c2357d15706d1137651280af015202d487180950b7216fc33a859f0b420b0c1c381d91fb50bde327815905de289417b85bd0cea167c2d08533015e025426e933d09cf4e5401b44dd815e02d46dc84e723c2456470484dd1971139e6dc809506e20da42738135028a00dc7d788a12606248c9c892ae89cf3d9c0e18061006d0bde0ac82ef21c614cc17b43018c4e229a17bcdb906020bdc65c8e0923c213760e38d610322247a180c2c31b72080418083870d360c741b48cc5197247847588e5d054a2732180c80b0ea604d410091e5070d0bde1b8836903860c741a4838085df2894013428199122fda124cac51d0a326c741840f284508de0d5836683af0ba414e419d83fe08040e341599f5228940ac927b0d5e438c56c804f04e616842dc82f701561fec23b844f0ca24844027827304c6099499f8db90502075c33785570a661374273819d07162dbca1787ff1da239ec67282a5139106766dc819d1da63adc6608e8f1cca0da41978300833b36e411b8095033a) (q (ReplayFast.packedGroup 6 0xa9471a4c118cfa18846084ef5823208449b240bb808e02ea1bbc39b06260dda2a0c5a30a812dae09181270ab52b4622983d0950f2dac568839b150d36ce24a8db2977f14045df4ef181da01da76cc21301fa1bca6e8c49b0809346e97892a29a2b34540f981ef1a35345668a81f51ba13ade01881529d6300ec04f4ea7823e05aa751d3c102a53a6e08f81ce9d2f060c0bd4e938af6045c747c53d03c93a262e886789d0b00ec03a437986260de2741c22f03c539ee119817e9a2702440478d129a67122c24a8d329ccb084486b81688dcf1e343734e4b821a463a720c04b0b7209e2709c22504a937ee07e82449bd3347402580d32045379e9ba82250409223e094888e9bcb01247df4dd7821209526e6c4a1078e101a6d1c011002e42c26d0cb63134208fc4a04d93989a499c2de49fb882212c2355c4970c69196e4fd865b0d5527ee4fd86969b0305042b592ae9aff121425948138996146440984ea879f19cc2ad855f079e4f62486c4a308b9146e486851a9abf2c441cd8ab29a8315dc0654d3d8ada1b1a5efc68917bd34ee2e18eee995f0b4465747618d121d843fc4ce58446025c08890408ddb015c37644ed807a046c0f780f5039e13b403a4b65999e101c9f38035069e0a7a47cc21f09fe1aba479c49325b123ae243850125b12396086805f046a43aa46fc48d07860fca467c2151de122d609483ec8def00f437b48a5843e4492448c3bf081a21fe27283e08c5b18b43bd45cb850e172a436c0f700ed21662d18612906b368c97a8cba8c5b1d9c06f45798c8e10ea17dc14d16c9037e186837880ab1a8c18686c2803321644798019114a037c2fd88df19ca239433f88910b1e21b441c88b5097e21fc67288e50c5a0a1433f8697102a1dfc4048f7b1122006441a88f9075a18ac7ef85c3119e15e41db806500be015417d82a50fb2434c668462d90da006445280df0bf6237c67288e50cfe1a5c4048f7b10221f9c39a88910b1e20d4031806100aa171c2e4849510fe23e43168fdf119e20e415385790a120bec4758d831b2523ae32780de90ff0e2c90e887f071e23e2436c89110da23ac1ca88f891d73394472867f0d2e20243ae886d25f64ef2070c313071a0cea06fcce511ca19fc34b88091ef623e400c88a501c2037c0328061119e34ec46f92010b3a23ac3208627229637342848f529a773394472858f0032229433f806500be10ec25f8839116933960328063003222942fc85ed0c4a23e41d6838b19ca21b41ca889099cb019403180610d220c0433a83668a0b14142de4cc1a742184a651c5e71bd50e8e10c83a2977f06145df4991816a11fa474c8e9132128b634e8a2c993704846fd4c9785c2405a647c05b2659322602c903898f3083c7f04c5b842646b2609c08f20612fde02c9348977f08443574821883200fc03a400583163db42098fb31042005400291a89737023c92f4b6980963f9a58fc56510012b560248082958b050483e4a698ad24f5a533d1d70d2d28361739252925b025404c847e92433aec6714911a422460c23c45ef869619e205dc101017514ee33a866d06c113b638686d2850319f414044e7899a13b2180c6910bdd0bde9c6891084f74ecc55c40dda1c6037413d853b1242139c164826f04e222b4180920905ed24861b8814d041606f427d430192422894180492184f60374164826f0a7622b413882f686bb0a741ae48ada70a053493944e78a7609ec49684e7063a29ac3fb85bf0b7209c4339859f122213e427988ad267a04d428a8ff492233dd49ce80368fef168413785ba89cf24b413d8a2501ba0c042df84e7058d0c0618088ac8a77438c13d80dd0a764b14163453b8fee0dc413d80dd059224449ad82c704f609c404382b701ba07b493386510c9628944e6853a9223082c1038123247914ee29d8a0d1222325c4904a0d9d0e3bd472e8d2f19723c0416b825b0c0a44ea273c26f04e219442dc86750b3e29ac27349f19f062dc24f7c4bb255124b606e827b0ca20b1a454c5b712591fde13d80dd1152060c15b82c703da194432a8f970b72167c20187f691534a14165486b8b4216f2180c01910d60c0445444e7a71a139a304c14521e909ee871827a89bb0abc15e427b89ba09ec28a80dd0c1211fc24084f326d619cc2dc86450c2513764f784dd18563094534867f20ad137613d851509ba484c7d446099f5209ea26ec9ef04f6145426e89f109f605349c7860893e3504c9348ac5141a299a4f7c0dd004e167490780dd13e207744f749f1804e167410485bd1f8e20124f7c4dd004d279e27d8fa88fd3350463c92f918b518265df8a670c121fa41c792bb13a227bc4f889df0886279a3f4cb0f15da15943f446098d3a2db45b48ad5167e2d5c1578627088615943044af9861a29521e6c3ef17fd09ee13d8a25079928b6351869f1649286e26a84f884f7438c13d45418c6e184a13dc27b01ba2be42a0847f0902212c9b5935509a628b22a0caf9004e150450d47e98d3a2c8c5768b0f08861fa22a0caf9004e09ec3be85409437286c5334541a3c6202c3a9907b27922c54584854116252bee311861d16792be606e859d241e09ec3be84dc94db089ca1c825494d7025c1c3427b84f629b461547e994d6187440d88010fd23f44303907b163d29ae4f88b23071e4aea533ca0b143e299c5358ad7871e) (ReplayFast.packedGroup 6 0x1f6400191709df3341c77c84fd00fe34129f2c37325f307b40f14ef99a0e439c3c78061030603ac1f98011001233e403a834d069241a46798ef919f5404e10982d30fb10d6604882d920a10186030807f202605d60d18cf880ff06ac67c40618352018203ec49f0b1101860d080611a0605d467d835306b201f467f849526220bb4685407d87963e3a030c1a700c2121c242848b19fe34046858099078e37347d3807f0d22179c03e9436a027120c0e38351068a0d2467d81751a063424243848b19fe342c2ea93e6938f0cfc243848919fe4be4683417599de05d4089810d19ee31040e383b5069a33cc15289c682eb05d40308183065e34147958c41038e0d341a8834519e6404c67f83cb27af44cc9e8c4251a11404e06080c90906105424684951a02342c04c80e905ce33d467b825b054a0a34809807aa7870f1c7c7407f890602642438489091633fc6838d0b078e0ffc03f8fa0a78333e41a68cf2a76f00fc67e522599f20d346754629a6ca18a49db8cf68c5303f41e1848500be042c92293c11a0e4f0c31482130422083c67d8ceb19da06a404b8d051f4227ec68587af0f260fd42e1922506ae33ca314ccfd01fa0f0c242862907ea1e4c3d7923c8c5349143148d05086a473467c462981fa0f0c02e8485012627ec3d687ab0f421f6422486292797191c68553c3a782341c9228cfd021603f424288c32046341400f89fb0f5e1e4c47590ab19d54f0692280fd090a12c43d7879311be142427e8ceb1a0a06a446153b7890a03f402e8093276a4edc68382151f294ede9db8211041e33ac6768f2b111d4ef699e8fc2a76f4ed402e8093090a03f437587a10fb21eac9de933d276d4ef607e92951a094ede21a808919fa034406a8f5518ed4ed61678cf4a767122c6855395a72a00849d6d39d01094e5606a9395273b10b46845395806a0ffa9c8c3ff01aa0212988c4932622341a9bdccf9037233c2874c22521d14dce07c8076a6d703fc25b5365881633f29b0c0ff0f3e1eac24a8413096d4d5e1a68cf8a6a70d1c67c4ec581223b129a4c20d042a3e0e79d8d0685230a4481d902500063e0a962d0451a11487e1528d0919e231042e990451a05174e2e1849501fe342499b8c4119f2174c0dc8d0519de4a5420887af0f260fd41fb83c3243e13f468092c51a0d4cfe682933d837e33e299bc0ff05be0a942098db2a65b103c67e531d8c8a3422988c48d090e3404681809911c94c362aa8fc0a60718bc23385ff08bd4bee677811504263e8467d51858006003c8c252f984524bd62538588a5db1214965cfa71a011cbe67592430e5d4b1611c8211041e33ac676820b1169461e233918719f608646378ceca30f128c05f80c5041a2dbc1d785ff06e612cc67a91870f59313e6378ced0432085c67d8ceb05d20d5c627521f80220b5407f848700ba3e528f9c3b519f544a61df8cfca1cf33e4826c1a70356310420a8d049b8337040d18cef041e48946764dc1841a05fa699cd0921ce102467e842d086633fc69985c3077e41346e050e78216419679580889b8333f4085809105be016c2e18e07092a0efc19790e719de33e46e081a719f60224204843307ea44a46814f2b834e33e266dc5c3077e12541fc4cc9a3e6037a2e9c1bf1f8517362e985cc96434ee490f8326963b2c7466484131e552c76205840f19b52b06310861f14712a1e5438b21071a2b0255fcabf16ce0e3458e4b47872a0e3c53d4a7d950e0e541c78a7c93e34f444f84b07960e2a141cd8ace929703d4832490b968e05044bb4903920604ec09e894a9207242c0a08902a57749146b44d77a57635dc2378d02a57711cc2348d00a23f03e488f923ca2d7121c8b552af8952328c2f38035080d4aa6108850102dd4a562438411096d4a2e08c8c88a34302448d05285891645c293dc4970fb149ae076926aa4b30f04924c469247a18143d687a1089148f62348d7ea2e303e48b852318952101a910d03d17ee483e00a83f2a41315046734b4d870e08b41c04b07871e4ed2539c39514e52aae5838aab071a2d328f2c623057d475e267850ea3a7187c3f851cf8826102c66651cd821646e60df8088a35f036406b915707624e62275c4cb0a3213aa8d6c4bf2351235e35086a310f522e645c856511ad346e68d8deca353026404a847aa3430b64644519f9c0a062c6cd518f899e15228abc09722ad463604c8616a2bf026404b90dd0ab945660f88244a2771e4c1fa51298f323b6286ec0db01ae1622700ce0121ba3aba892d261210543ee34f861b0ada1fc287cc619251543d64b2856b15e93a0e01984d90abe3a0c2ac50eb85ca0e1c11680e8a1bf1a9c32d50d78a2a13ea858c03703c20e12857c56d12c941b604c9142a0830b141648105017140e62d0826f0b7940c64ce8567180940761768612a02f06941b04f9f8aaa3e7a801c61f0cb53fd608c816c9fdb1a0c82b8c549fc3199c1934fdb8f1e1efa7eccfed11bd3efe310865a9f5f1b7c6284f838da201ca7b6c0ad05953d7e3c787849eb31b7c0504f39843a1aba79bc0f910413c5600d85589e271a0c5334f0f933e05045eb4f0b827a2632499c5271265224602288909e034f844a0437d861a0abc1be4efb86be0d8c118943d02f505762af815d0ab128362558a0c9c6b115c6d74e2f8956128c8d74307845e0c1a643cc871c5e)))) (q (q (ReplayFast.packedGroup 6 0x33cc9bd82230452089c6208ced1a0e33ec07c850920910d6e8138d03090e09a4679850106b633bc9bd8223044e31046768cfb01f241221add0271a0603f41ad83c4a04f519468443c5831a09a467992a9078a409aa33c49328ce33faa32d465188251ae8228cf0a8cb09a4679805b041a3424a328cfb044e08c41168235286a33bc6758ced246a341c07a808f28d651bc67f94670ca633dc67e82d1054a00fc8165467892e123c68594671a0151bea328cfb045a33b404782351a0e08c467594351a1209a4679820d092614246c89480a8d710242128cfd19fe00fc6548444a8cb3424a329480a8cf0f1c6385465a8ca33ac1128cef01ea08ac676808f0466341c684826919e60a941348cf305ba016c10686451cda342c93d8748a8cb3424a3287710c8a342aa32c26919e63424a3282a5290151961348cf31a12083498080f72901405680a807aa86b089c1188cef031633aa9cad0b904d233cc02d820d205a023c676822b045a1cbc67d5027866a33ea64bc0fb01ee26f6677937b18810f161068231045a08d46759235078a341a200c227046208b4677946519d509a6071946f26ae09a467580d126f633bc684946b0801216e9a98cfa880326f419794711a1633ac06880e3192e33fc42d85c1053a008401a84010109325e071939507ef177414e4269a8e2342c6758c410ee2519c677822719f608a4683822319da038c134829d053650d42e0832f1a16409c38387d5192d09a6677822719f6088c67683f704d233d41c48375137d51c6a389434a8cf31040c5946690bb0394068842b10ba02124dec3f701c60a6c13480d10042408c9ca8cff137a33ac67c81bf1a0a14044eb49bd99ea08c41158233035233ec67683891a0e34141ba84fd13791bc6795902287ef0fdc67580e319f233c41a68d1c87ef038ca39832f28ea31043788771031601c46858cef19e2088c114826324c648d46838ca30b8233fc452850909261c243cc83f6a8eb51d42e0937b19de034468485d70bba342c67f885b28d7060c0c68089086a341242dc49519fa0cbc9bd8cef28fe340c219885b19f651ac07d94818ca633daa3fc495077e03f4205946b07ea33ec3ca822d046a3ecc91a88a51a0d51f602582790b363902a3ac0d101c60a741508021006a0cbc8118085030610046844fb5892a342a200d37b19de10d420084331a0a33f467f8d0325523ed447546f181c61bc4a30d26319e11bc66848c4100ae08342e085d70bba342c67f849528c233ac118822b0466089467d8ced1a0e33bc17086ad011e03d437854619a12175c68585dd19fe1254620947d28c2341c1149474a8fb0da467c5475a8ce33baa30ccff0a12342c2e0820d065e05bc384879928ea0fe40378011002a322416d8cf4a86b038c894d43505391dc63b890b99a0a490c0cb822519dd1dc685c877119dd42e60c180e3031633ac67c90b928c233ca85cc0e5030651f4684818b19d651fc67f80f5041a015c1188cfb05c208ac676808f20a21e4c85c8539081244a41fa547f885214e285cc5c10b8642e467f4771a8fa342402b8225044608a41138ceb19da341c67d877119e651fc07b80f928db51b467b547f85c21ab4047820d01ca1bcc82487770a1218cc67f85c1217151f624b947b1a0e08cc9215461869a5182a3dc4950916124467f8d031a0251e62118fa68ee3062c67780590ee203dc07c947799ee508c68154758a120fda3b8c22719f60b841148d070d5a125c1118ced011e083407180cb0de61dc43bb86330b820a8419783a319e951ce071946ea8e3098c678546f9a3a33c2a36c6531a05519ea338cf0a8d70834170849528d61424683822f19da48d40478c88a8d740fca34c09119e9519e6848c4101ea038c966926319fe17042eb8d0b092a154aa32d0b519d9518e197829aa77f17746844f7f8bce48c2626c1830a0205a46828211037a33ba2a9d1ab19f90d6e94a87b30e110d5e626848705c603e42098357276e518a1abc05d0da241a43c783f50b820a741508cf5006209a41ab835b0cf233ec1ac820d044208646838ced0aa64efc7bf5463882603e4243805d05c601d40c1888f19da023ca2f85c10bae0fd4685879328c20d5c67d82e104324142a30c29b006205f2a2fd26719e1517608790a291cb0b44a2d485b85d204349bd8cef0422506404288e519fa008468383bf053a14242e0885b02dd516e3238cf6a8b30bb463884a9005e03a2932c5c119ea0b8c67b82eb1a16016416692650faa18cca2bc0e701c61ab4a1f545599ea02441718cf705d6342c02c82cd01ce038c07f848b0de61bac3bb870d0c5e18cc30286ad1a02341c2c5853d0aaa33b491a945386ea074aa28c21d00b20cd497b905120c61cac0098292a5ef003400792f6a5830a4c38292c0a89b0ed43ec871d20fe1dcc197834d07424454675837319da062c644894b022e4be2a23c211042633ac1ab8cfaa87704aca1d543f8b12341aa1ecd011b9a33faa1bc183031605e60bc8ceaa86b175c6844f9589123e52a19d3d11a0550be2458d02a85b08d42c4542799f240ac67854238ca63422a10cf8f1a051ad63d787ab0e061ad2200c42d0bba489c2005419803a02640668d011a1202142198d03085a18a467f54178c8e3422a09c05f021603a2a02ccef00c2060c02b806701d634140e3834d069233cc67d82dd0426) (q (ReplayFast.packedGroup 6 0x33aa89ec035080e3734918840309063404685913d1a113e5610a8f94a27b10b46208cfd248a0f0483c87ad0f421124868c60519e920963128259006a00c401080830b82169c868832f0d220a5c2f58cf302f6209416f82930306310481286d122763b64681513b884a44ca868c0310106060285cc2df0a12170c9605065891612542488d0319fe340404c8822a033087402c840103163b6436890690dfe05a4006886d1a164abc67f84871f353b66200901490db122c17090508c1f0a94436457999fe3b6467f83bf090e10241fa87930f5e39ca1abccfd19fe0efc243805d013210242008083094615e4685860f19de0d5c0859413219a0b946798cf519f6170c109913b06b10d5e04c84a30af2342c3078cef19fe33f420484af188210ec1ab8ed98b82170ca2f8cf286af0efc243805d080246ac1fa818303161e6467c8ceb06ae39ec4478cf3069233b416f8cfb011e3b62307ccff090e33f4200808326f6043c62090cd19e6170c8d5818304a915e625184af01060b9ca09857884cf1004133929519fd099e20482671ce6341a133ccfd04ce10b480c8c411a1600fc0cb928484cf0f1c2048515080212bc21e936b0972122c2338d0b0c1e3e4c2a88cf1246217941338e40a033102411c8401095e0194178842d1882045467e819710421b5c36d87230f6635fc04c92fb1f4247cc1234d7f880212bc6808d771afd3a4e254808305ce504c00e88251a11323e049848908024dec677805f0106063427f8c8f19f63a4c67b810b28b23422749c4ff031a016c04982150912100404182d120321bcc92f903d03da1f5c7498ceca09f024c965426984d23422813c2ed2027020c1d84cdb99b633f26e0cdc119e62e6c90f8cf69b8300fc1df8495081a17041fa87990db61e4c02e8515284633dc07b807519e2490c815834d19f637047cdc35919e92fde07a819700e92e6e1f486250ca617b2491c1a520b50b6e205904e846f0b6c11b489ba8d6342242ecbf707e50d6e89e80231a123e6c145c023104a33dc9da937b19de03ec1e38d01012633f41e480330106340c23d8d77090a09a468284170962226c3d687ab0f421f648098c770422083c67d853d19d633b48a28181234a248a134d3bd19e1030e8068c9c810708341348cf3204e340c1ad8cff0802030c20480831a0e08cc11a822f19d633ec676923505ba0cd4047828b25da3222145d0d11882030c204835b19fe039406881832171020e8688c4101861024068808303060a2a041d0d11882030c20480d1010641946754083a04e340c24490d118824dec67780c308120d6c67f80e5010608b467d918b10b9020e8688c41018610248138d0304d233cc04182d119ee33e48e68d05082e33f2041cced204e340c24490d11882030c204840106b633fc07280d1173613fc1ff8d0519f2008c0df8082a1a3030c8138d030ee3106467e40c3a04e340c200826919e6030c2448d07046608d4117822919d633ec6768cef066a1dc4620818b216a26f67d986d720291dc68138d0301861214680835b19fe1dc468288e588563e9a3b8c26919e6409c68180c30912341c11a8cfb046633ac1148cef045e48d41ad8cff090a34041e3848b1a1610040c6919d0e121ecc25c8467233618dc91840c3a04e340c10689bd19de1dc462080c319f608c4116823519d648d468390d12372341427f816b11ca1c228dcc77118824cf43b89464a1a30d6c67f80d103060634682842b0517492c67840c3a04e340c200828b0ee2310406189bd19de09a4679805b041a0b7442e8ceb04663e5468350b987fe008c041485d84d233cc02d90271a061004061820d05ba4144395835b19fe0cd4149801310ba3224654c18d1a09030e8138d0308020d6c67f826919e60394049808f0186340467683c7045608b41178ceb19f6341ca2884ff07fe10ac6824771937a33bc8138d03080209a46798771011e000c0068ced045608b46758cfb031632a48ce47718ee23422472c7b31ce51dc61348cf30ee2342c47287711a16409c6818401051609a4679820d21a20a94a2d4771a04e340c200826919e6016c106877105be41268289069202b208467e49bda04e340c200828b04d233cc106937b044a088c1138c4119d633b491a8cfb011e0b7419a90d119120a943b88cf70dd34f2c684440181f203f44de428b8b820d6c67f828b18824e741ad8cff01ca1012145c5c106b633fc8138d0304d233cc02d820d051641249088d0101264914374428b84d233cc16e828b050a33eca1a9015080141268248cfd2172409c681826919e6016c106803f10424e5436882870dfe1f64047800d19da05a41158ceaa0930d6c67f83c5885234221add0271a0609a4679805b041a0d6c6758231045608cc1128cfb19da341c67782dd011e03f41e28c4108263e52004c07500120fd21e2c35b19d60f1482481a9237151be2059150a093409c681835b19d608cc6838d05082213f45c043c5a04e340c1ad8ceb045633b4047820d04d233cc02d822519de03f41188cfb05ba08cc68384091f290d6e8138d03090e09a4679820d06b634141e28cef01fa41242848d07046a08bc67d8ced246a0b7419a808f1912060c0c59465988246e4954c4351a1146e60688088a093409c68183c519de121c07e800518820d6c68280d11a1210d48dc8cf8878b409c681848704d2) (ReplayFast.packedGroup 6 0x1b568aa811319f6433419a8cf28c6b00fc200911f0966340423392b887fb0024675885b022e00cc24184a70942126c6838d011a06087c049840107fa40f4201863519d50ff624d8d030802002467580590906129c683821f10b6128468080930fb21b4412f803302ca13fc2018d050856099e67e88211881097e0048ceb00b2216c019825f0906129c250849b1a0e3404681821f0126100437987b304ce100c204923d19f9099e12f84a71a0e00246758483043e126c6818401022e216c2508d010126418c27f8d051912060c1fe853884bf00cc1ff80090de23ecc36b826718821d04679825f19ee4f4468186d5192e40522f3c48b1efe342a12fc0310106097c17185e68e83099c62086f11f661b5c383900d0812216c307874119ee030412f42678de21c243d9840926f6109c2158cef1a0633f46828d7f04ce33dc12f8e9327651d060048d090852109492190151a051cee39d80768c1f0a94307873b800e0a32378c00919d61bc410f91f31a0d1bc60048ceb022e05a431ac63518821b561e292428c6b4dec2158ca919dd097e0048ceb00b2216c019863505c60b946798cfb19ea0874048825f20a2100468193d107fd1aae3828c9c8c6b0024675885b022e00cc012802b010603a4a0980eb021e3104677818b042205a46448fb3011e000c36b8ced00ea04bc09884091f6234222f3d0651a16179c14e45cd85c600c4a31425f8e56448464e417f865e0a7a036c7130ee61d04387872b04b60cd4158828d05ea4452004c03300da342c12f8635003e0024069806d1a160b9c67b82eb19e61aac1768cfb192e216c67c86f1188205fc0c1904d034601ec36a8cee82ff00240368d0b05d633cc2e68cf5003e034c1738cf70d564024197808302fd1bc60d390228d570a943788c408b9b00240368d0b05d633cc02d812919da0bb467d8cf506ea096c1738cf7192e1cec073808f10b6045c01987290e56412c3869051056a074c24685ff1d11097e0368d0b025a04ac2e6406d8e7600240948ced011e04b4095885b0d5633dc171910500da342412f85d919fd097e679805b092a1bac2008b9b1a0501b6882872900121aac67b82e319e6016c0948ced05ca33ec67a837504b604ac1c4873b011e216c71786eb225233fc2e1825f1a6633e462080f500da33bc0d18916a25300240738033080d44160948ced00121aac67b82e519f633d41ba82e319e6096c39d80e710b6045c019904b0e1a0ad40e985ff0c0a3a2629e84651a011aae3558cf3006204ac0968d0919f20d3414f85db1d111aae00480d3003e1aac152921f18824eb467f47a399e2174c9628d028e9b01ec20483fe8d5700cc355848b092a340c9eb8cfe8d57016c64b873b001204a4676808f025a04ac42d803320fe40340738cf504b6097c3558cfe8e77002407380d3025233b4096812b10b600cc012802b010602fc10d820f0432341c6778cfb1f424dec74582e91a16310467b8cf3054a1aac67f8db3266e105468189231a091aae68485d9080d177e680844b8b823732004c00919f6020c1d8834919f100260948ced022e00242ef9029089612ac25287a31a0d112e004812d0256112c2e6c5cd1a11112e2ef9029001215f40948ced043244a4679811700661aac3a6844b1a021cec7d28cf50a7a514a225c03300121d349188cff0afa04a4676808f10b608648948cf300b61aac37987a70786190404185ff1eaa112a3a6c0090afa04a4676912919e600cc09686ab0bbe40a408b8d070e9a1e8e6808eaf06ea33d23a6cced0e761cfe2ad84648e77016c2ff873b19e91aae8f98d07092618d69188cfe8bbf00242be812919da08648948cf300b6023c096812b10b6032c31a8487090a33fc68085df1b9918d6019812b025a00240948ced0432023c42d912919e6016c2be80cb00560094041848301d218d4683874d1a060cfc876810d19de33dc8828c408c6b12242498cff0bbe50cc967457d804a00ac04180eb080203a424f8d02801304a46768219004a00ac0418d0b001203ac20080e91a06126c24e849919fe341c68086ad0a8a15f43d18e2119e915f62008d03093a341c24c8d010a8a03043e9857c8013342c31a812919da023c42d8219225233cc02d8e2f0de61e9c83f87d50066002468386ab0b8633fc6848dcd22763404681854523151aae356885b0d5617fc39f40099c5e00cc8a38cff19f244a467985c300b604a4676808f10b6086482890690f26492c73d8183034e41340048c40a49744a467985c300b604a4676808f10b6086483f900d065e327467a4e2f892a1244a1e46359a1644a4679805b0252020c39f86350906125ca1f46358bfe17046858ced0432023c42d907f0faa18d43568d071c5e47ce04185888e7f04a46768219225233cc02d8cf504b60dd439f82b1056e229c678473f811e216c08b873f209640a437581d3092a124429e8cff1f823402894d357225146e6018829c9eff00cc7bf512980620a6a42dd19d059a00c414d919d2252342c170885aa253467416680312251162e2c58d06a33b33cc16b8cf4a31731dc67e4e97843e086c10a8ceb19da33bc094808302ea05ea2e7c05700ca14542448401010641443ec90690f56208483c8d7f0306490c2338099078e12847c9853d080e3a5c0bf85cf003e136ca184e9780ae1004041905127ee41a427f88211d2e))) (q (ReplayFast.packedGroup 6 0x33fc81d8293002e34241fa8cf100e2179e7e18c4084fb09f40988cf303a6341c0368ced04be33fc0048ceb00b2216c08b80250b86179c8288c8920761e4c3958183243e0a4c67b801721fa0fd46788d0308263f1462045e783a6341c0368ced004a00ac04180931a02128c2aa8fbb01d109f60e98d0700da33b404180e704fa024c9948d0084fb09f467b80d3026233cc0048ceb00b2216c08b801f20a23224395818319ea40241529023188109f60988cf304be33fc0048ceb00b2216c1738d0b19ea170c048827d193904c60e98d07026233d41758d0b0122216c1718cf7192e0024675805905d233ec10e86f30f4e173407380830b0517360368ced04be33fc29e85551c423402098c06d19da04c4019801f004a00ac018829b053a50c42e88d088b1712ac849457d89463e7a1fec0250056020c075840101d2127468141d38062074c679857d05d2518c0e98cf30afa0ba40048ceb043e097c67f850910b6045c1fe946920c50ff601883fc8afb074c679803119f615f42c58c9719ee0b8c1fec3fd0b820a722c5ccfb04be33fc08b800919d615f44528703043e01647cd457d83a633cc2e68cf7192e0cbc0048ceb043e00c414f92650535074e0048ceb03a60cd42f38cfa83a7074c67b825f19fe15f468585c30b160024675821f0a12216c08b83fd25ee418a2f3c1d319ee097c67f857d1a16170c2c580831c31162e12f8cff001233ac08b82e519ea33ec19a86ab114915f6a3481d319ee0b9c2be800919d6087c12f8cff0a12216c08b9063065e0cd48138cfa8a6f060c0c68d0507f34aa4043425d8b86487c0bf41d3992e51a40048ceb10b6087c67c825f19fe142408b903d1d96418a0bfd1c11b460fe2036c06d04ba342c0bf8cf3001233ac10b808f04be33fc42d8117004a00ac04182e70afa074c0749413021e044c6208cef1a06062c24389f31912341c197874083a70974685800919d6085c047825f19fe016442d8483094a12ac24f86f31a02341c6818799078614249b283f280db0024675817f19e6074c19a8cfb065e33dc036901283a733dc036817f19e6097c67f800919d60094015808303a633ec29b8483090e4c44074833f1882207c677453799ee325c12e8d0b001233ac10b808f04be33fc42d81170106418c2848d07075312ac2c441d380da325c0bf8cf30e9a097c67f800919d6009401580830906121c0748d03021a0cfc62092e719dd01b664b825d1a1605fc679800919d6085c12f8cff10b6045c04180e705da33ec67a833506ea01b437881d3092614f42c5425d82fe33cc0048ceb042e097c67f885b0b86125412e83a919ee325c3d1853718820cd448b8cfa87530974073825f19fe05fc679800919d6085c08b808305ca33d467d825b06ea0cd485c8e071a0e1ca43868f5503a5097612f8cff02fe33cc2e1800919d6045c012802b010609742f380eb08020ff40748d03066a127424c8cfb1a0e34041d48e008bcf0024675817f19e614dc19a8cfb04ba404a29bc25f19fe12540048ceb042e216c04780590de61e6483f900d02fe33cc2e18117191240ec149921f002e33dc1fa8cf1081201c47cb8c4084bb097c67f849502fe33cc2e18009039233ac10b808f00b2216c08b8c3b065e0c8409984c907fa41fc3798c8920c640ec80687990a1a487c149801704ba0fd4399807105550ff612f8cff001233ac08b80250056020c075840101d2340c24e84991a0e3b1c680417f80620ff40bf8c97189633da0bfc1c907fa14dc01885e705d20b8c67a8cfb19ee05fc37845e787fa46e229bc25f19fe0024012802b0062020c24184950926342c68382eb054603a4190813309b63eea1fec03107fa0ba49a9829a87fb34241fe8401192e51b21fec5c119f634242e885d707fa097c67f8d0b092a00246758217011e016442d81170066007c012802b0062020c83f86f31912418c3b98799030614242808d071a0a179c4108cf721da422c4618d03286231047ba90c30a6e0d5e1ab8d00904333ec68485d71a1617441fe825f19fe12543a6ccf50de30024675808f042e045c42d8c8903060164375870d22b60dd40f68c5b04a233ba2f3ccf528ae0e8a1fec25f19fe342c24a800919d6085c047805910b6045c019803101060cbc2e68cf7192e0a6c37580e719ea1c341ba81d30a7a184c2328d011d5e162a12fc6f118820ff42e0825f001233ac42d8033004a00ac4108cf3066a33ec2f380bf043e08440b08d0719de129c7458cf519ee096c152828f204a1b443a645e7801233ac12f882119e60cd467d86f11882179c1fe85c1065e216c04183b1122f0b9467b8cf5192e0a947624821a77e0ff2378d39d0066007c9c845e78bce1bc467d45e78bce310406383fd0b82097c197800919d600cc018833519e60a6ca2a94208de3179c62084830066009401580830de203a41768d0b1f1e50ba378d39d021a0d6c68184891a0d179e241825f065e00246758025005600c404186f10bce490c0c5947b19de342c6f78cf3066a33ec17689c701d11bc61fe8d090bba17546798d0b054a122ca3b45e78bce030424180330e99179e12f832f001233ac3788d03091612246858d070bce33cc3a0c3351ba633ea378c0330906045c063800919d61b4437f816b07fe020c2118d0509fe50fa36ac00919d6009401580830da90ff601983fd080d) (q (ReplayFast.packedGroup 6 0x325c0088c4100ae020c0bf8d0320863404049834319fe12341e1931d19e233e46859263205634741a682d50b8233ec675821d20a21e4c99683f4868705fc68180630106126c074802f1a121774212918282ff342414980111882020c0bf8cff090e51842e085d70bb6174468582d519e233e49b0902b1a3a0d34319862f19f60d0c67585ff0d5a19e410e8d071d7e34042518551218105fe2ee817e852733dc3288d08851750dc677427d8922106492c426b99fa10a468284090022310474b85ce84d3416c67741d384d60a72008c0111a1106ae16a90508023226c681827d19d606ac685801119fe10b42ea8c71242200d4011828b1a02328c0438d0719e6323c99f4011a6f633bc13e8ceb1136340c200829319ee4ed40088d0503a63f0c67841d3852633dc9da827d19d64dec677889b1a06100499f8011890e08440c684110a0209a4008922083570a4c67b93b51136340c200937b19de09f4675821100b2122c1ab8cff035634140c692950a021ad20d5ccff1136340c0e98cf3243e06aa134c18d082209a21abc42d209e226c6818401091609f46758059052633dc9da937b19de08442168d832596226c9228d02866b10b42ee922708090a4e9bd8cef28320a4c685833519f10a4e44d8d0326f633bc0418e93052633fc3148d00866b0cd467e889b1a064dec677842d19fe15e431483571a0d0cd667e827d19d6473468283350a0213fc67f835b1a0d0cd644d8d031a0a105c5c04293894a0b9ca09427d8012020c795817a84d30844280885c83a74cf40e9425f890e102c88c41d3886a4dec67786291a02121c4618089010e074c67b80d301aa33f401080230f2e1e4c16a840b053a1f543d793ff0b824c0a0d5ccff035633cc2e98cf08357342421a81ab0e961e4c99e81d3890e022404380d319fa008420583bf053a17041fa41aba6f633bc7368cfb19f20d1c0df836e82ff44f41fb4131894e04c4203417188020ba41758cfb19ea342c10e809110d904c60988d05083a100401a83bd078e33f468084851bd633d49248d0a82630f148a240c399f205c467b82e305b20244098944701ea0cbc0318083069a030c6758d0302fe40fc8d09235012e43f44118d8882ff044c171808309064194866801d1a1505c616c80910262511c07a832f00ae020c67c8d09069a51346758171276e01d40bf8cfc82e30ed436881710eda0dcc1d0417f8812103ca338cff1a0e17748a241718012020c36886d70eda1c8c88a894b25f233b2098c18b2449030e197834d068e33ac80c8cfa80fb33ac10e872e80db125468282d5192e105467a809100d233cc90f8db280d3341420a902b198a33ec1a68ceb2486140410e9220805b06ac0bd402b804a341c2498cff091e34041e38483230233bc620818b02be070c484401d801200b400e802f01323404684848d19fe175421292d0804b020c24185888013097c67f806d19da0024249848d1a0e31bc680400980da33b40048ceb10b6045c012802b0106074c683806900fa030c6859469095603a40988d03067e43f40868cef19ee31040c58c6c826304c40b88cee826305fc03e80c31a1651a40e98d0707fa01a40988cf304be33fc0048ceb00b2216c012802b26f628349b28c4119ee449c13487970f32403436d860f02c201ea134c25f19fe04c46799365005600940618d0b03a6341c5068cf702fe4dec6208caf0b820024675885b00b201a403e83fd28d2449c255806d19da00cc46f83f31a02005c2aa918708b905fe0618d0b026233cc0e98d07004a00ac0b88cef26f6283462082a519ed05c603e946903a6341c1fe806904be33fc0048ceb10b6045c00f8211000a40f429b8c408187074c683807d07fa01a40368ced04be33fc0048ceb10b6045c00f80250056020c0618cf721fa340c0b88cef0422001462094130216128c8118d010306024c81e417180fa074c683802500da33b40618cf721fa340c034813119e6216c12f8cff0b8600ac929936509463a6468087970faa434431740c384be33fc0988cf30b86074c683807d07fa01a40048ceb10b60094015921f02fe0844677937b236a310499b8d0280fb01a40988cf304be33fc0048ceb10b6030c03e8d0b0b86514467d82e519ee33d490f8ebd0e621e6466d40c381ce01a40988cf303a6341c12f8cff001233ac08b80bf0802325c6818cf70daa0b9c0b88d0b19ea1c1c2e180c280fb01a40988cf3001233ac42d811705da33ec67a821d066a4382034c13119e6074c683825f19fe020c0348401192e0ff46818cf701ce1b5417385831a1633d42e18c9d26861732034c25f19fe0024675813119e6074c683806d19da045c012802b00d208440b38cef26f6162c620857d1a1634042e183c300fa46d46819337103233dc3ca92531f664d6c6268cf880fb039c8494069826233cc12f8cff00d233ec03e82e505da33dc67a8d0b0122096c2e1921f25bd01f603e832f00d2404c67d407d80d233ec12f8cff001233ac2808d0503a6341c012802b010609f4685807d0b163e84a0b8269022901a612f8cff001233ac2808d05026233cc02c885b022e0cd4a3490510dd63224834872b03060a4c1f783f11a1201a439d85e719e101a60c1813119e600246758059022e007c14186bb00d20fe46204293801233ac42d81171912060c02c90510e561e4c0988cf304be) (ReplayFast.packedGroup 6 0x3644368872b000e01ec147840907de17042028cfe80c300e4a34802519d600740878cef042203ac0088c4100ae4edc8164039804a33ac00e80eb0022310402b82a519ee044c0878d0319de062c10894690fb21b4400e800f81d600441334009801233dc67d800d8022310400e802519d6043c677818b0226340c10e80eb00ae33d41ac90691db10026006801118820024152800f19e2098c6794009803a03ac0088c4100ae00946758cfb043a51a43ec86d1001a002467e402d81a60a6a004c011188200fc004400f803a034c0088c41054a0a6c6794009803a03ac0088c410012020c0328073067e0a2a006ccfb001a33cca34832f004a33ac10e801d01d6034c0088c4100ae1f64828871d0f261c0c0078cfd1a1233c4966926319fe170412f400f804a33ac10e801d01d6004462080570012020c681833f022633bc67b90b5076a316c67693e512950036197802519d633ec10e801d01d600446208057001e4c041528cf70226340c824801d0226340c0128ceb01d60044620800d137a05a2007c32f004a33ac67d821d003a03ac0088c41031633bc19f810f19ee0a9467e803f00ca106437686d1001e409414640258012020c0c093c1005a33dc0128cff0012020c0c0817b0306007407580d500223104152803900ee340c209807b0da2162477c4039805a33dc168801118820a940128cff0012020c0c0817b00c2007407590e70d7100b60128cff0012020c0c0817b00c2060c0168cf30072170c3744039803a03ac0088553188100b6004808326ae0602012c009010605ec03f8009010606040bd806103060cbc00e80eb01aa004462080251a060cfc0898cef038e33dc1a6834906a20d146798cfb27ce0a9416882130b820a42012c009010606040bd801d01aa00440168d0b004a33dc08781c706a20d149f385d51a1100b6016802519ed00b60088c411a0a1074004808302f6060c0c0801d01d6035406780cd021e071c1a88345280a4f9c1e586d1104a00dc01c8074804b00442578009010605ec00e82f102ea045200ec06319fe007401284a71d2e341a012c06319fe00446208293005a33cc1528cf505a2325c01286d10db240943a78ebd05fa170415b8cf11ffa101a012c0251a0600446208293005a33cc152807d80ca33f200ec0251a0600740318cff052600b467982d1002231041528c9719fa00fc20c86ed230a024c2ef406d88123e9a032c03f08324dca012d31d00ca018c67f806d004a34046858cf50c0a00b4679801d05260b440088c41054a1d0c75e406d8b823742032c06306850096031817919fd0076012801d1a0500960b08d07052600b467982d1192e004462082a500da009403e8cfb00c633fc032848b090a342c68080991f4100760318cff003a342c2488d0102f34f447d3401d82c2341c149802d19e60b4464b801118820a94036802500fa33ec0318cff00ca00747d04161852600b467982d1192e004462082a500da009403e8cfb00c633fc03280830912125c2478d031a1634041769042804b018c67f8065010651ec68580251a0e12242478d031a02108c821863d242101b6004808302c1018e004808300c6031c036816182f601840c040c3865e0024041818302c205e2031c02d19e6018c68180770022310414982a505a2030c64b86b9082a34140048083269233bc0988ceb043e341c0b8c49d212504c60d2817a818700b467980631a0601dc14982d1002231041528c970012020c036818102f60cbc0c1829080ef170c03b406d80c6340c0368077a63a342a034c49300d101b6149802d19e633ac0318d0305a2325c041849504ba14247c14069804a341a031c02d19e6004462082931a124cdc3218d0a805b0a4c64b80111882015c03182cd05d60ba46858cf519f602440368d03091600b467f936100d21704319862f0d5a18146838d01189e0b6c67e4069802231041498c9700c60b341758d0b19ea0ba467d806d1a0600b467f8cf1091602440418cc5018633bc67c932100d100b6016806d1a06018c67a82eb1a160a4c64b8011188201dc2ee8cfd242209f4680407780c60bac149806d0cc900b603182cd19ea01b468180911a1201dc0168cfe80ef004462085dd04d604c4683402d99fa00446208cf900c60bac6858cf505d233ec2048cf100da340c24580e700ae0fa41df8439005a3314061834d19de33ac0b8879307e614248498d06805b004462080570012020c2e08819005a1e4c0b88cea80db018c1758d0b05260044620817f19e201dc6848cf9084a10bc67f8d0519fa37040364077859a0bac6858cf505d233ec03b840901ce325c0088c4101060d5c1ad86d10e9201ec736818304d10d6e0488c970022310402b80830e721e043cf87d90c62088410c839d1a0e33b42c382b518de14f400b8e431a010d5e1758d0b092a0d0e9e88cfe80ef00446208c970812024402b80090bfe18146808cfd007e01dc36886d90e9e39b467c8cef0fea33ac10e87d9092a33fc25f919a82ff34240bf90d919fd05fe0bf8343198a33c21a1c011188205fc03182eb1a1633d41748cfb0526030c6778cf119f2386c036417f80c60bac685849519ea02441748cfb059a0a4c64b80111882170467e803f077e103c8db85c1092a325c0088c4100ae00240418cf919fa103c6e083f51a0a1e4c0169051043a33aa031c0630526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e22f1c04b2046034c93182630bc639020c6c211031a05a2680cc4b1bd6195a67bc26303ae33da62cc26318b209e267fc09101263a8267ec4870916121479f4cfb843a468267cc04b21ed33de131804b00be4e649d4839704f133d630b84a50c2533ce027827899e31a743518b2699df096c16b82b299db0354068858899d716ac3094cdb8ad64e22669c5f718b1334626d8132998f023c8794cc389fe1d22305c60b183d32fe9408694996b006c8ec402d805a0212658cf071a7639822f7ce8d0bdd1846339861099574e3c5c64ca98bf62e6a64bc0b526a9298e64b8bb70c46298a64bc6210c3e28da616d40314c618746164c8f89e619cc2de462d839218b2644c53124251eee3dd883a98eb08bc0f34765871a1d945b44c718d0639e2636c97d0ace2e0a570ca7315c1316e08486ee989f0e3c61e462d8c5a0ee2626c96502762452620c0fb0489056e0ad81c2987b0ee4846908297372e6c2dc415b8066008c0ad4c3b816611f25cdd1db125f09c42df473383560ba43994907920e04ec7854907925e05044834b6fa63e425c57c4b69871a0de24b8c971071e43d20e9c67503a51fd618687f492e32d142b58970903f377c6e78ddb1b0e207c63a4b2f97a218645ea4b1d9846309c8a58c2a95ef36044b04abfa38e2be24b3c96702822bda16ec2dd05b30b647274a8383de50a2521cd5f157d27ce7ab8f5b1a723384235926a938f04bc0f4450f899e15cc28749bda6fe1a3c5634951828e053c01b474b841e1d2a335c1110cd518ce342863289db083c276435b807e0d6a4a5c4531d05137630e84dc922f08a412a47a780621e9a47cc56b23a923ce2469296919f121ca37400d836a0032452c225124504c611281309137066c6f2485d81da3a1242dc03b1de120ce1728dfe904b062447c482389fa23ca169c20305a50b6e0fe82da9043023468941eb845607aa40cc05f16d1118e25184628feb186498247df8c3e290a3e7c68112a11e9e00f8f768f47187498247978c420afa3b9c31f26751dc61e484f88edb040c419474d80a23f9a3a5c0ef22b11d2610b8ea6853f0a7c14e832f059a32223a1c48f08d231dc3e790788e830ae4758473d8aaa3e9239dc18d1fc91cce3378caa82ff05fc58e841508221034663417f82fe1ccc20d841719a11cce78f841d198505fe0bf8f208e634c6c774472f8cda19d4149472b82a2052463e42a185d20a822c5c58b05951b561c686d48de30e5c2dc86730b4213e48ee935c8d6f163c2cb86b68ddb4dbc9c646e9885231c2373c2291f710bee26982fa8db30a5c13645cb8d1e0fbc2e546d586263f5a35cc56703962072355c13527dd19ae24f801082ff05fc7a045af8fb61ed42d786a724f10a8e15183808c7b467c65846359c1e369c0c58cbe8c67164c31385c680ff167403f4631812241ba314c48b2459074e1b0836305d2074a307cdf51b1e062c64545e79c9e0dd472942a385d20a8a2efc6a306261ff2259c4870965177602183e10dce02822e9c8030d521f7c3ad85d28bb718843ed87530ba73f842d745cf80ca19cc8fa45cda502478a2c5c2c704e9161e88486168af3132c3408ff8800b121c002455384220912276c19109d914de2c7868b0cd512be269845702ba13e2200c59d00c90ff66868db087970f2c1ff43f98bf632d2060c52b0f7e1f0c3c7872107e6031c060824487ef124c27e83f307e33f6c29543c58f221b4c1f980c100e90e861c6839b165d0e7624c845c86b7106c467906b17ed0d5e0c98dfb2022448a1a8c11b0ded0d36247923e8687081c02682048563096c39e82b0867f2dbc1c042fd8c3e186c61742eb8246079216dc12304460792169c1030537013405c42938796100a148ca7715050a3ea0f8c2a810f012c043428b861a416213ec63b229d09ae019802302a5097e61e825f0a4e2f12134c49908ee1182133c0990946494212fcc3d17e1097649f93f9125106ae337867706c106066f5861282ff2c7420c8cd282f318949554175899e50220b0c2fb2745045637c8142819f19b42dc40c9867a13fc3fc40c387360c4c0b2852124d9020e1ca93b880ef146403b407fa402037203ed29901b901de26583df0ad213a2039d1e7223a0c1c9cf406986960ec2032c4570c2d018e4cf856b17ad01867ba84f880734eec5eb402b88f211fc012c107016d0076058847e80230bb492a400f81f606aa006c04922f5002607e9178800f001c8ce80070192509c67d82d3001a33da003c01d000e00244e380248013003c67b801118820a940048cf2804b001c008800f003a0454012802b19d50026003800919e1003e003806919fe007406a80d30106044c8328d03090a342c68083c7225e3422004c263003a034c14e8d09259a175c7da8cfe800f0024003942719e5001e01c802519d600740088c41000e062c677833f001e1b4403e400f802231040038039003a03ac02b902528d21f640618064800f018467b803900120094675801d00223104a348007043e08446838cef067e003c36886db204a1ecc0318cff266e342c6e9832f00cb402467a4063803a0094675821119de0cfc10f8d07042e33b401c80111882018c31a8cfc80c700740128ceb042233bc19f80110ee23102007c01d004a33ac1088cef001e0cfa003c06119ee00e40128ceb003a03ac06a80111882015c3ec9051205a) (ReplayFast.packedGroup 6 0x126c1e54d47846a03a23f5c7eb25dd05b62b3816c9257148428c892a9a8715ac8f74d338ae6133c28c856302722152696c15109e933460ed8cd09a37052401b4c2f82920182570c69d0d3e30ba564c4cb028249da548c56b133125ae4b5856d165107e60fc82c09503061477a4a73970615cc5c047f9816a081a1bcc39b1ef641743fc856f14e60de23b0c1650ae61d823b2cd1b0eca15bc539c1c918fd0e865398a8114e60e845644a7395c20e345398a909a574b941b34d2992fa15b45ba4d1f81a63e6268ecd1d1a3e11ac2348d289a3f3b742398d2a9a3b34b4779846f1dbd344e29c84fa80bf33f41b140198032017a681c0191a05334e00c8cd28edf00643b7474d80321d324a8c01912a132a600c8ca88bdf00642f7472b80321caa335c0190cd51bc600c86f08ddb006437645878032161a133c01904cd31f600c8c7c84fb006413e4d0f8032410a008c0190021018600c80609a1b00648754d0b803250c2684c0192161341e00c91da9a0b00649af4d0180324ea2672c01919c9283600c8a0c99ff006499142f780320bda27ac01909e933f600c8e8c99f700649c64cf98032433a67bc0192375335e00c8fa081d300640744037803200da5bcc0191ee924765bc93d51239333e3108cda995b2d943094ca7a32a1572652c019016a486c993899119ca0822651c3b718e30bc49534c5981fe407a625c69d171d2f2e00c91f503be115c7e784c304fa185223ec01923ea07848f484570b0e18547d084c3014e11f25cdd3a10c2d2e460ee838496ff013427c40bd817a013c42744e196fe13845c84b738cf22d9600c910892f72dcc0a0897a96871a847c44b1f8d22101a578c0b5059120f614b8d468f8f50ec0bd4707877e0f8235bc40f1c3d178e24383f28bc314f422e45d78c3642222cac6a1163d15461858c708a7702fc03a44f7994a329c65643e5a65e19cc8f443378b2a1ada19ac387070a19d418e823521e2184a14fc4d31ef102160428cdf107a3d12042c337239e335a024c0490109001e00381f303e2353a003c00703de347a0dcc997131e15cc4d0405f812e4442016c04b04c6017c04280d324c600b419a947c831b3cd47a5840b1eb900b6025826300be021406992630bae012c02f808501a6498c131802d18b2012c02f808501a6498c13190ba82bf1544251815880bf33e402f85e103662e6c0af82630bc633140eb853a82db072c840405f9736057c131804b1a02331414e81d701a6408c02f9193037e14ea02fc263009609e42fd83e5031a12545cd829f0a02098c6808deb198a012c14e80d3204609e4955818301b20cbc204805f194639042cf91db022e05b43848799097e237c8a8923b1e5106361f28d01198a012c131829d01a6408c0c182cd065e075c6258b9b02be13dc13982b70f8e14ec651818d0372109c3838e171d723c243a780fb05fd1f1e21983351e3e3ae47848d651d22122c07f811919f513de025826304f213dc2fd818d853e3404662804b04c60a74069902304f2060c06c832f03ae2e6c0af805f0a76328c0dc84271c82476c08b818d02d2087470844f7853e098c6808deb198a012c14e80d3204609e4955818301ce038c06c81d718962e6c0af805f0e02403c6828427208a33dc29d81b9199e3904339859f23b6045c09984bf247616248ca81ed224635646a68d7101f61cea1f2c29f04c634046f58cc500960a74069902304f24aac2d68183059a039c19781d718962e6c20484f708660cd43e38f471d9235d47888e9f1e4e03fc08c84e5008a087467d816919fa1c043c383e507ce0ef4233845e8f8f140457887c71e1a3b0474a8f31043a03fc048848724412bc67fa816f043a358a3e3c3bf0e021c243c3879907ca23ac6bd44f7853e098c6808deb198a012c14e80d3204609e495585ad0306039c06c832f03ae312c5cd815f0812017c67b853b0372333c720867323b613dc5b281170266072467f8d5b1c063b0476484e5077e140457887c707ee2f2c5b78b4299ff33fc7888d071c4533fe280816d0e021c243c3879911be33fc7868e1d1a0f0ed407d8e6499ff0efc41183e51af236142aa9308853f098c6808deb198a012c14e80d3204609e4955818301ce038c06c832f03ae312c5cd815f00be33e429d81b91c82167c8ed8b65022e33fc7688f1b1d523d34715821d012203ec14f84930b123d9267fc437053a0b3407380e3097e48ec2c48cff1d9e3d8c7148f4b0a12125c07d903e84bf121423584b12122028a12ec25f04b92e6e13185e119f22e6ca3e82630096017c662829d02e609e406c91db1c8114ee29d8e409a0333e42f14b9b99f2098c5cd843128fa098c6804b9b99f2098ca3e85e119f2341421384bd097e098c6258cc5053a075c6f580e30b120364025805f04e609e472092ab17360b1c339859f0a7632043b7845f037206cc56c8d8d1a12341c6ca4d099b76371c6cc8dad1b9613f41da8b489a0f341c6148dc90d5a4fac6d58da909ca350a683c6051b7d341667c8ca384c610dc651865728fa499a67cc5fb19f11dbe4a884f6874708641d183750ede1c340e843e589ca01141f24d038cf2334e26d84d9006d178e131947c87fb34341fe8d031a1d1786025902301a6498c13185e30baf175c2f08e408bc7334c19a85e299a737a4025902301a6498c1318cd29a0711cc6de4cd399a6)) (q (ReplayFast.packedGroup 6 0x338e22a861699bf128c30a4ccda7b6156a65cc28f1dfd323692b8c24957f14845cf489d8132025468e889c9243323455f47318e62248265bd211259e47b2630d3131ad2103c6b74c5d98ba3182655cd772576359a649cc931956106c20b8cde9957333420e8f2e99273cd47ae841919c51d861cd83130ec131f67d3924d23d9318e63e8c8a97572e945e185731755147e655938f0a3d2cee2c08b3a831f39740c78d8e92df318c4b74c8d991a324c20d8e68991b107420b8c8c992b39c4735840b1ce931f672b84131cb5300e7d385d523d920de665883719a92cee4bc8efe9653184c30a809916c92afe64a8e6b083239d2541d24d07a129ce8d382a51cd6103c738497994e62e3a123c0f5048d1cc675d8d9e8c0b3d4c79e86051d391af639886bd267232da28fc93f0a3e2fc24b9c67507a125be4b78ee08d7b4c3c35e43b381ce0eca4b7ccb9081e3baa1b1c1d706c51f8e3f1869692af255c282496b92f225ac541856d12de16cc4b94ab7956e15942b68996956f26042b38ba695072d04599899b965216cc59d4957925a286c9aa804f00c240e405b80d5020e35fa2c9c5930c4e452c27e85c483f31a9c84d82f503f125564cd856718051d669158c7d1a15149e57c8a8320f909ce7f68ab71a861d644aa8fed0a4e2afc4ab8dbb04e609ea4abc51512ae484c70dc95b0ace2ab255fcd430eb225547f6869b10161d4c55f8dbb1c42386c6dd4abf9fda1a6c4058753157e38844ad83290ace04d48fe8aac9c5f24b428285bd028e053c6834e21804e41ec53c4abf925a202c3a990391a8a2afa6a1c7590d4e3fb432d8ab292af4d347b547598eb2255c4aa8fed153e2a946a18c2f12b51d667f689570eb214547b58dbf8bf648523accfed12aa255c496869f0d8e18744fe90390eb22afe710850492af3fb434f8ab30c32255a4aacfed0a4e38bc6e08dbf229a4d340a68a1b12aa07240ee8f6b150a29e455f8aba9c5f3fb454c869f0c36255a715d3690d2d38a65ea856b1339388e28290391c4309c40304e1f9b72322a271c4e317a1387665480dc9c332f442b18c00917349c445c4e118ad228ca706d201097e245c2d09035090130be06e8273a40212fc48b85a11fe24c9c1394715899e1c521c9cbd11b02266219ec14d14d626d44a841678726059c19e4a7197d614745c349f7925a40e46b249b99b9a10e24dbc69f1f6d26d619182eb870e2d34175495589a6255463f45278a4e3fb44894957a6d24222293c5271fda14845524947931e159c5f245278a4e268c55b45279346244c4ab89a30a4e26d44db869b10161d4c4dc8c33128d255e4da89a312ae04ec19449b58a4e268c4da49b98d3620543bf88110e6a0bd484d82ab03220ca24dac02714e226d434d88150efe204439a880b0ea60ca483d89f705ea30bc84d49b5936a17344dc4a718d36202c3a9907b004e29c2617c1910555149e70c89a3185e149c1b782511c1a08fc4ad4e0d9c1238447064c2f93462a12293ce19134649cc61785271c3737049cd80dc9c33268c55985910c324ac270bcfa5003538462fd8538985f03742fd891719521fdc1388c2e9b4336847144e0f8c362842540c0fd1501381e4cc936716b500b6219802c937b1a044de450f8d0e143a3a0c0ed0e8115fe244857e93f703f44fd400581ea001248bc5fb0b7d20f62d3883c8f4f044448b46b980661e9a064c68701911a8e35186b89c07121492446b580b21ad2314c2d50c51343604a8d0c86a306541a84009842a00222bfc2150afd34269cc8d089b670b7c6d949fb890e27ea37bc1950ded32be1528cae9c031a8c9414935926a297a3efc5690fbd37fe49686f09a034e646804b899dca3bbc2058efc967b2cf42b6897492f325e42b68b4080a702c40294ad19812159c4d045a5933a15b45d845278a4e244c5c48a9e87f716941fd84d915a137be2b493ce85330a644e94deb826a47f26f4cbd30ad6266a6f2c14109d5377e4cc856718012a9e3408683154d376e11690f09ba72de42f6815300c117b629884f2805b109c01685ec9b9f4e1c60d4a8783be2a1c2ae8677060d2a1e0ef855e94fb29f45434dcb88460f42293c9130a4e2a7a6e4cff1278a48026e3c69f185127ae02789ea9b832a642b48a9e9b7f256c2b68a989b7736ec54f4a9195222f426d5c4bf20c2484c6d54d919b220b12515c56b028213ba511cdbf1446186c5154dbf8c3a188c5bb46618cfa1ac2274c66109d136f62b589a09b7715ac4ad4db1947a158c5274cff99fe082a668c173028a33426d6c31d269d36ae7e0843685c70a7417182c49b53186c66d4da7a6f2262a4f5c0b720a627aa6d1cdcd08f136664cd856d175d36569ec801a9b234e5c1634d8d997235840c88e088a170e5c28585b9139f16844a84933898612ec074492b81aa039412947eb925624cc5e3460b871e4d621b0c7eb1aad09de01a802304ed0d7e3058c0082bb134c0ae42998ad2273a0bbc69106be0d8414c817721c9362626986788387070c1a481c69b0f484c2c04d858e5613e26c1cb791a1534b669684fa898b12f426280e89aff119423c4d7b837a06941b14d79a22610ea6bac3a5074e03a26b8c35f06c60e948bb4d6589e6357e26a8d5e9ac716042c4822f0abd357e4a884fa9ab713542794d5992a213e2679c2c519e60b1a6a7c5631611353693e8bf28797) (q (ReplayFast.packedGroup 6 0x97c02a83f91759097e02a83f904be49d41bc868105fa42221bcc05507f2097c93a92db17e90bf634e83f900aa307a136c32304d9097e1bc862307f201544a4896116ce0bf418e83f900aa2ee432e82c50702225c12f496180aa0fe418e8b5b210620543bf89a907f2015452c494980aa0fe4409cb5b183e420c4d6899886f3204c139862307f201544a483790cba29621bcc05507f2266460f8aa7168e0de434a851515660c2c5888beb01921d443bc9287254604d40f7920706be2dba064cf7b0eba03221bccb47101225847bd8fdf06be0de458849ad962225b640588150ea61d9c3bf852692c320543bf880b0ece1d4c2938a7a929301541fc8393912e0e4a409c05507f22d6a2d0c96d16622ccc4098b4087f3196c801861917620fe42d0865d18f516862d090031769168680189612106202c3a988150efe1d9c5738527166d0fe68018bb52726400c1fc80550cfa420c96d88150c421dfc2d09083102a1dfc40587670ea625844d6852715cd168618e8949144616844d4c38113520b12511cb31028244924a4c96d12920e041628a1d871627e617886c8935b2cc489c8aca92c3420c405875320f625824cec09d254925662d18d0a87f3437c80183f91fda2a721fcd00321064b6c40583f90ea631541399125266226744ac81411525267632e8a748e2b163c38a499b81c639924c9cb0923fa2bd24b5c93913324a2455948138282204a421d2c30cb2198c73c46d9861a210a136c5ab04d9169e2d386d882ef0c840bb49638d4245fa4a6d38519fd23ce07e8f94913b0f0470148438ad62b22376c0970dd920ae0828d0c8fff088c63f45798a464d421fcc3f90af227e2361c56923a519768208e6b003e008c8fe85b50cea175e94883868b6b185c67a845c8b4b0c1c2c445a18c3e28bc8928141129115e6341905687bf0f7c2da43f998aa27e21ebc4590035021604281bf17110b8e35e889c823b15a429183d70239015692e891701ba015212fc38b05e213420b9c31d03b205140b98f81026507e6079825e80ab015453e891703f214541718bbd0d2e202c40a87530ece1dfc5f9938f105615e48ab85bd10d619cc2cf876e85c707e448b884f26e22fcc34b869d10164d0430d90fb211234a428e898e83f3213c0fc93711b6a2ed42eb8c2883f34dc434a88150efe20443f3880b0ece1d4c48b884f0b7a07e417188430b490b8e96d83f916723a3447983ce83f316f42cf85a10cda19d442781f914fa4dc434a88090f7a015448b915705c613a41fc8d2b0d860e2c32e925b0ffd23ce0e48af88b4b2ec42d28ae70a4e2602421c8150efe202c3b387530c36210c58a85271339210e30d8b5e8d871a9c30d8c0502ea2fba32ec6c316ed169630d899b15ed13a690991fd12a214e20fcc84f122e4dc434a88110fce202c32e88150efe1d1451193c925b616949758d990b6607e427446c397762ea4a0d8ba28cbb4dc432e92db12d62cf232ecafb1c1e28722bcc5790a3a2b74293897c8af32bfc293898e83f307e44c744e9929a28c4526856d20410fe655b9020823b047440586950cb2197208ec7b509d101569c980551f522f741fc92db278e4f3c28c861b17dd01569b8939300aa213c9e38c3080ab4dc434b88092726213c61886a51326132c48b85bd0a66163439786c31086047402a8962823b202c3da8fc90b7a167c2bc804514fa0c746ca81750239210e9c98bb526a2186c4d6411d8af204745a5861b26a20c3c42288431c8a23cc7244b4ba6a226724c9c9930c362e7a4c9d35113252bde5a5861b1665258e4b1857912ce186c57b4963a6a2258a618d08720421a7c618935113591d8e07387629d23134c8fe91991999074e33981d297e72fcc5c746d9863e1b62511ca231d212fce28e8bf29d2b08cc63f4e938b2a28ca2ebc69f0bad0b2e08582ca94fb213c13943a181ca078c2b0429187563b4c775829107420fbc53e4e91989634a43634d898d263622274c4e90fe134ae695838288f7194c23d45998a4616624fcc61f0c4227e2746d0af15cd3a2e52e861914b1341e398864502fd2c3e6838d0288872bb42218b0e9d1319e41368b78980712fc21c4b57967e2db42218b5691e70f0c92088f28d9b1a0c18986cc8bef17dc6014e859b9a10da4abd1fd12ad3a0e9748bd49ceb341c9004e7197ae0f7c5d943cd879a2e52270c40515990f661ec84e09cdb184c30a85a908b939ae820804d059100969aa804d004a02dc23c80d52611399613e861297732b045dc4e41806e116c2c346b7a4e21ada710c58f0b8d36f66de8bd8937326e423c4bc7899a2f1a6e3cd7716d136ee107811f039e1c446774d9f8ad22bd26bfc23f129d2c1e30f86a894ef2c1c53b4d778392173a6b7cd6f133d2ee65dc862314c9305e34e86a1182d31ee310861f14651ade5b28d888be331ec2f884190d6d338e2b7862507c92f6e1c08b4d07612b0e5b6839515852ede6888cd30ab52e760ee84d908b6157a5ccd425164d2b36337866d07a125ce33b8972955716a46714a7796322d8c1c68aba85232aac148839b14ee2b3251fc69d27bd06360c68b991e5e10447924a2f947e187c3108a2e9733105c2068f4487b30f645ce8bda947f28fc3118b98973b0f5c1ed8bb687b30f641ed8b9c9adf08fc5b04d69a31a09f45944d67a59e484430a4d438d3a371a65cc5811971) (ReplayFast.packedGroup 6 0x45043bd462d962e0f961c6862c80fb297c0318db116722b2c5028a1914c20e3c474856f075a189484183e5101629743ed862714b601f49a38a5891d3297c0318db116722b2c5028c39143115a62b48b36900f09bc1388b0e8e6f367c57346b19a9e2bd2031c73711d22a44064806287371a241cd86b1105a1d9c6bb880691d31cdc9c988e900c6100413947378e6e2a4486f80628e6f23a49c984011c521cdc8718de88e6f018c6de8627075a0e2c90e897085130cb417a877f0e6e4ee484d82ab0322084c1444c2195ee503c610938a8a2f145c98a4335866a362a64fcc9f08c61852578caf1254e336432586551fe232b25afc37116bd18b6316813520fa1d4c3bd8ca28c5b02d490d8209047218b26c9c38f016a364c3bd87530ece41f498c80de9b2750a411c87f9039242526c2c1e11c81357e06e86f18bf61bc2563c0f52035290e4f8871514851a363468685158d24362aa890c869b0f04237834d27fa02826a3c49d1a8d04ce33986750265333e0108eb6995f02448b04c0f8e3e1c3408f81cf0eeb14f42c046ad85c2125c85f86ad0ee927560a88b789367480429c4945819227544a28ccf136529463548a5121112e564a4845c970b1d4c95b44dd85ea1374883907a93f30e2c4fc8cf286d713f42848dc486830d041b54b2d8c36181a56fc77f0eb61dac2934a7584e2340252bcc6f0035209e5968b85172a25fc56f81cb21291cae138826f006d087608c8333104e05a410e8e148667046419944f59b4e267a12dc48904b512ce08193968317062c79b43fb8f6612ca180c54104e61a441fd91fd0a820c041fd8c1521be13d430c86798c3e2ec227ad0d70d8d0fee2a0827307f613cc26a814d02a20dc45af829724e613d21fdc54104e605341b884f10b5a0fec4a493a30bf238f21fdc4f1029a49cc0a8872b1a150c062a0830109a649c48ee82730cf2342c1fd93a28cf30c04938872b23f90c061808673115a3612180c3010cf212fc9d14679a3520c048ee87150ee629d428a86791a160c2450d81351b2e1a6a180c5410b5a19dc1808ff123521c545bc829714ae2ac69f490da94af3fc48d48b7915b609d42d3430189aa19dc2a084bf079612ec232801d060224b45bc43018e2a295c14b86450601170e7b28f571cee3d247668ce10922170c65749df981e2ac414389de9ab3037413a4d49870e19d430b4d2d84de2aac4a88e229a33167495591371556340467d82ed17b534362ea924c99ff121423490788967102c2594ce386fe48ca249c6ff0f1e1424249920f08891cc664983cb0e610b2e88982cb011106ae07490a3044e06aa394c0ed1eb21ca2668c387214132ee10582090446375a029c15100a514de3ad853698c3415c1964c5d886a13ca61accbb1c16397c7828eed01ea36ca5afc66f16bd30c62788438925f395c2498e5e85af4284163425b84b60b5c3184007800e37540038d191a9122ae14e8d9301a636420ebc1d70701104e20988aa906f1fdc4978036882720dc20984191e453046339913716f11cce3998ac88ad715ac6f24bbd816e013c2df4bbba28a373420183c90ab12ee66e68dd108f1273e2fd920126960e5c4e74ba38b3a4cba397c72f0b710606131818080bf012c0d4805e972724cc24042498d2209225c4c43f0b0d2dde36289b893b710fc5a149d393a6158c4ed46d992fa2e0456e86d916f52dce6308c5c96df09ac50d47ff8a72147c7b1428185023f7a373c6e70ffd2d7e33986771df52d2e4478e9516111496292930a968f477417b4963899e258a5a0cd5b1a592cf61908cd09673384451e4a8389aa2a0a599cd7517252cc61e68c349613134c6664afba79e2e5a124d0370242092257cc4511ae92bde9d88b4495970ea4013494b89a6252c8fe91a50ee62542008cb290c2e129400848599b721bbc08684808c7f3a1423c415990b2185c31f81588c83038c07286409297134c4a587731ab12a0e634845515052b261d781aa8ad315a45a24145803e076c0a293cc8e2b032438a8ac90caa4a9a564c0c9264e1c561398ac90a82032413983a91c561c544044ac98b5a0eac1b4827514ee38da55dc45508f11c567df871514c129f63a987670d5529ee22a8036875347dc33983a8898313047fb4a759ab613d2526c15127e527fe5bc8b728a373efc28d47158d3a1c521d4c457265e38d454383a8929300d48e546aba0fa1aac06f482b8c423eaa2f6c5311abe17b2364c4510c290a4616282c9155602540598cfb1a022d6441540c9929216b414889ff2526032413986ed071615049d3869710161d4c5558a4d0d920bc416282c7009e3fb467d8abb1c362ab40ba8aa48ddb2aac6608381070a192c3764a4d98aa2a124ffc291149a2aec53b89a1163227fc6044a4da106288e405875326660c9a4ffc1cb1ef926a616489a9016633ea148c0c904e6457c22b829109a647648fa822f19da09f430a429184e6032414884bf1f9d0a46064827308ae454c4b0894b1f5214cc2018369052127f69928ce31bd925264d6894918221a5c405875318aa27f24d6cfbf14c1252633e8683129125868af847c8e2b296c4fe8a490e2a293a4a4cfbf13fd11f622b8617173619cc23e459988ae134c8ec91f5045e4eba1fcca4f0ace253a1bcc3db0b310bf601981e48193400c54c8c550ea2268c1858b37176a0e540648b9e80ab)))) (q (q (ReplayFast.packedGroup 6 0x37744978e5f03da08c4729821501ea015c0898e53042a03d402b806703a1020e033823901050316033823903f2183a004c067047201f472f81911aa6183c07a81830cee19c40628d2100760a6419783531caa0b3c16c8e57125e002472f821501ea07c47298e5f00ae04ac089ce4f05ba044a16cc12102f6223c06b8ddd03e20d3472c83c70e9a38b2167ce550076019c204929f08323e9c72d9133111e39641358ddd03da0d3214cc067047206446a9910f0c1d04ae72a8e53011a015c8a8879305b24142062c067047201f40c88d530c1e03d402b8183018a04ac84241d19cae393c7de8359002a1e4c94f83f2825708ac6ee808f0462394c02680951cbe0854090832f063a0c7c67e8153077a07b45db8e4f05ba0dd40898afd0a8a39641e38e57125e4a7c360411386ea023c2b88375011e07441d190291a81031633a86710189043ea0080a0821b04ac098410b88e60426a0089c4818b060c3e3860e80fb37d40868c8a800333b472f80011cae0314690810b1bea0424645810f1ca201f472d8489022603ac14c84b10f5a1b7c144c289102d0a6603e82f91cb5042e046805d00fa396c08988f3021601f472d8489022603ac14c87af06250a660338239022603448348298818b000472b8e5f00fa396c244811301d612dc0818df50202322c02e807d1cb6122408980eb0f560b3c1bb40018002031469082cf820a0b3a062ce5f00020314085cc8b02160b3e1678e50818b031408980eb059e39440878df50736354c0c881f5227e21721cdc07d1cb6122408980eb22de019c08980d110ba060c862860e859f0b3c72740a3a83a216a000c07d1cb6397c24480011a42040408281031ca2028c64580571bea01f472d8489022603ac3d583778006331c0c1860f0013223c6ee400380ae1ebc3d590690012000c03a40a3822601f49b58e5a800301f472d8e5f0912044c075808d0002363c02c821f0fb20dda000c07d1cb6397c24480eb01aa034c06680011bea0424a2e8c8b00ae0e6c6638ddd191600ec728811300fa396c07581f910ba1b4c36f82f9014507e60c1888e8003023403e8e5b1cbe1224089839b0012015c0008c8b021639442718e59051207e2271c05719163e9c26ec42d1cc10e6e089807d1cb603ac1bbc7ab062712c417cc4731ca9044e03e8e5b02260af672e84171ca9044e73082bd081234347318e5500fa396c24580eb0832322c08081091a4237d423984b502250af603e82b99cb6395c2058e54855b083c1088ddd1bee363a0bcc1a91b1d044e6288e2d1aa606d47e1407d80fa1924731410d8306183c0c890ad1aa501f603e81111bea08540838d21021a322c24b81131ca20b540bc8e5d1caa015c7b490691cc210bc06882ad253e38b489d8fa71cb21c9c15b8ffc855b322c6fa829990ba020e0c1860f0322020a0bcce550226394416a810d1916015c0838d21007602340888df501d6106c5fb86d102f2397c24b82150fb105e6089810d020e34840888df51caa322c01d841b17ee1b4c36f8e5102f237740f8829882f31b4c36f86d11caa044c72882d5021a322c02b81071a4200ec04681111bea03ac0bc87d90422363c051846f1cb222d40f682998e82393a051c0a305130ae47274179892239642aa8fba810743146a9407d99da397a031c27313d100e60318289065e00e4139807d057a2d82031c06300fa0adc01c802705120cbc1398b1680730a64144832f00fa0adc0318083159605e470c8715007105e603f806281070a641448063010605e4156839b00fe307a156c4dd02f3020c144807d15ee4e2c3588e19071a1a244e982f502f24bca041c289065e01f403181ed09c62bdc9c586b1071a1a24189808306ee2da404882ad18f2308462a875505f21d449f68bdf1fba1d7424b854300b2304c36a93f681072bdc144807d0ece1dec04189d289c70a2414c807d08ae454c26e839b16c630946e387690fba33a21cdc4570736189430a44dd85120a6403e8acf137e2c6404192f113f90a26144829900fa0adc031856909c613722b4c0dd097e372448b44e380c60a6403e82b71596138c031829900fa0adc5658569162e5104186880f0f4607242e78c268ad33efc03e44e39622307498384e30b99137603e8c2b1f7e307a1f2c5fb01b90a264e9803915ee0a64233807d00c607b414442bd984e13744f442898d4e0bd41448697118e197c19387570e6a1d1c15382ab057a0b0464e803b0e510a2617a86a7101620543a2875305120b0214cc29907ca370214cc07d0ad20a6417a926900c62df4898873707162e421f2c56924d2018c316880b102a1d4c3bf832d20f604d41b0873680fb018c03e8a0124d20f944748d570fe60e2c414856f1b1523a603e873700fa4a04316ca010d2e1a6c3408def17890f9603e92690a7a15a4500806303da09cc6e085ff0d061a5c40588090ece1d7419a8737071a1b347b78b6901c236ec789433583ba0cd203ec07d07ca23a438a806316c22ae43168ab900720f9403183a921f2309a474c07d12e22d8452c88e9162d29666158b611b26018a4b8c07d21be0f960318c2f16b630741f28a5912e22c4252cc063185e38640ee8d570ff2307c1c58239187925c60318c2f112e50521f2c063185e30745ad8e1904e62acc1d483e5162123a6500803900c607748ff8d570ff204d41c582390772) (ReplayFast.packedGroup 6 0x102400480010212397c24481631bea00346c7808119163cdc1ad86db03da1ecc0c39078801b085407e8489001213fc006857f0af614f40858ddd023e330c39d870903da1ecc0c384b082170024091810b030e0794258822d0f5e1ad47298703073e05ba085c1ed0402042c690400d81fa00243e987d70f621c94258800d0aa5058e72d81091cbe12240028e5d001200040b18d8f09fe061410f8ddd03fa0b6c111853d049e15ec0d687d1191641a479b41858212397c0028e5d1cb6058c6c784ff0012330c7d986d71e6e322c0d6893082c700040cc82250102093c0c28c8a8213058c6fa90cb000200140b18df50452396c64581850212093a0b1c005009200040b18d8f0466020497a843882c7396c07e818b030e012420481630f5e12e20b1ce5b000a39740b18c8b00921e4c47584dd1cad062e1088e5b001207b46fd871f0dbe27146908201181e37720b1ce5b01fa012420480091e6e1b5c36d87230f66154c0f6818709710016024800502c500360f68186800b00340cf8d8f036237d472d81b5191600142848e5f090e03f402484090012000461f8e55007e3cdc1df91ab0da21b4c36d90690dfe1ecc8b58d21031637741008c6f08f20a6a0c5c0050a0e1434108805701fa023c08f90b50d760c542cb87fd0f061d7c436833a830f0004233847305363482006c00d0a69061600481ed040639fc6904155836a2b52084c5810a7a00246458f370da21e0463b8e590946424c5048588809300347d4937c801b0124645803b1cb604240068e571caa002479b86db0f6633fc0aa404982120004024400d801a397401d8e5b082204245c084fd1b0e397a084c00d1cba00ec72d8e611caa484c0c38e570872061428081090336363a0c3c009085a322c79b86db0f6633fc72c8dcd1f2617542338e63091641e20c2c00d1caa39842048e5d0076396c26f8009030e395c2168c8b030a3cda0c3ce550812003472e803b1cb6137c00483f1119d061636b87c50a55049e2449170821313f42808e5f215a363a006c03b1cb6137c0008e55024e14c40848467001a4324645400d801a002401f8f370da61e1c3838163825a395a093c16308ce049a0b1c03b1cb6395400684df001206140da8162830b00ec72d8e55001a137c004800115aa058e645803f1e6e1b4c3c3870707c2395c1e081559f4e3962006c0010816106472b800d1915042672a803b1cb6137c0048127081204b472b83bf02aa058c645803f02123cda0b1c531000243220aace550a6200042398d2105a6013414d8df503da08046ee81552046322a0aac20f01fa002489f8f36825b10a473041279caa00ec72d84df001200040938e57001a3e9c6458e59083200fc095cf3708d20f0408441279caa00ec72d84df0002102c1df8539029a067c0d881b50536363c6fa8c8b1a4200fc0c5847302134bf436940a38caa394203ec4151fb2217201dc64f1cc100260048df50212322c01d807c813f1934728403b801237d40c1803b04a1010e3228e628077049c0f680a31a420424645803b01da015c04680431cb600246fa81831cc219143298e631ca20b54095809f0dba416c3d3820d24f6397a095c2b71ab238b2093c0431cb6043e2178e608213010c72d81831c9600246fa81092196354a086c15702a6049c27941099cba00246fa818921d2363a051c0091bea028c1018d530212322c0c38d8f032a397402188a51cb504260048df5014607fc1018d530086396c0c192d5086239740c48de71b1d028e0048df503060004127902f191600246fa8183044a363c0c391911aa5010e0048df50306094402180091bea060c00082031aa6028c64581871c26363a051d02f0087010c72a4089911e363a03ece5d031e065464d8d5280a303cc08740438306000402184090832022464540439a4200246fa81830086014406b8c5680a300246fa807d08e603cc02882b72802465a028c0091bea01f423980f300a207b40844051830600241268df4808704ac6458d211ca201443c4812b19163944690804300a311cc370828880873944645805708e6010c04680091bea1e4c834885b014638cc0868d5300a204b40aa8e571936015c6c7818f0852058c3148d0d1cc5058e0b18b8082ab354c0048df503060efc24383f50e0e233c1f1868b09be163c0aa8c9b0b5e07f46c787e51bba085c3148e20825b354c02b8033022e04840918d8f031e377410b86291cc61ba472b83bf090e0fd438388cf07c61a2c19b8e210b5e1f92086c0091bea06540c38e5d1b1e061472b8429021a04c4019812d0bb2100a0c2c3bf07c616b466c8130825734840958e6082fb04c46c7412b830600040448435085a39746248e5680fb122c2448e63141a397a004c18300020024645807d1b1e06148648d52818b11cc2ee407d8306223c0048c8b0306000403e8d530326031472e4113800203168b38e551bba354c0f790ab01061024218842b1cb624bc07e810b22263482041c001011101f60048c8b00020202004c2390306019c0c881970c1e354c72e812100fa397c004808302fa05ec447824901ca37746e684051caa396421185450e86396a041c067047201f472f81911aa6183c09080f50306395c0628ddd0106044c0ab84df18fe395494f803f077e054c135804d1a4207c41a685dd08e63964233839d1cb5044e090817d065e)) (q (ReplayFast.packedGroup 6 0x2e423384771cb639544678f5f112103060288e5f1cba395c0028d53001a377408d800903da061472a406d80a2397c21f8c8b00da042407b80a31cb502fe6c78083a0ea37d2028c0510086348405f80b5000a354c0068ddd0002020c0f780c08107010c6908051017e02d472a8001010603066fa8d1f04cd02fe0028d531cba010c69080511caa139402284771cb6105c233800d1bba046c0048001017e02dc0f691230dfa1e341f385ad04ea38b2028c0431a42014405fc04f1c59014672a815f094600146a9800d1bba046c0218d211cba002400080b903da448c37a870b010637d402884610d720f3c29e81cf017e085c10c86f71b1e394c64591492205020e0028d531cba00346ee811b0012448c37c820f06ae396c0418233031d01462ff81ed02be128c6ee8099000a000410282291c9e45747298cd7199a39b200bc325070d00360218d21013200040068e5f0946155411780e9002e07b41f681e70062007c019812f016e1cf41c08cd705ca4aac67940178182396c72e80431a42003472f84a30aaa395420b80051aa61394022822f00020264074800900a2363c08c91230dea1bf439c878f0f1a23ac72b8f93261a119c1f0801701fe31d40ff8a811be903fe2ff82cd06e60ad47274051801a397c11785550946010c6908099000222d409481eb00a23fec0ce8d75274901460218d21001a397c45a81ff1bea15540f581291caa000404c80c11cb63974023805108ce03fc39e8d0119ae2ca207fc417000a354c2728045077a0f1c1f08e570f121ebc4fd405180863484023800d1cbe155409484a3045e02642309073195900360608e5b0086348472e8009001a03fc0ff8df5042a03f412287250f66014473940ff801a39740028d531caa13ec272898a801b010c690843f0182396c08480471cba122404c80051aa6002400081ed1902119c72a804509ca105c00684b10f5e1e4c38187890f86208c41283e107ce14bc72b8d8f077a032425091a3163e33f46b8400d8182396c0218d2103da03fc0064109991603e403640c18086348421f800108ee042472f80c103da3204645806d01ea3ffc6fa40c1822a155c0218d210212397c23b8e5d01824bfc1118c811bea322c1ad8e548183045400292070002010c69084771cba354c68780c1272e395402a84e51319030608a80431a42042472f84770932397404c843f03fe2b646fa82150182117c0938c8b01ea01b2093c5ff059a011c05d8037056e09646758e4f0566289c0ca40c1800a354c00483bd078e395472b84e5081a13f40604115808634840848e5f08ee126472e80051aa600247c9845d1caa395c1de84e5081a0fda084c4770aaa08bc48682690b5241cc3094043808637d40938e5f023e010c6fa81271cbe00146a981f5002a39740c7823301061be40cd40838e42065a021ce5d000a354c0218c8b01da020c6ee81f30325020e21f8043022a15f472f404380860f1c7c780431caa128472e80051aa6396c00a847303da07cc6ee8f9d1b1e020c7cf8e5e810703cc24484ff03f1010e72a8e571cba04240418d8f0a0200146a98009081a07f40c592d91cc212540214109881204240c541fd89ca0fc20c5ce57000a354c0048e5b002a03cc0f681f31bba3e746c7857d1cbe121c24990d2810706840414127887e04540028d531cba0024077821503ea005412287211caa1e4c411818a822b322c076806c818b3e9c050c4251cc101b672e8e59000a354c645803d001201b40938e5a80db39740028d53191600f40048001093201b4263840900ea1b443c786ff0f3e20946c784991cba00146a980091caa13944118e5723363e4c90380a1038e24a2050c5ff0132000485182cd0c76398c24b844b0c5d01b60028d53007a0024000846708ee348472a841b021607b40fa81f31bea3ffc6ee4051882201b472b40159cb603cc0028d53008200240288e5d1caa105c27289c5018a1b8400a811480a307f472d80f3000a354c02080511cae10ac7d38e5908d6121425a80a080a3396c0028d530082121c72a8473081601420fece5b0012322c73f8e5483f302340028d530012000408c821f207a1abc166870100321b7c6288df483e300146a98ddd03e6322c07680091caa39fc1a88e5b1cba12640e8c10f218d06c60008254833311dc0cc8d210dc21b8c36f808d01de1c0c39181d11bba4f0c0d841d180121d2a0d8c1b1045e15547c841b19cae01740028d530012000472f892f042a022437586af059a363c1158d0e833f1264000810f098d066e0028d5303de046c0048e5d224639520ccc0051aa6119c23b8c511a41065e0008d0f000a354c387910b032e394417285e6832f083c0048c40832b002417382ed1ca2061c729418f800a354c0c78c8b01ea064e1a88e54831f00146c78d530236002472a91230dea1bfc5df818ba786395a0c3c0fb0485061641193e322450226284808902f313f428481791cb905be0028d53001208cc114822f1b1e37d46ee81ef0aa505ae79b90b719fd058e2539328807f00fc5fb411f98de3772085c85d01da45ca084c4331cc1001601d800480f3322c004807910ba32f471e90531a4102063c786ff07e600540b54005800a395203dcc8b009339cc001c21501fa00243d787b1000641a4391885d00f6091c69082f3001b38b48298e50800b001472e8e5b0092) (q (ReplayFast.packedGroup 6 0x146a9800120fe1f643a7871d0106348404a8047017607b40f780b71bba0adc11780e905ce0bfc72840bb8426000c72c80930fb21c7400481871bf6027e728864d1cb5020e10980051aa600240fa80c1030e027a01fc03f1ca9015e02b900717ed00fe0368e5305c2084c0218e5d0006396404980051aa60024272803f1916020c02c800b00ba363c72b80c51a4202ec07684691cb613ec213889e81db000c72c83c1000a354c022800907c21e143c587810df6111c0a1853d03da07bc9728ddc818b11bc3ce40838006396404980431cba01b4729821305c200fc64580051aa6020c05d8d2101de11bc7d786ea817710246dc40838006396404980431cba01b4729821305c200fc645808301fa03bc72d8d2119063982041c0031cb2024c10982e1007e322c1e080051aa61394022800920a21bac37c878920960f84233846f1a42320405d81ed056e448c00982371c9d00fe02b841b01ea401c01f406d8086397472f8239000639640028d53000201b424e8e4f1caa011427283c10106322c0e38057083603d401f86d10da641a43c0878707c211bc690809519ae398c6578e43041e084429e8ddd1b1e07ac0948d7522d9020e0368e61208a38b2036c0c11a42010c72d80fd1cbe0af4000809519ae398c0018e591c9e227472a40439cbe010c036808301da03040628c6281db020c72f806d000639640218e57091a017404980051aa6000424e84c708ce4a7c1568e610ca619147288e6301f60b5437586df18a203166dc8d208107020c72f40c1800a354c0fa8014810701b404180ef01ea387c6904083818212740018e590086395c24683c300da3954041871f0e021b4c0028d53008a01740498009000201d464582ad0dd60b340628d8f023205a4076809501d2351c1178e531bba0e4483340ed8002030424e800300da317a062c23303524392060c0031cb2010c72b848d078601b472a80830f5a396c07e923c81071e840018e590002020c72d849d098e119c3ba844681071e843ba8c7680db043c72a80031cb2010c72b80091cb603f42348e61086a322c79b83fb0db5010e0018e59000a002472a80431cb603f403684090856322c79b807b8db61ecc91e406d894e0ffc1e48005009313e42994043894e108c1ff800d8ee214ca001c0051aa600340218df5000634840fa801528f2000c69080431bea00146a981f5002a3954022800d0012067c233819919164a7c0854003808637d403d8e5f042a012423b8e5b00f603040f6804908ee396c0218df500f6397c244806d1cae03f4233800d01063e9c258842b0006322a03dc06d1cae010c6fa800d000a354c7d3807b081210ac6ee8c8b0eea13b2060c0431bea03f400480c1048901ee117816280db010c6fa804908ee396c2338e55018a3774047820f01da01ec036809900020b34074823505ba394a076c40b090e0174a0340c580da01ec117932880f7012423b8e5b1caa102c24380431bea03f423380051aa6002472f80c1042a091425881ed03de1ebc0018ddd0f26322c04488ce80db012423b8e5b1caa102c24380431bea03f423380051aa60024251844f1cbe030410a8245096207b40f787ab1bba124c9728d8e8093010c6fa8e55001201b472d80fd009212842518e571cbe03042058215048a07b4640807a809301240368e5b008637d400680051aa6020c0628e571f263e9c95c853d085637742768c8a818b03146458c810092010c0028c6f04090316004806d1cb6395479b86d70e46121c02e8049008637d407e8099000a354c000816f01d20b3408f808f041e07bc5634049808637d40368e5b01fa39540048e5f042a030412281ed1902322c20c80488183395400680090e4241a479b8c8b0182239472b40c18e3a020c0048e550e4241a479b8c8b0f26397c0218df5001a0014467808902f2124c05fc1131b1d020e72a840908163e9c72b406d833e0032021c00d00da3484021849908ee0742021c00d1cb6010c72b812d1f4d010e0048e550106322c79b906901f2015c00680bf1b1e010c1128ddd011e030410d8e5f0946424a060c4870132000482882cd01d212947318caf1c9d02fe243800d017e002472a808319163cdc36886ff20d203e402b8001088a397c63782671bba0b34047821720a102fe0028d53022e04640be408380da348400681bb222501b600680051aa601b46ee81f3002a01e404184091f4e4a7a041c005001a354c0368ddd03e6005403c8c8b1caa0114004810b08ce07c203cc1bb1c9501b6046800d000a354c00480431b1e04642be8e5f043e01b467282cd018a395c4978509207a03b40788c8b1ca206ec4618e6080db00340218d8f0afa397c10f80051aa6046402c808d1caa011400480011cb6005407981ed00da122472b84a11f4e0064204842b08520b34803807880db102c2438051888a1424384879922a1010e0948130801b395405f81ed01820f1c250806d001a37740288e5f043600146a9811b0086348472e800922461bd437f870b104a073c6c7853d08ba11dc72d8357010502fe0218d2100da011c0288e5f001a377472e80051aa6002400080b908ee13ec72d8e55082e139405f852b09fe363c27a8f9d03de37d205fc0051aa6046c00487c10f7e403c37f9123104a07bc05f40c180863484036804700a2397c72e80051aa6000472b84fd0182) (ReplayFast.packedGroup 6 0x84053800308f211fc32786490caa1b145de804f0146321c4a28c1c814748dc051400380c6008c13993dd013e02ec01c801b0e7a0e1c1848675000630b494d40a781a603440538b928007438c00185bc8177134c27991fd017601340a790b30a7102ee8af84d31796018e04f8acb0056006c8af8457089e114c39e942d19f60e0a001c273198a018c1b48c2301760a1c00140bb84e62ae2051c27306d238dc71c8ac3185502862aa801a813f028c04f80a1017e02d405d8db71ac502fe9d580a0817735cc2af40a3889e02842aa80990146477c67c40a38146114c050855501320b147e3872b19e5028e0508453089e00c400f942d1a110286688847d0036028432a8478814311e42ac84d91a22491c04f80b3006e34041628263015a19dc33791d9150e11f425f864f097619241e58fa90a6636e43988d750b862e0413992b5184e0dac302409f94420b1a044d085249e13e2041c04d024608040a94081850e000203ec99507de25fa03dc3ef1fd60ccc28840798cfe1f8c2e3407596ca266a036c0af058d015e7418c2680932f5c0238fed153d011e5ec805715ea01245ea8bd7007219f484192db1022202459787e71ef6438c5e9862722960eb41c592dd008e28f44648bc527d616cc0f08ca916f5015e5a2804917aa2f5c01c8bd925b63f4c3018051871e0eb2024cbd7168a2f64024933115e901260238a3d119200e490e8bd90716420c96d83ad102a18943bf92ab0c2a0edc5e882f10c3e0b1c5cb80ad15f1011e5a28047153e3fb45eb404797b2011c5ea80510c422f443118b9700922f5c522840127d50126028804717aa18845e8859d0c462e5c9008bd700920cbc01c862523da2e8c21f8bcd17b2037433e90831316202c40a87cb0efe4fc41db83bb0d5a152c2a381ef0cd239e2028cbd700724b6c5ec4049808e2f545eb854117a619fc14540478d3e187401c90a917ad010e4dd8e7b249e156a01fc27306d200ee4f88ed6802b12a424f8436801719fc3464009807634ec783400593e23812000ce55000a354c0058e5d09ca002401d8c8b0006396400a8001007a102409580a11cb5002e00084090076322c00a80031cb200242118e5b00a23952000c00b1bea01b472d803f0002015a01fc015007e0ffc1e48e550076322c002841b00923972000c06d1cb600146a9803b1916002402380031cb2123c0008e5507821b443c084470a7a25e2000c06d1cb60054000804280db000c72c8e550076322c004816a807f395401d8c8b002a000c72c8009093605ac72d403b802a137403a4015801637d40028d53001200ec01f801500da068472a80791cba13ec272892680f30684725406d802a002c6fa803b044a395c645806d082a248c72e406d800a354c00a803f0006396472b800911be1e6436d8047a88a03dc05140158572011c0058df503da00546908e5b007601e407c806c80f3000c72c803f1cae237c3cc86db008e002c6fa81ed002a348401d80051aa60024a22806da0ea322a023c03f001637d401d82250006396472b83c3000a354c00480011f3a093c64581a5007a397403e84151a42237c1e287950f0e39543e2889109ca119c296939704bd00fe0058df50076089401f81a5001606c46fa403f9cae397427e8e5f007e322c72b8e5d082a00ec0058df5044a3cec72d806d1ca900fe0058df521d200ee72b800b1bea00046c7803f007614242808e5f1cba06ec2c281ed2226002c6fa8d2100f2005201dc0031cb2395c6c7803b008e237c204803f00eb00043778e2c808f00146a98119000639641e1848d001200043c887950f423ecc22484450e923ce472f8ddd1ca6025c66b929c807f363c72b80031cb200146a98009191600f401f929f008e237a01fcc8b0076363c72b800b1bea142472f8229007e3cec631403f800a354c01e80031cb2395c2468009007e396c07c923900e901b60018e590012014679b80f900f500fe00581711be900ee0028d531b1e04640018e591cae12340058df50012119c01d8e5b1caa11bc690803f253e014402bc1711cbd011e3ca87991f661b6c29d86ae807f00146a9811900063964246800b1bea00240238c810eda3e8c0f68ddd1cba085c20685012246020437a403b800639642348e5480173954005803b0182348472d80031cb200240b58e1e8017002c01d8e5b01fa000c72c848f000a354c0048409007e395c72a8045078211a40b584b119161ebc215878910fe397201fc4091caa000c72c83c3001600ec72d80fd091e0024234816b0962322c3d7803f0f26178a021c467225900fe005800509fa02242848179017e3972005ce551cbe010c0018e590016123472b84911cc600fc72e80051aa6015c645803d17ee1b5c39186d30f0e031c241800109ca0f041f0846708de110469084ed012a377411780e9032a07b49cb8e2c80af000c72c800b091a395c2428e5b0922398c2138056807f102402b400b9caa00fc73180431cba002c204840d1cae015e6868e60801701b47298213008639740018e59012600146a9800b191600f407a82dd00ad002e01f8e6300da394c04f800b05ba020a005c0431cba000c72c80051aa601640058d8f0176396c72a84e508d203b205dc05d1cae39740028d53084e44cc72a92d309ca227a04fc0fd01f6027a041ce5f007e398c255806d1ca6084c0018e590126))))) (q (q (q (ReplayFast.packedGroup 6 0x356c909833c833f04d48928bfc832b435c09a8127134e06840cf90d7026a049c28a88430c360654340819b1cf2356c830830d01e201c20cac1351742356c83080f1032a2fd20d0c69f033e066486b8135024e0694528861b034106963408c608343273c8d688b0833f435c09a832d0eb620548418bf2833b2e7c0ba8ba68337373c9c38678833309746a6851509f6065e09a9124832b4c1c580418f923e14845c04127831e049c8ba8038831f00e428a9213031e00e428a8197032a14845f28565157e356c27d8c97026a009c52480711f7e0c347c28e7925324dc20cbd34d0071065601c8937126215943408697124a202c6ad84fb0ea6325c09a8027032741f4038418f824e00e428a8be70a3d049e093851515a2251c28e8c6d148a40c455b80390c4e064a093c0390a2a063c55b8ad12062251c33e851d0d2e25e440888090fce3dec09381939b5617e44aa418f831e00e428a81930256437c1af8c8f04de09c46824193831e00e428a80b51ab64d520c7c0390326063c6a6934d17e5063e84f818f0326009c03880390ece06545f28bef0a860df20cac5210a3a3c049a68978832700e428a8ab7128e14744bc8dab216612fc2fc8b76831f502c527418d921e35fc50c418b8eb63f820c3d07b00e1061606f81ef20f905f68d384f682f307645558b651a0205c66ed861282df4594139416b81f23412012c00316de255c0788025256600aa086c10d09f5059e34193d281e303c46ca41638cda074a0afc3210c1104fe25183d680834634732403d807a0102092c1251931028633f80a0826f158c2734131842e3a6a097c92d0a1504b61168ce2825722e401c41278d0a164a042c085031904763478166822f33640f24115a4462ae2089c0390af20122043c0870595043e6ba921c8217134c8fe92ad095e08048fa410986060b1a077d21306ca47f203dc397106d01c658b80ef009201ec5888fbf021228144058753163219f45c28965064e199c038407ba1c603bc01c810b140a3efc588807b25b62c62085cb130cfe1a5c405875301de00e4024801f16324b6c19683270282199c4b28071162217ec6178ae70c36459458a40ef962e03bc9308109a1062c62077c01f110603bc58889cf0de23132077c01f162e3efc502813509f603bc09d8aff12ca1a041808b130b1e01c203dc01f0c3a480c58a4071803e20e49cd8ae6803f26fc58b801f11422b740898b130cfe1a5440487bd10221f9c3cd873510161ed401c804910fa220457f84eb07de145c7e58c9107a60f7408c821f00f601c4154842105560b44141848918b101c608c887d110201c419987010d760c3c971407b87de0a1c2e582a9054e172416a849700de165c80f401f962e01ec0898b130cfe1a544058753003e04246a2850482132b744df8b1700f604240898b130cfe1a54408873502160aac038806f054e0a1440487bd10161d4c193832d0cce19a433f832f11022bfc1f78feb022a1f3a085c117162e2b744df807b02262c4c33f869510221f9c405875302160474193832d122a199c3318135021e259400f8b1715ba01ec0898b130cfe1a54408879b1016220c0938d2d15ce2bfc69e83ef084211c420f412792ca2c544ab90fb15cd04766198964822f2c5c56e89bf00f604240898b13140a045c17a8ace821f0a9408785c8822f19fc34a880b0ea60c9c3348667065a20243de88110fce1cd41978881054e0aac142807100de2bfc1f78feb0b8a04562888497043e4a2a089d0e3003d042e06e801e82132c5c03d89a314f101ee58b807b15b9007e56e8b17003e01ee28e8afe803f2c5c34d880b22822b3c56e8b11162e0424089810b022a25940a08049026a2bfc340869510121ef440587cb0ea604dc09f832f10fa220400f83d51a6e264c3508567181a18649718b15061e1afc7d9811700f62c4a08bcaff22a610fc7ea8b18803f2c440858b170212044c48a8115022e25940a08049026a2bfc34086951016176c50287db1436220c6fc8b15023a2c4c2d1811f1b06007c059894b03d2345208fc63719d50476340869510161f6c2c785b0822f04544b28141009204d411c8f7307164b8c18484f909f619bc0de9016822b0ca409a8acf1f7e1a6c502881524361dfc11c8c710775044e58c8add16222c5c294869b10161ed40898183224a04d46894113809200e41ed85248217042c58b410f87de2bfa085cae720062c42084cadd14f21a0c38a8ae70aa21a5c30f811d026a20342ca899281ff0dc41b140418082011462340fd960a24640b28a7e81f314c4077893e81e7119c12f40f18006385a077c5150a6224c442a880b0f9603bc901893901e242cc830843f08ae03cc2ed890e81e724dc49880b5120a159c78081cc81e314c407792031272400c49240ef8a6203bc49c92991276480433686750b1a24c434085150d2a20247bd88110fce24f44a086270c66452c07883ad0b8a140c4898331258d03c6313863322960eb413f93e107162d2c1b340ef8a6224c434085150d2a202c3ed9347127903b66ba8272818f25cc39540c5863a34aa060cf9702fd02fe68381bd0d7902ee46d88bd110e029e2b28e008147110c59140a18d0a1a2c5ff409f8c462002031ca0b14de0e3c50f400392c2000c18e838701422584001831d169a457c23c920b1265000e05d809f1596457c13993dd00c6) (ReplayFast.packedGroup 6 0x70449f418d83a606347df8e06844b11e4327812e843706dc35e41a9998a06a20f3cc1109e5055e0a087bb065504065ac942c816f18842e9409382820cb44f09056812330644f182871565023e6c28386811b30bc578408b86e2055c12881d303cd01e607c84fa80a70a3c73e8c22803b23d400e880b00a5007600e88f500a7420c34b868111a5007600e87671ada23d410d87cb011e024c43b888d0a9e03bc43c401d84361f2c3a98745011e024c0468091045e00741968327026a19a48fe8053048a0afc11288b280a7023c04988610486219a00ec21b0ea6224c00e832d026a0c9c334822f0e8a023404891fd00a601e4433944310ad01e63e58745011e024c04680910a9a1a9c2b382bf107d014e0458d5f04e9007610d8237045e1d4c04580790042213c69b801d08ae02dc5a081510162293402981bb197502de3e58745011e024c0468091016d00763a98d370f961d140478093011a024400e847f009a47f405bc1010f2e219c05b883e8203023c04988d9109a02de2b3854c80f3022c3a9821b046208dc03c8035006613546ad8c6908aa16a41e889ff08f217942118bb880f31d4c10d8231045e314c1858667046e022c1248101016e20840918b65006e16f403c8246820308dc045808f012602446f1861702462d9205bc23701161144427824700f200dc0a48123016e40141c480d30201091e12388f484930c2c33388f5011614140308079048f1c54437407991ea08dc13685ab0b4e184c13f88e70c4a01e2117c893102a1dfc3a98237011608bc55589a9046e022c23e8893144a0cb4193813506120e1c1c08b4d07160ee411c921b022d08be11b8753043623d451288091ef6022c117833500aa402c19386670612197c1c3838103c20e2c65686250cc223f441c88be846319dc18486ca845f08dc3a98a250f960c9c334822f116e400c47a422f811e024c45d824311b1086e3b3823711ea022c117821b115e35b443a847d0462232c2ce8c2f2402211c08988a28463086c46287cb0ea623d40478093064e196c33482258d4e153210dc22f044a1f2c38b808f0126023404891c30462086c47c8849016a4a9c3288d24843708dc045847d08ae264410d42318126023c3e591c30ece1c5c11b808d116635b447c8873066a2112112c231048e0924049808f0f96470c3b387451126023404882bb05ea214442b8d6d00060892123c74511260234048824710c508c63a28893011a08c41268863254a214a126c2310e8a0234048879704932184049808f0f96470c43387670e2e08dc0468d6d11f2217c1d4883e848f510c42942318f961d9c449808f0126024446588bb2386236400188fd240a2212117c231048e024c04787cb23861d9c38b8237011a23e412488d9045e0cd44264249944a08da123c237144a232a122c08d01224792118c7a90462233447a87a90462187c3b382371126023c048920510ea091496d856d066a211a122c61f101a165446242438aca153211bc23711ea23b412191c4846f23b447a823704871fb44068206846f08dc47390e311c108de04980910c1a23ea118c093011a187c23a421b8ece1c5c047808d1ada086a117cd6d110908a642580f0844b217c3e587530e8a023c049808d01220afc19386a70c3a188c334888910e615348a1845710f1086e47c8840840f049c34d41058d723872080c08b01d20cbc04780911042378467b8101020a0d241a3881e82d71fbc6aa4167840e31fc1148b0882b3357c01c413180ee09cc10d80c90e2a030c9d140e1973635246ed8614818719cc26984d50b6901de061815901c21c5403b8b368187056407080c9018614849a6891a81870564070871504e603240b38be902620bec54280711236030c5b1416781c21c5459b80e1270220243ae880b0f96056413980c90c3e2254542934d123605940b3926f071601c45cd8b91087e2d3c0b584cf20ed05665a480e182b22a940ac8715019209cc10d80e102624534340934d15322ab4489861f0d421484843415982b2032410d8715269a400c49285211345056607080c904e6086c0988715173e2f9430f86a10aca261429f8bed0ce605620b5c38702d619dc8ee416b870a0e1c1c5830906463f5c0b54131915a084a070d0030e2a08945cf8071118e20243ae880b0b1e19fc13985ff019207b438a8fbf15321d9c1c68f6f16d203842ef86cd19de133c3888130844b086c38a80c906022eba03bc0490d0201dc28c86988437400c38a8bb50e2a2bec34d880b043609cc06483350e2a4b8c7f6830915262a546998a9684371d4c38a821b26622b9a10dcc55153908661f587a4842f16b413a421389a62e7403991dd19f5084623c8481016207c2107cd0105fa0e12002c3ab000908361b48c231a3a27440408a9a840b00d42d585b483fb06c401b41f9948209e20f9cb3f16da2dc45ab909c83e3026453d41eb8d7a1fa448f41e7920e352a0e9cd6f127d074614e926310d502ee09588d7211219fc05d41c78b1e20aa0ded37f137a2ffa0d8c26525223f1a0d4cce7058906969698402834300e42e9419f9e9237447ad41998332106c20b8cdc83333cb420e8cca832b37448f04127832a3a0c0cc8897033e1a7c0938a50833f3ea428a861b15f64a6425f85fb0c7d06660ca89531d0506560cc851521ae04d40ca819f0d0239e4184830d00e2)) (q (ReplayFast.packedGroup 6 0x668fc89cd1ac50036003800d0b71005600385b8801b19d41c0800d01ca03541c5867514d619cc00d80070fee156400c849f0952005406e825300a60a3c5c68f6100ae079c7d48f6280af14cc0aa84f880a7001c3128053024e015c299812f0531015e00387f703ce3d8c13c897880a714e428f8053075a3682029c28f03a6389a00acb59000e16fc254849f01aa039c2cd859f0cda498c21d8015223606fc02f40198ce6006c2ac8c15001a2d64072838b0cea29ac2cd866d000e1fdc00c872f093611e4654865705e2334409481d9024603fc9a5804900ae014c2688d810559014e55b8c1518460a3c0f98f8d076e03343bc8f7b0501006606a84ad0caa12f425d80dd1b21003633a8a6b0b3619b4339801b000e1fdc19f93e70ab2006467c8657001a35d408382c6801b09cc0064019867e29ac06883a701da00361518052800f289443885f5000e33140404007801a0f9451280190bea0314003843f0182308c86a8a2d018e1d5c3ad87ef0d5203346138b2d176503365e1861b186d031e83d8b23164e2bb4596861b02d503160608c231116240447f8ad7113103065e480a3901600f63a98186800f00f41f28871001a289400c82710bf617d415b867706120c8467e80c71ba2451420280c501ce0354072892b0ec603040e893970dde44ac0038c73040d001e0c189c7065e209c5d98d31068a03340ab83fd09be06dc0038caa807b0f940068a25003217d40698ab70b0200f40608ee31dee028c0a18bb308da38020a1c12726e232fa051ca2d0146081c09386c7101211b47bd8aef15d6452c57440c1851e049c9b88cbf00e100f606983e510e2003451280190bf617d415b837103060304201840523120a4c06a892b069e4e5c37780cd02b606dc50d4007807a087408c87011f66403c36b81431886001c79b8d1482b7100c01981e9080a1d8c6e88581034a04d408a8157104e049c4f941579242066478b8dc31d4a0ac46f84115851e03d60938328819b14cc0ad40c1801a0f9443885fb0c9e03d429980cd02fe03046dc82c681eb193c4388371003209bc13885fb1822086c3b781b500c1034e00683e5003221c42db826f04e217ec2fa8cd31a06031456682850a6603340698a8f1e76329a069c0d30dde05fa066cfa90db103162019145080a00cc1d0400d944a21c42db826f04e217ec2fa800d018a455c18e8d03022a03341a58d0117762b32066c871144a0034062831d0b6e455c138826f022a17d42fd8cd3019a340c1f2801901ea055c8a285a5159a24ac24e8a75050a1af48a48039009214cc0e2891c82af21c4138826f19a6289400c85fb0bea32d42b085331f5241c40f08d610e5625ec0ca8acc81eb193c07a4115827e169400d40f581a64e5c68e40d399da1562066c6ef19da3c52062c871144a09cc2fa801904de0f9445582b8801b17d400c887104de0f944558a250102003406a80d101a603341f2801910e216dc13885fb0bea0c7420280c501ea12cc6dc810705d60e1c7f792e51ef200cc2f781c081eb003418282c6818b21c41f2800d01a209c4107408b9afa389c69c91b11b8500362fa801910e209bc1f288ab144a17ec9cb800d01ae03945478461041a0e9c59980c509c21caa006c01910e20f942fa826f11562894006808186d209cc15a400d803221c41f293970212190c51285fb0bea455c0748581003600343298fef095a00cc201400d8c9e21c451285b722ae09bc18e8581003600641f29397021203a419782530bf61bbc32185f5115612b414984030cde19ec01981e525ba01a48a48d1d1d662eac4bc812726c6478409a800c8033006445488708033022c040826910161d4c0c38081011609a44058753185e119c43885fb0bea16b4001831d057a0afc09386ef003203d429982250a7103d62c080f5065a04d408a83711b1a3c0208ac31d2856070c7b392e081eb338477f8f571e66389c07a83710782060c98b8419081e067a045c081185e21c413785fb0bea0454001831d01160aec0eb82bd1f5214cc15f8581051e1bbc6708e7713d20a947668303211e11ea08ac07116c217d46118c2715ae30aa040c0810bea0a22040c081022a19fc5118696822b17d44388cc505710206040906d1a31020608a8309000621c42fa8cc506d2000461785fb04e6308c4ef808b01024a84112408193d202044af827b02ae2a8a08ac8710bea33141b4800114d634641398114857f130c23c42bd800603c400d844d060e160a15dc003044a118c00d408b81162dbc07887fa85730da415ac1150001006668f892b00320e1a159c3051ed90ab69178974855314e47178532836b06d44a881b705c50a6e30d8c268533192c6c84057824e13d402b8da917650416617810485132ad45ae8c550ea23dec144859d0c2618949928c24851309cc611420d84e60832142d27109d1086e26a910c83d7086c0bf41c1838207aa141c36919410976001825c84ff28445098a1514d2283a13cc113037109ae134880b0fe24b6c3508c0884d31a6c09385150d2e19fc340908317e62f746a688d517f217e431b883d1ac9097e4d68c1e84bb09d402a4259938627047df89b0849f294432c866320b1007600e901a801f0074007424d803a4afa124c01d0d7d091e00e86f2819700740654245803a1baa121c01d20fd08de00e872c84630074831422f8fd2) (q (ReplayFast.packedGroup 6 0x226c07380e5159106662988c89125a359427986770ce619bc14b8ab120c1065633b8b7f19f9063e2118da28317134c7f4805d18fe2dac0f1416f81e241820b5d0c502f6135c27c4159a2ae48740878cd719bd055e00a84791f4e07aa0aac5f718f903ee139805f817605542fa80fb01ba0054051805f0d2a202c3a98c550226256a0aad165017503ee05d80fb02aa17d4139859d0b7a3ff40ab8159100a09946c485b482b33ff42ce91fd0b69055e05d827302aa17d407d859d0b7a3ff465b93a701ba0054200885902ae1a4c0ac84fb09f21454264869510161f2c05fc5810026450c955843f0c8a02fc2098b730be206e40f781f70a9905664538ffd20da1d342788d072555055e00a836d0a7225ba0aac16f017503ee06780ba8197004c56085950bb628e205dc131156629c44d1400f801e2aca043ca65277227b202ed42d045a156a028c69d146900ae01d82c880273024028802b180e004c139807f1801014660381310027301c0288fbf0026014430e8c07005601741b989ab010e03741f280391abe4a646ff80ba810f0144009805d055e301c7e98b5080bb004c028861d056e17fc603802b04d6009c43d815916150146028816b00e1014652780130bfe003418e8c0704d220247bd880b00264d3c3ed8051268e302a028cc010026301c34e802b060200e48f54013980e09a440a877f10123dec40887e710161d9c197867d005607b404381570196285c4328a03189e4264028931f042a0b5407d849700ba0914318870d002609840e78a548197301c13481570056055403f8fbf019505560ab8087180e09a440a877f02a9055e043802b004e00ac0438c0700fe293c7df8c0082ab2d545868a53140e2772065c80b0ea641ec585408782ae3004015815502ae301c18080cb0316021c0c78b54810f02d4859813f13de04a429c80b5027e27bc09490b3252600545a08ceb058e17f4043864d1925063e0158d931619062e949818a8197055c0c78195019630120cacc070cfa0a2c038418f980e2cd430f8be904d505565a7802b02d6055c0aa929300e2062e0468183863a0af44c8415582d6055c603826910161a746008183019605545d4418395ca1b0c57940cb840a301c33e89f9243901761c793fb06f6199c18d8319039e1c4c81487d5046e032c317805d0b9105ae603815ba50209a2069c7670ea6034a0abcc07007b09a4405811d007905563618bce8287187c34e910103162c1a08eca250019024e1ed801480572d3c4cb8c07012609cc1348c0912da01c40158273132e3014134880b21f62e9c01289531801024e6048997180e00ac5128997023a09a44b68071063a47241c3905f1ef213e2015c093009100960068229004a255c0a7802a823b003c0648aae820b17ec48b84bf24024a642ce89eb090103fe1d68bb481eb015418e921d070e0e9c08b400f865e03240078b5a80cb16ac018832301820194948400f865e032460f800f072a0cbc13986830d2e0eb44148809102a1d743bf83b705aa125c1ca85ff2546085407d862f0eee1f54123824d00b60ce2007c32f01921a0c34b88150efe20243ae88110fce0e541d6862b105223744cc92a3076e08fc11d800f0e06278c143932b0672199c18b84450b9102be254912e8153146c3f5407389a601ca00ec3950ebe1dec4168fcd1fae04741db8ded264a0b7c07d8577003900ee05480af243a0c746ba838719ea07645b2401581fe2e1c06e8b8d002a03fc5c3803b007234a44ab813501e9035e6a2895680772e3400a803b1896035c134880b0fe22e2c30e8a28807703fc5c38015007600340824107a42a04bc29c4105971a09a4405875320f6007a07fc015171a312c1398269101a03fc4008619171503fe86f8b8c81a7313c11c80fe802b00545c38b8d026200545c68c4b04d220340698b8f020a20045c3861f020a2e34134881512fa2cac5ba8adf00e20c740018b8102ea2e0a082cb8d21be2e1a069cb8d002a034c082892d020d04fe18192a6825305344a64107811a28a2082c107020a2e3419a8539031e0dc459d4105820e2e34082826910161d4c29c84fb026a064a083c105029a030c27c4105971a0054134880d170e312c01c88010c3e2dd207fc38f0d55034e7df8b86802b2e3462580d704d2202c4068753002a037419680ff1a52034a07fcb8d04d2202c3a9907b01ba03fc001801e81ff25f45c682691016272c40a877f0f962e0c6368b2b21362e044bc81ef231d036e0039164802b167400a8a2881af2e347f68a8a81a7027c5ba40cf800e459401d40cd843e142411840c784d2202c01c80c58fe21a9412740c186460e1a051c52300910206350881c80bf1a0c33f8aa112ba2a342918d8080af015c00680530075015e02b829b1765015e86a800d007f3804038403b801a0da41398007075600ea00cc0070fee00fc07182350466006402f827321c60a7402b405f800e35ac01f80e501ae017c2029147006632a202fc007007e190461187f701c60a7411a8233003232c41b48057819e0d9a01fc019001a001c3fb8fe90b0243742c48f3b01ce129c2559001020a0a7400a86730cda33348d18367007d014e0518268800b074c00240198cea0052006c007001a1604001801901b600342c08003000e47e400c813f0abe078402986750cda201c2df405383c2001c2dd83970e55) (ReplayFast.packedGroup 6 0x150408781591556359c064c4510c7212ec256404780260de40234095819200448598715015a0254029810f019711448b440c98192001438a826910161d4c3ed934721be41ec8a08967064e000c33480130e2a0c7413480cb027230a2065c0c9000a1c54134880b0ea606e495b93eb17c103269cd8010815f47ec680844f01d902a613e86c881071564009407798fe004a008c07700e249fc0084077a1be01dc041813104d2202c7df894f121e04ec8a040838192187c05785ff026209a440a877f10161f2c3da85ad1f7e01dc8ab80cb002628cc50c8869121e097c90e838b074e0e941dc83b710520eb4499823d04820bc42ba862505aa090c32b87d50c5e17042fe80051fe202a40238083107604d49ba40cb959631ea064cfbf25b62982057c13104d2202c7df80af136e2972057c0271f7e02bc1fc408990121ef47bd880b0f9623bc2b980e305c23fca03bc0cb011201dc06440cb8112032c10b80550bfe001407980031f7e0054064826910121ef47bd880b0f96035653083f9002603547f98a4505c24e0c52480e3899e143c7f5821903990356009940b14c1032e04480cb00261a840648269101616b47df83f91d161fc2065c089015f16b412e4089815e02242d681311f7e00e4134831d148e4b6c5178acb002605d451d40af829a4e14098802723fa0c742c0944b015e286c1c083a512663fc417b80310b56161c6b4845101562532057c13104d220344058013063a3efc74980cb0d4e187c0ba8a308113022406484df00ed02268d781311f7e009c13488150efe0224057801303ba05145ce80c1006e052c1b08a18815f04c426f80390a7a31ec1354089826209a440587cb0f6a46bc1d4801306f2005425f8ff1157634041d38083018200dc0af81730ce6092c7324083839207645c491c280f3187c1ef40779f7e09a44058753008e4adc4a7405d80620182026ccc920fa07243a886cf0ab5010e0a08cc8806b05fc21c8014805f32540178e69081a39ba017c411082e399a014c26901f500464058269026100160148043006a02240028011253236fc34980f906de0944139859d22ca10d43f492b31d450046014800500ee2a9c02180351f0a1a54017880a800b00d449f8029002200140268012806b00d49a58531008600a485986c5206640141414035897e00a4002892d0bda40e401a804300220174675807900ee003a03cc3ab0b0227c43218f1c80bb11e40148005125a17b481c80350b024d2c29884f31ab600442328fc1076630c40d9827313e23b52021c043125a1bc2026c07115722fc43b08c2a808700140088029269a160401a83ab008500d601a828e80870dbc5218ed4806b01dc1af4011800a010c01a84c1125a00a427c8a1b0ce6135c0268061002202d40138d0102e20302008c92d04164d540088d00809b13049a680b127e608240ea8254806b010c49680050292054401a8b4113aa00dc85980b5004e115455d8b651b9500d60a8892d005200d4026935502f20302026c2010181010e0028581005224b4021828f009a4d2c4da85ec809b0dbc0e982511c15010e014807704e6480c007402f8ea625aa002c599191200a40178003000a1b9c748402fa736484c56580f90b3200a4644804304e60dbc4f883ab1b362ae407e81651d022fec1578a4a800b09cc1b78004805312fc014892d0902039c9939113005e26e407c8515016611e402680611ba604d4041812106e2094402e844f00062c240c580e306b901762c0883506520a3a026c0e700521204889802f1372063c21d80f908f24c9c66791fd199e00c45b780b322260dc412887e902f6039423281f10c8633aa017c02f005212040598479125a4c9c0738b6f032a01342d1811f1b05013608691131f82119421d80e5094a05ac02684f90be60182026c4f106e240dc2e88d0a805f00a424080ad016624b423c932701ce47f426991fb089e1dcc01b8b3306e2062c0bb4029815e00a493891fb23fa42cc0268cfd20c2113c81980e72226000c90980f91f9e134c041873f215a2c2402e900502921d641b886410c6a18f40298b991bb20dd4718402981ce102403c8147029e00bc85990611f821194601843b226a035428a80f904ea054c02684f10052052408a415381ce01e4830802f08ca03940b584f902de0dc4399402f943642cc6ad80f90a2a13540118033005e053c0a3807901ce10248308e751f8209dc21d811586e23f04819813502a6009c3288581022a0d547198c3504b2311414741158b02045441a41478c86051a0a7c0e7029d051e0738147029f444c859414780f210ec7e0906080f311e422a80e70902444c496807909e613e40268959031e10ec3218b290c2604841b88162815f383413a407988f211540738481222619cc309807909e202ba03cc0e7090224b403c804f00c2098c5af4079890219cc496847908aa065422885bd00f2039c128818d06e237ca03cc67300f219bc0738481222624b42608ff100c23a241b88295035637cc6a881911909039e07384bf09024d2c0a785311ab613cc0a3934d1652064c36280af986202bc21e4193a69612fc23c843f0a6213cc33b84c9026a356c644934d067a27dc0cf81990325067e8df90df1bbd066600987510eb61f2440a854704d20a3a073c531269a13cc33b8d5b2696322419e8199097e11e44dc84650366)))) (q (q (ReplayFast.packedGroup 6 0x6012800100fe003a000c02900aa00040238025001e0da413a8053003e016c33a86130c8638f202dc38117b60e1c1508b5905da07640ee826d1c6638f473684330421000602380252412014c008800080ab011c0298011035200061b480910001011e134880b0f96003c012805b04d2202c3e58025063a003c1c38381039207640ee838b0026011c31286130c2a0154594405ba2ae0c7419a803b070e004c8e482c70392076467c863919ea32b430a80558ce6477421f91c3009100a600781ed00a6009400f8011002a00a42fe80bb04d20c748ab88110e6a015415b83350076487416382f1054e0aac037806b0bfe327c1af8eab0dca34fa02ac02500aa16ac2d48673001e00a405d826910161f2c8ab831d00220e1c0e481dd168e02b202ac0250c26003c0128029017609d48ab831d00a617f400886250c72043c023838b281a3eec1af8e4c808f09a440a877f00220eb40438b6680530374007c00f144a0092007c0111026004460f8025001e00a490e838b04d220543bf8011075a18946758cf305e20edc5ad400f8022003a017c0530022231c55e4029805200bc0088392805300bc13a8055000a00a4405875300a617f4008802520f60cb4023800306be16047264047826a286c00280151ace2c6c72383ef160100be017809504d2202c3a9805b030d00be02d802f004a014c901801500be09a4955880b101a18943a9907b064e3a343338663013e011c3e78ae280b700bc02d82691016204440687530e6a0c9c3318085011600e404f803900aa3ff40128053003e168417a82ab00ce028c90180148147102465b853322ca05f432980348117016c134880b0ea60cb409a91fd010a01547fe80af00490216012805b04d2202c3a9832d026a0c9c33487cb0b3a014c2338003020a004c00a80850b7a459427d8a1b10b2244405f89b2810b044c4d08039049e028c1348085131d016e03c8024805f00bc23380250b3a014c2ff9201002a2f2440588090f963dec3de840101a900be02a802f018a00e2017c0551fda014c5e4880b10221d4c3da8735064e0cb4334865f061e03140179203004900be13f8533004a01547fe9165126a014c65b8015120604d42ce8181130617fc00f92ab0c4a19143238d07005e29cc62d86ef00b60aac0758ced01ae069c04580e514ce37f4712822104b503961da8049217a03fa06bce871a5e3b0c70440c5804a03bc7fe80af8b3a16d2056c01300720d7c2a4918f178d014e2a08024807b00140038106804b014c05780ad007a003401293c9001a09cc134880b0f6a041400180150026148c41d814120a9009601e80af018a009402440c5807a00349e480ac815f00f4029800d004d02b6139803d015a037406280ae818f22b46af40c58072357c002812a815b09cc05680c7015e03bc55b40af84d2031440540ad84e609a440580ad04d61fc40018a2c815b00f4139826910161d4c06b803881130aa429c8859025e193c0ab408590123dec40587cb010a022201ec03d0022307a01ec011007a306a042c573039a1804477403d807a0214139831d00222664841880b21f62eb45f580030026377c0ba4085802200f44cc9083102a1dfc40587670ea601c42938b5a807b014c01e8085030609ca042c0530336004460f908310162b84139831d0fe200e40398b5280a7014c139403d84e6009c029401f807a0214134880b0f6a250c00f80490ad6275a00fc01f21c600f44a1808504d2202c3a9832d026a04ec484934b002a0c9c187865f0cd2199c4f289d704d220243de88110fce0cbc28e83ef1fd617142e4851105be0a343828332807b0214134880b0ea600444f1803d05de061a01ec01113c600f40424095820a03ea042c273003e01e62ce920101f5007e4f18011a006004400f8bb480234cc4038807904e6420c4048f7b003e00442d68085012a20a45d8856f1b5a476407a83011919025696b8272810b02141c58a5725b90216414856f003501e600f8011026248741c58829075a189467580790e32004a03cc31d22ae084c047900b00a90046098826910161f6c00f804900f22cdc00f826910161f6c0248079268e1d4c008808511822f0495b907b064e2624577865f0076487450e82c6810b012401c8085003e09a440587db009201e43a992b713010216134880b0ea6061c18e826910161f6c03c88150efe007c8a0813506c20672023d07b15d1007e38a826910161ed404a8015010a007c0018046803f0044042801f0e2a02bc90b80b5015902be00892a70022021438a9157003e09a440580af228204d450d91fd09f24d5426b80b303f902be1628010815b0c748ab9217016602b41c38b4d01ca0a7c23c84f9015e0baa072c31d24162d344994085a1be0394042801f0e2a09a4405875320f62c0a072c71504d226dc40540858e2a09a440587b5012a00548d980ed01ca01240cb91fd010903b600f8a2c81cb007c38a8269101603943f88619164903960ad8714810b1c54134880b0ea641ec38a82691016007c0938013012a00543ed8467268e437c58180891649007e00887150b5a021466c82691016450409a80e501da1d4c83d8095003d03b618e80030bad0186496806081cb04fc6524085810a0dc404a80e481cf100c7d3915281cb14e428f8e3a810b004416286550a82025400a85ad0bfa2ee404240e3a2ae) (q (ReplayFast.packedGroup 6 0x340088541028a005c8ab83a7063a0e1c51281c9029e163c01182c7060a33e413e8615087e116400981050242152c68b87cc804700040068011002e0c741c383a5074e455c01d865d19020b0c027802303c2023c35b8b2904c601a43218cbd0159008e000800d0022005c8ab803b0cba28941d283a72379005e000800d00222d6471f8101002e009419a80e100461172012d3970cb9008e2a081010d2638fc019802309aa116c95e80b916520584090864306823c0a00bc00116b20034008810905922f6c33a837f0c2e31fc0678b94802315040a28003000a004409380e301c20264067814f0b1e023407f8faa801b000400680051556009400880e301c20264067808d00ca005c0848bdb0cee07e200bc065013202cc01b80610246005a008c3052451003651280098056053a000c0010012036c008814f001a00ae30f80d280231a7403c400d829e15040a2858f007204e48804009800202ec006814f01a61f7c024400180060024000811d0ff24a9c949812d0caa014a000c001097e0044015800d2526000c66c8949036203c461d80368057004405d800d029e164430c800300261a8401c838b058a0b24178809b00921334015802d06123e347c3808b0d1202ba016c30317b500ae01c838b063a0e1c3548f8d03921c6c02d810d03f500460009203252600441598291074e02a408740118002480c9498aab0012004433b86710cea0c7419281250c2633d471f881905da45dc00dc369029900469018003169a045c1c34001800204740a74001802a000c0098011017615040a2858f003601242d887e10f72000409b40258566038c148401b87b60122008c5ff000603fc05d869f001a006c0a7861910023f443db804900020f6c8234009844e00247a8822700120c0c182801122ae03a462b82f107164b24012831d22ae09f42a08ceb070e33d4015861503ae07643368b65009612642508d7b0069009608e814f0176350c026861900723e34072401190660026113802500ae00940048227029e445c08f92a719e633ac0cd804d0341002608e80070012089c016811104aa094c0d781a3185e4a3c33580dd075e0eac3b182d719520ba4955834b03fe00cc35c8133003217ac20381211cfa0512004c227001200940168007044e009400880579a3e0eba008c06d0022089c012928f05ae0ebca1c804d00ae0b4c02e807480db009411383af254e347a008c0250022015e11383af00da347a008c039029e089c01283ab14da0ebca1c876301b2347c9bb80bb00ea2cf4008402da22e195a012c227004a015c1294025805a009202bc103058d014e04682bd15b50096113811d0b1607fc8b14009844e044412a8253251e002401281ad037600b42628d471a1e36bc4f3813a805b04740164025844e04441298009023a0094016c109058a01b40ff917c804b089c088825300120474947866b098a24cc6a38d0f01d20ec4241832f004a18540264025822244b400a812f1d5a3b6c7738ee312de32cc16a88a504ae03dc6ce8d5d02320332004c009044e08e41d782e90c9e32f401280a3289e014a004c2270222094c947866b075e1d8c17492a7058a431c822802d084e00240a24031809a006c07e80bb007a053c30c869f1002015c075803109a64d1202bc56f196a0482018c01300ae02ea00dc03d0176053c30c804d000603fc94981210b02006c23f80b308f21954077803103620b12077c0bb0d3e1fc4416800500c22de409a84f30a7225440a391a50225013602680ef01f7000c2c0801b132103be026807380e60392063c1db002501ce0388d9300f1013605d803d029e1864026807301ca03ac0698079003b29dc9068013012229dc0f6830b01f601c43b2823914fa0072039c0d3009a02ec01e814f0c3201cc3be8105018e03ba039c0e5009a02ec01e814f0c3201e40758091072a014408284d30d72077469391fd05f601cc0b3810122da080c0a5836f18ba18f2077c07f00a203ba063c0bb0026048487740738d72349c17d916d02960dbc0b28da4809b01e4075868700e60394063810500e2134c1c78deb0099031e05d803d029e186401f8073817603ac18e80730026048402bc4cf1f16034a01ec03d018e015a000c0011e1d053e0008c1c829b0004117414b800224fa0a4c0010379051e000928c80c70004031407d800201f20a2c001184505060008b308277000465c4139800239c2098c001079904be00083d8824f000460b412180020a3a08fc00119e104560008a628227000458e410d8002242a083c00123a104160008d2281ff00048df40fd8002435207dc00111e103e600088f681eb000446840f380022402077c001155103b60008b0481d700045f840e580022d8206bc001146d03560008ba481a700045d940c58002261a05fc001133d02ee0008c26815f000454440ad800227a2051c00113e9027e0008a5e812b0004537409180022ae2045c00116e1021e0008bc2810b0004593407f80022ffa03cc001185501be0008be280d7000457640678002282a02fc0011115016e000897680ab00044b440538002270a023c001135d00be0008a4a805300044ec40258002272200fc0011329003e26980128003003c134880b0ea600040c3400f804a01e400740118c7639b2007c011183e0004038801116b6003c40582691fc600ba007c0d3001d) (ReplayFast.packedGroup 6 0x2d0c040875b0f7a0e541cc832d0a1e144c08d800c8047007400880090036002c06a80a701d90076000809f0056006a006c0590d521d6c1968fad064e062402283c1061e00340b440018002002400d800b00ba00fa00dc017003a000403c80e500e203ac1c7801a803b027c00e801101ca01e40148070803b000c00b800f003a01e2004c00b0011006e4078043039220bc013400b8046027c00d800b00571a8400180b7029d008e00080e5004601e41c7807080470004005802300f203ac0b680708047006c05f400b80f2006c00b80230016003c001801d829e1a7400e8016804701e4038804f0036047c001814f214a005c01d81c901be1dac41886a91fbe18642b78039017500769b6809e8037006c00b801d0196010200ec017000a006c55580e700261dd403085410bfa3d3a00dc07901ca005c05d804d002201c4a24809e8027004c008804900e6034c01180790d4e006c07580130022005c00e80e48047034c00d814f0c3e014200dc0130092005c1f4804d0186006c34885a30c6e17a42fc93a28037005c0098049009a030c07583e9006e4d348ee80e5003633ac321864b0c9235e4163401b829e00ac00b8013115a012c03c80d3071e2b4c9068281004e15bc063801b0045012e009801100e10126009801100e201e404f80e50053005c83d87511ef60c341c790951642072401480278d0e3f7c2b7857300ed004e07280130002009c001814f0092031402d80548093004c01380030092000408f814f0096021c02dc61f1c01012e56f8b0701a501260098001023e009c001814f00d6187c2e9402d8d521dac4008fd1030a43fa009c09f00f21a740168027022a000c0a780170092007c06288031002206c3a38fd10f92010c19381431faa15cc9fa8311061e11bc00990a70f2d012601380d3029e000c03c869d004e04544018747015a2674072402d80f2009c04f80e50d3a000c08a8f7100521a74001814f002e4d64007936c804f00b400b80050d3a1a846a18027028100b60168003029e02dc04f402d809200b201dc017001e01dc025856f00761acc30c80ba8093000c0248145029e380430c854101750126000811f002e0014001813100a601f4076801716920e3c2e0814f15be20c435482810c3215bc05d80610071010e00793448083003c01d8d63007300ec011403180a6475a011c00f0105005e0118021002e00e401f4023809201e434e80bf002e336a00cc623013d005e00b802301a5005e01880410032005c0a7861901761a9c186804300de50440498a2b09de011c09a813d016a04fc0a589ef1299010e00b814f0c3202ec02d80430a82051202dc041009f0e3c07240438d0a00c40208017029e186405d8043009e015e5698fde809f07242b780e500ae364c0e580be8087203c020c017029e1884016809e8063005c0a78621013d006600b814f0c42027c00c802d800201c200cc0eb009200649cd80be803312fc00b814f0c3202ec3528019170a05143bd85f90c6e039403c86652131006618684cb0a6e2b1200bcc2f009200c401680bb0c3a027c0758019000e03e403c80bf01ca01c403d838f02da010c00b805a806300b405d861d0002027a016d2030a663ea406d8c6b01ce00c401690e3006f0514019c05301d500c68b2803b1e3100b603087751e91006e0168036800300046a1806d023a053c05d8619001602fc66d8048801700c4000c00127320474036921d173633041c083850c7219dc338832500163ad40208223045600cc0328aab1032006a020ccc10c724e6413e8cf900820b1a005c11d029e15040a2858f000248740058381064a3304312806d17364e6402782911cd5013e09a8671061219dc21f80030e9a0cac016875100ea018490c404187020c941c28b9b01a20294747802d19f500d604e80be804f00ec8a940238c3e186c0a78a250175008603682ef0021004e35086a911c60202008c035029e004401180130d4202da008c01300c2004402484cd007201b40138035029e188401089db22a500860a280110072004c350814f038e00d2008c005002601b40138775009e2ee4064801300c21dd4002806d235e009c00880210b56030430981d502f2482c0208643015604a43ff4011800a01b4013804f002246bc5a08b4705ee14e4339867701620e0480e8128809f01b42a080268047008c01c40258132012a011c06d004e0174095800f23ba009401180c11a364f3201ac06d013d004e01291af00da009c0458013006a013c02584ab0c21022e1c383850cea4072009c06d004e008c009834319f60e1a009c0132126013a009c01301a24cd2009c0e904ce089c63380128047008c016804a80db01b40128001070901b603680d3023a053c30f806d00ba000490e805080eb018403f814912c5013e012804e80db000437680fa80a301e4028809080d347b405d406592921782030c10700f101762b280d280b7072400940578076013a00ac4190029014e1f780148027156c009404f8aba004a025c55f002500ee22b8012806b1164009403383be004a016c45b002500960ee801280471364009401789b6004a008c5a91505000e00880ff01fa00e420080bb09a613e409a80790d4e000c871807102ba051421f860723e21fb2008c0fd01fe000c0a780fd007203fc03887f5021602ea006cfb30491000600080310002))) (q (ReplayFast.packedGroup 3 0x3ac004802100160034008807901a601843ba81450026269405d4013800205149018c7d017a014c01a8d348023438c000400d800200bc06b8095099e15942b98687147e2d0c7c58625087e01a2005c0090042000c0008017000a1a848718061028a0284632881b026a1ef427d8515006203aa004c0090002005c04280f300fe01846af84cf0d46011a004c00900e21a840008017071e182c07a802d1abe007a004c009005e019c03186870ae6015a004c0030002005c014805f1abd000600580e500f2006c000801d002200242b280d7005201aa004c0790036008c2b984cf0d0e0024072869d0026053c354881b26b2) (q (ReplayFast.packedGroup 2 0x1a7404f800900061aa43bf88030e8e02b463282f521360b040fa80be8013002400b800f0016357c000400b812e0092002c0090002005c00784f909e6001404440098002005c004800b000a027c30e80bb109e438c3ba8061028a21640198001002e00148b281551e46335400a864f1e85002e00c80d28013) (ReplayFast.packedGroup 0 0x18001002e001c8b2803c8007039403c809f0006001431180d28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36301 : (runProg 6 (evenMask 217) (s36301,get4 s36301 0) p36301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h48 h52 h64 h84 h85 h90 h98 h107 h120 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36301 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3839,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z683,(R Z5222 u96 96),Z683,Z683⟩,⟨Z1814,(R (R Z5817 u48 48) u112 112),Z1814,Z1814⟩,⟨Z2722,Z7437,Z2722,Z2722⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4395 u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z919,(R Z5431 u96 96),Z919,Z919⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z6788,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7643 u28 28) u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4732 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),(R Z5553 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2198,Z6895,Z2198,Z2198⟩,⟨Z3424,(R Z7765 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5005 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7169,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z725 7),(R (R Z5246 u96 96) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1843 u52 52),(R (R Z5843 u48 48) u112 112),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u62 Z2790 62),(R Z7472 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z269,Z4474,Z269,Z269⟩,⟨(R Z968 u84 84),Z5468,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6823 u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7674 u85 85),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4845,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5580 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z6961 u28 28),Z2252,Z2252⟩,⟨Z3471,(R Z7799 u98 98),Z3471,Z3471⟩⟩,⟨⟨Z577,(R (R (R Z5041 u48 48) u112 112) u127 127),Z577,Z577⟩,⟨Z1574,(R Z5719 u107 107),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z7253 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4067,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z775,Z5272,Z775,Z775⟩,⟨Z1873,Z6713,Z1873,Z1873⟩,⟨(R Z2877 u127 127),(R Z7535 u18 18),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4552 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5502 u127 127),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2069,Z6852,Z2069,Z2069⟩,⟨Z3326,(R Z7711 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4888 u48 48) u112 112) u127 127),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1368,(R (R Z5607 u96 96) u127 127),Z1368,Z1368⟩,⟨Z2297,(R Z7043 u28 28),Z2297,Z2297⟩,⟨Z3524,Z7823,Z3524,Z3524⟩⟩,⟨⟨Z593,(R Z5109 u84 84),Z593,Z593⟩,⟨(R u1 Z1666 1),(R Z5749 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7283,Z2613,Z2613⟩,Z3726⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4211,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z828 1),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1921,Z6743,Z1921,Z1921⟩,⟨(R u57 Z2943 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4651 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5531 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2141,Z6878,Z2141,Z2141⟩,⟨Z3375,(R (R Z7744 u28 28) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z499,Z4968,Z499,Z499⟩,⟨Z1390,(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),Z1390,Z1390⟩,⟨(R Z2347 u125 125),(R Z7133 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7846 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z644,(R (R Z5171 u84 84) u127 127),Z644,Z644⟩,⟨Z1734,(R Z5785 u127 127),Z1734,Z1734⟩,⟨Z2652,(R (R Z7333 u28 28) u85 85),Z2652,Z2652⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z5231,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1818,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1818,Z1818⟩,⟨Z2743,(R Z7449 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R Z192 u84 84),Z4407,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z928,(R (R Z5441 u96 96) u124 124),Z928,Z928⟩,⟨(R u7 Z1986 7),Z6807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R (R Z7649 u28 28) u85 85),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5559 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2207,(R Z6899 u52 52),Z2207,Z2207⟩,⟨Z3430,(R Z7769 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z550,(R Z5011 u127 127),Z550,Z550⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5688 u48 48) u112 112),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7192 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z740 71),(R (R Z5251 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1852,(R (R (R Z5849 u48 48) u112 112) u127 127),Z1852,Z1852⟩,⟨Z2838,(R Z7484 u52 52),Z2838,Z2838⟩⟩,⟨⟨Z287,Z4498,Z287,Z287⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z5479 u107 107) u124 124),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6833,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7684 u85 85),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4861 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5587 u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2262,(R (R Z6993 u28 28) u98 98),Z2262,Z2262⟩,⟨Z3500,(R (R Z7806 u52 52) u98 98),Z3500,Z3500⟩⟩,⟨⟨Z581,(R Z5049 u124 124),Z581,Z581⟩,⟨(R Z1600 u96 96),Z5728,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),(R Z7257 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,(R (R (R Z5278 u48 48) u107 107) u112 112),Z785,Z785⟩,⟨Z1894,Z6724,Z1894,Z1894⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7553 u18 18),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4564 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5509 u96 96),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨Z2083,(R Z6859 u98 98),Z2083,Z2083⟩,⟨Z3333,Z7717,Z3333,Z3333⟩⟩,⟨⟨Z473,Z4926,Z473,Z473⟩,⟨Z1373,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1373,Z1373⟩,⟨Z2318,Z7063,Z2318,Z2318⟩,⟨Z3545,Z7827,Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R (R Z5125 u84 84) u96 96) u124 124),Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5759 u107 107) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),(R Z7290 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨Z155,(R (R Z4225 u48 48) u112 112),Z155,Z155⟩,⟨(R u65 Z851 65),(R Z5306 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R Z6756 u98 98),Z1925,Z1925⟩,⟨(R u57 Z2947 57),(R Z7607 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4657 u48 48) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5537,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u58 58),(R Z6883 u52 52),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3382,(R Z7749 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z514,(R Z4977 u124 124),Z514,Z514⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5645 u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2365 62),(R Z7147 u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7852 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z650,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z650,Z650⟩,⟨Z1765,(R (R Z5795 u107 107) u127 127),Z1765,Z1765⟩,⟨Z2660,(R Z7359 u28 28),Z2660,Z2660⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z710 7),(R Z5236 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z5831 u127 127),Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z7454,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z942,(R Z5453 u127 127),Z942,Z942⟩,⟨(R u7 Z1993 7),Z6812,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R (R Z7660 u85 85) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4782 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5566 u48 48) u112 112),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2213,Z6912,Z2213,Z2213⟩,⟨Z3446,Z7781,Z3446,Z3446⟩⟩,⟨⟨Z557,(R Z5023 u107 107),Z557,Z557⟩,⟨Z1558,(R Z5696 u124 124),Z1558,Z1558⟩,⟨(R u57 Z2512 57),Z7220,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z748 71),(R Z5259 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1862,(R (R Z5862 u124 124) u127 127),Z1862,Z1862⟩,⟨(R Z2849 u56 56),(R (R (R Z7502 u18 18) u28 28) u85 85),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z291,(R Z4520 u107 107),Z291,Z291⟩,⟨Z1044,(R Z5486 u124 124),Z1044,Z1044⟩,⟨(R Z2052 u48 48),(R Z6839 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7693 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5598 u96 96),Z1352,Z1352⟩,⟨Z2283,(R Z6998 u28 28),Z2283,Z2283⟩,⟨Z3506,(R Z7811 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z585,(R Z5059 u84 84),Z585,Z585⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5734 u48 48) u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z7266 u98 98),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z807 u96 96) u112 112),Z5287,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1900,Z6731,Z1900,Z1900⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7578 u28 28),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4616 u107 107) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5516 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z6864,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,Z7729,Z3351,Z3351⟩⟩,⟨⟨Z484,Z4933,Z484,Z484⟩,⟨Z1377,(R Z5626 u96 96),Z1377,Z1377⟩,⟨Z2332,(R (R Z7085 u18 18) u28 28),Z2332,Z2332⟩,⟨Z3563,Z7831,Z3563,Z3563⟩⟩,⟨⟨Z623,(R (R Z5146 u84 84) u124 124),Z623,Z623⟩,⟨(R Z1706 u98 98),(R (R Z5768 u48 48) u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2643,(R Z7299 u98 98),Z2643,Z2643⟩,Z3753⟩⟩,⟨⟨⟨Z161,Z4374,Z161,Z161⟩,⟨Z909,(R Z5418 u96 96),Z909,Z909⟩,⟨Z1936,(R Z6762 u52 52),Z1936,Z1936⟩,⟨(R u121 Z2957 121),Z7614,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4665 u48 48) u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5542 u107 107),Z1182,Z1182⟩,⟨Z2166,(R Z6887 u18 18),Z2166,Z2166⟩,⟨Z3388,(R Z7753 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z519,(R (R (R Z4984 u48 48) u96 96) u112 112),Z519,Z519⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5652 u96 96) u124 124) u127 127),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2412,Z7155,Z2412,Z2412⟩,Z3610⟩,⟨⟨Z654,(R (R Z5188 u84 84) u124 124),Z654,Z654⟩,⟨Z1779,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z1779,Z1779⟩,⟨Z2664,Z7392,Z2664,Z2664⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z719 7),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R (R Z5838 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u62 Z2777 62),(R Z7463 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4464 u96 96) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R (R Z5457 u48 48) u112 112),Z961,Z961⟩,⟨(R u71 Z2007 71),Z6817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7668 u85 85),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4824 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2245,Z6927,Z2245,Z2245⟩,⟨Z3454,(R Z7792 u52 52),Z3454,Z3454⟩⟩,⟨⟨Z573,(R (R Z5036 u48 48) u112 112),Z573,Z573⟩,⟨Z1563,Z5711,Z1563,Z1563⟩,⟨(R u57 Z2524 57),Z7247,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R (R Z4022 u48 48) u112 112),Z35,Z35⟩,⟨Z758,(R Z5267 u127 127),Z758,Z758⟩,⟨(R Z1866 u98 98),Z6003,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2854 120),(R (R Z7525 u18 18) u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z295,(R (R Z4528 u48 48) u112 112),Z295,Z295⟩,⟨Z1079,(R (R (R Z5492 u48 48) u112 112) u124 124),Z1079,Z1079⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6844 u28 28),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3318,(R Z7705 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4883 u48 48) u112 112),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1362 u28 28),(R Z5602 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7031,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩,⟨⟨Z589,(R (R Z5101 u84 84) u127 127),Z589,Z589⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5742 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7276 u52 52),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,(R (R Z5292 u48 48) u112 112),Z811,Z811⟩,⟨Z1911,Z6737,Z1911,Z1911⟩,⟨(R u57 Z2938 57),(R Z7591 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4627,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5523 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z6872 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7740 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z490 u90 90),Z4955,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1386,(R (R Z5631 u96 96) u127 127),Z1386,Z1386⟩,⟨(R (R Z2342 u110 110) u125 125),Z7121,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,Z7839,Z3569,Z3569⟩⟩,⟨⟨Z631,(R (R (R Z5163 u84 84) u107 107) u124 124),Z631,Z631⟩,⟨Z1724,(R (R (R Z5773 u48 48) u112 112) u127 127),Z1724,Z1724⟩,⟨Z2647,(R (R Z7310 u18 18) u28 28),Z2647,Z2647⟩,Z3763⟩⟩,⟨⟨⟨Z165,Z4391,Z165,Z165⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5424 u48 48) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6783 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7628 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z5549 u124 124),Z1196,Z1196⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z6891 u28 28),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3415,(R (R Z7757 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨Z540,(R (R Z4990 u96 96) u127 127),Z540,Z540⟩,⟨(R Z1470 u30 30),(R Z5661 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2420,Z7162,Z2420,Z2420⟩,Z3614⟩,⟨⟨Z667,Z5211,Z667,Z667⟩,⟨Z1791,(R (R Z5810 u107 107) u127 127),Z1791,Z1791⟩,⟨(R u120 Z2698 120),Z7416,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,Z5227,Z689,Z689⟩,⟨(R Z1815 u107 107),(R (R Z5818 u48 48) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2723,Z7443,Z2723,Z2723⟩⟩,⟨⟨Z189,(R (R Z4396 u48 48) u112 112),Z189,Z189⟩,⟨Z921,(R (R Z5434 u96 96) u107 107),Z921,Z921⟩,⟨Z1977,(R Z6791 u52 52),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R (R Z7644 u28 28) u85 85) u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4734,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),(R Z5555 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2200,Z6896,Z2200,Z2200⟩,⟨Z3425,(R (R Z7766 u28 28) u52 52),Z3425,Z3425⟩⟩,⟨⟨Z546,Z5006,Z546,Z546⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5680 u48 48) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7170 u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z5247,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1849,(R (R (R Z5845 u48 48) u112 112) u124 124),Z1849,Z1849⟩,⟨(R u62 Z2792 62),Z7473,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z270,Z4475,Z270,Z270⟩,⟨Z969,(R Z5471 u124 124),Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z6824 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7678 u85 85),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4847 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5582 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z6975 u85 85),Z2256,Z2256⟩,⟨Z3472,(R Z7800 u98 98),Z3472,Z3472⟩⟩,⟨⟨Z578,Z5043,Z578,Z578⟩,⟨Z1579,(R Z5721 u107 107),Z1579,Z1579⟩,⟨(R u121 Z2544 121),(R Z7254 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4077,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z779,Z5273,Z779,Z779⟩,⟨Z1879,Z6715,Z1879,Z1879⟩,⟨(R u128 (R u120 Z2909 120) 128),(R Z7547 u18 18),(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4554 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5504 u124 124),Z1114,Z1114⟩,⟨(R u120 Z2072 120),(R Z6856 u98 98),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3327,Z7713,Z3327,Z3327⟩⟩,⟨⟨Z462,(R (R (R Z4914 u48 48) u84 84) u112 112),Z462,Z462⟩,⟨Z1369,(R (R Z5608 u96 96) u107 107),Z1369,Z1369⟩,⟨Z2299,Z7044,Z2299,Z2299⟩,⟨Z3525,Z7824,Z3525,Z3525⟩⟩,⟨⟨Z594,(R (R Z5113 u84 84) u124 124),Z594,Z594⟩,⟨(R u1 Z1672 1),(R (R Z5752 u124 124) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7287,Z2632,Z2632⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z840 65),(R Z5301 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,Z6745,Z1922,Z1922⟩,⟨(R u57 Z2944 57),(R Z7596 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4652 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5533 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,(R Z6879 u52 52),Z2149,Z2149⟩,⟨Z3376,(R (R Z7745 u28 28) u98 98),Z3376,Z3376⟩⟩,⟨⟨Z500,(R Z4970 u107 107),Z500,Z500⟩,⟨Z1391,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z7144,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,(R Z7849 u52 52),Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R (R Z5172 u48 48) u84 84) u112 112),Z646,Z646⟩,⟨Z1735,(R (R Z5788 u124 124) u127 127),Z1735,Z1735⟩,⟨Z2655,(R Z7337 u85 85),Z2655,Z2655⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z5233 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1819,Z5823,Z1819,Z1819⟩,⟨Z2744,(R Z7450 u28 28),Z2744,Z2744⟩⟩,⟨⟨Z194,(R Z4416 u124 124),Z194,Z194⟩,⟨Z935,(R (R Z5447 u48 48) u112 112),Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z6808 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R (R (R Z7650 u28 28) u52 52) u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4774,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5560,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2208,Z6900,Z2208,Z2208⟩,⟨Z3441,(R Z7772 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z551,(R (R Z5014 u48 48) u112 112),Z551,Z551⟩,⟨Z1553,(R (R Z5689 u48 48) u112 112),Z1553,Z1553⟩,⟨(R (R Z2453 u107 107) u127 127),Z7195,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z742 71),Z5254,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1853,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z1853,Z1853⟩,⟨Z2842,Z7485,Z2842,Z2842⟩⟩,⟨⟨Z288,(R Z4506 u124 124),Z288,Z288⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5480 u107 107) u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z6834,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3228,(R (R Z7685 u52 52) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z427 65),Z4862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R Z2264 u48 48),(R Z6995 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3501,(R Z7808 u98 98),Z3501,Z3501⟩⟩,⟨⟨Z582,(R Z5052 u124 124),Z582,Z582⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5730 u124 124),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7261,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4094 u48 48) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z795,(R (R Z5283 u107 107) u124 124),Z795,Z795⟩,⟨Z1897,Z6726,Z1897,Z1897⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7563 u18 18),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4567,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5510 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2086 57),(R Z6860 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,Z7723,Z3337,Z3337⟩⟩,⟨⟨Z477,Z4927,Z477,Z477⟩,⟨Z1374,(R (R Z5621 u96 96) u107 107),Z1374,Z1374⟩,⟨Z2319,(R Z7072 u28 28),Z2319,Z2319⟩,⟨Z3547,(R Z7828 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z609,(R (R (R Z5131 u48 48) u84 84) u112 112),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5760 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z7291,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨Z157,Z4322,Z157,Z157⟩,⟨(R u65 Z853 65),(R Z5308 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6757,Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7608 u98 98),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z334,(R (R Z4658 u48 48) u112 112),Z334,Z334⟩,⟨(R u71 Z1174 71),Z5538,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u58 58),Z6884,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3384,(R Z7750 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z515,(R Z4979 u96 96),Z515,Z515⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5646 u96 96) u127 127),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u62 Z2367 62),(R (R Z7150 u52 52) u98 98),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3596⟩,⟨⟨Z651,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z651,Z651⟩,⟨Z1767,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1767,Z1767⟩,⟨Z2661,(R Z7361 u28 28),Z2661,Z2661⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z713 7),(R Z5237 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z5833 u124 124),Z1825,Z1825⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z7457,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨(R u7 Z1995 7),Z6813,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R Z7663 u85 85) u98 98),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4806 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5567 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2215,(R Z6920 u85 85),Z2215,Z2215⟩,⟨Z3447,Z7783,Z3447,Z3447⟩⟩,⟨⟨Z559,(R Z5025 u107 107),Z559,Z559⟩,⟨Z1559,(R Z5704 u127 127),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z7222,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3939 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z749 71),(R (R Z5261 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1863,(R Z5865 u127 127),Z1863,Z1863⟩,⟨(R Z2850 u56 56),(R (R Z7512 u18 18) u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z292,Z4523,Z292,Z292⟩,⟨Z1046,(R (R Z5488 u48 48) u112 112),Z1046,Z1046⟩,⟨(R Z2053 u56 56),(R (R Z6840 u28 28) u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3234 u64 64),(R Z7694 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z436,(R Z4870 u107 107),Z436,Z436⟩,⟨Z1355,(R (R Z5599 u96 96) u107 107),Z1355,Z1355⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7017,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3508,(R Z7812 u98 98),Z3508,Z3508⟩⟩,⟨⟨Z586,(R (R Z5071 u84 84) u124 124),Z586,Z586⟩,⟨(R Z1605 u127 127),(R (R (R Z5736 u48 48) u112 112) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2585 u18 18) u58 58),(R Z7267 u98 98),(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,Z3696⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4151 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z808 u96 96) u112 112),Z5288,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1902,Z6732,Z1902,Z1902⟩,⟨(R u120 Z2923 120),(R Z7588 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4619 u107 107) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5517 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6865,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7737 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z487 u90 90),(R Z4935 u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1379,(R Z5627 u96 96),Z1379,Z1379⟩,⟨Z2334,(R Z7097 u28 28),Z2334,Z2334⟩,⟨Z3564,(R Z7832 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z625,(R (R (R Z5150 u48 48) u84 84) u112 112),Z625,Z625⟩,⟨Z1714,(R (R Z5769 u48 48) u112 112),Z1714,Z1714⟩,⟨Z2644,Z7300,Z2644,Z2644⟩,Z3754⟩⟩,⟨⟨⟨Z162,Z4379,Z162,Z162⟩,⟨(R (R Z911 u84 84) u90 90),Z5419,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z6764,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7616 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z5543,Z1187,Z1187⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z6888,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3390,(R Z7754 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z522,(R Z4986 u96 96),Z522,Z522⟩,⟨Z1447,Z5653,Z1447,Z1447⟩,⟨Z2413,(R Z7156 u52 52),Z2413,Z2413⟩,Z3611⟩,⟨⟨Z657,(R (R Z5189 u84 84) u127 127),Z657,Z657⟩,⟨Z1787,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z1787,Z1787⟩,⟨Z2665,(R (R Z7401 u18 18) u28 28),Z2665,Z2665⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z720 7),(R Z5242 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R Z5839 u48 48) u112 112),Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R (R Z7466 u52 52) u98 98),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,Z4469,Z247,Z247⟩,⟨(R Z964 u84 84),(R Z5462 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R (R Z6819 u28 28) u85 85),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7669 u85 85),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4831 u48 48) u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),Z5572,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2246,(R Z6938 u98 98),Z2246,Z2246⟩,⟨Z3458,Z7793,Z3458,Z3458⟩⟩,⟨⟨Z574,(R (R Z5037 u48 48) u112 112),Z574,Z574⟩,⟨Z1566,Z5713,Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z7248 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z761,(R Z5268 u107 107),Z761,Z761⟩,⟨(R Z1867 u98 98),Z6031,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2855 120),(R (R Z7527 u18 18) u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R (R Z5493 u48 48) u112 112) u127 127),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u120 Z2059 120),(R Z6845 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3319,(R Z7707 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4884 u48 48) u112 112),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1363 u28 28),(R Z5603 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7032 u52 52),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3519,Z7820,Z3519,Z3519⟩⟩,⟨⟨Z590,(R Z5103 u84 84),Z590,Z590⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5743,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7277,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u84 84) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5293 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z6738 u28 28),Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R Z7592 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4632,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z5524,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6874,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R (R Z7741 u28 28) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4959 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1387,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1387,Z1387⟩,⟨(R (R Z2344 u110 110) u125 125),Z7127,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,Z7843,Z3570,Z3570⟩⟩,⟨⟨Z632,(R (R (R Z5165 u48 48) u84 84) u112 112),Z632,Z632⟩,⟨Z1726,(R Z5777 u124 124),Z1726,Z1726⟩,⟨Z2648,(R Z7320 u85 85),Z2648,Z2648⟩,Z3776⟩⟩,⟨⟨⟨Z166,Z4392,Z166,Z166⟩,⟨(R Z915 u90 90),Z5425,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6785 u98 98),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z3018,Z7629,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4671 u48 48) u112 112) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,(R Z5550 u127 127),Z1199,Z1199⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z6892,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,⟨Z3417,(R Z7759 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R Z541 u107 107),Z4991,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5665 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2423 u48 48),Z7166,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3615⟩,⟨⟨(R Z677 u30 30),Z5214,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1794,(R (R Z5812 u107 107) u124 124),Z1794,Z1794⟩,⟨(R u120 Z2704 120),(R Z7427 u85 85),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z5228 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1816 u107 107),(R (R Z5819 u48 48) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,(R Z7444 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z190 u84 84),Z4399,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z924,(R (R (R Z5436 u48 48) u96 96) u112 112),Z924,Z924⟩,⟨(R u7 Z1981 7),(R (R Z6796 u18 18) u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R (R Z7645 u28 28) u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4744 u48 48) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R (R Z5557 u107 107) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2202,Z6897,Z2202,Z2202⟩,⟨Z3427,(R Z7767 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z547,Z5008,Z547,Z547⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),(R Z5685 u124 124),(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7171,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),Z5248,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1850,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1850,Z1850⟩,⟨Z2825,Z7479,Z2825,Z2825⟩⟩,⟨⟨Z285,(R (R Z4486 u48 48) u112 112),Z285,Z285⟩,⟨Z976,(R (R (R Z5474 u48 48) u107 107) u112 112),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z6831 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3181 62),(R Z7682 u85 85),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4852 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5583 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2257,(R (R Z6980 u52 52) u85 85),Z2257,Z2257⟩,⟨Z3475,(R (R Z7801 u52 52) u98 98),Z3475,Z3475⟩⟩,⟨⟨Z579,(R Z5045 u124 124),Z579,Z579⟩,⟨Z1590,(R (R Z5723 u107 107) u124 124),Z1590,Z1590⟩,⟨(R u121 Z2547 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4079,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z780 u48 48),(R Z5275 u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1883,Z6716,Z1883,Z1883⟩,⟨(R u120 Z2910 120),(R Z7548 u18 18),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4559,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5505 u127 127),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u120 Z2075 120),(R Z6857 u98 98),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3328,Z7714,Z3328,Z3328⟩⟩,⟨⟨Z467,(R (R Z4919 u84 84) u124 124),Z467,Z467⟩,⟨Z1370,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1370,Z1370⟩,⟨Z2310,Z7046,Z2310,Z2310⟩,⟨Z3528,(R Z7825 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z597,(R (R Z5114 u84 84) u127 127),Z597,Z597⟩,⟨Z1680,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1680,Z1680⟩,⟨(R Z2634 u52 52),(R Z7288 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4221,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z6747,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z7601,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4654 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5534,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6880,Z2151,Z2151⟩,⟨Z3378,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z503,(R (R Z4972 u48 48) u112 112),Z503,Z503⟩,⟨Z1392,(R Z5638 u96 96),Z1392,Z1392⟩,⟨(R u62 Z2356 62),(R Z7145 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,Z7850,Z3589,Z3589⟩⟩,⟨⟨Z647,(R (R (R Z5173 u48 48) u84 84) u112 112),Z647,Z647⟩,⟨Z1736,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1736,Z1736⟩,⟨Z2656,Z7349,Z2656,Z2656⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z705,(R Z5234 u127 127),Z705,Z705⟩,⟨Z1820,(R Z5827 u127 127),Z1820,Z1820⟩,⟨Z2745,(R (R Z7451 u28 28) u52 52),Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4419 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,Z5449,Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z6810 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R (R Z7651 u28 28) u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4775 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5562,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2209,(R Z6909 u98 98),Z2209,Z2209⟩,⟨Z3443,(R Z7775 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z5019 u124 124),Z553,Z553⟩,⟨Z1554,(R (R (R Z5691 u48 48) u112 112) u124 124),Z1554,Z1554⟩,⟨Z2507,(R Z7200 u52 52),Z2507,Z2507⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z745 71),(R Z5256 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1854,(R Z5858 u124 124),Z1854,Z1854⟩,⟨Z2843,(R (R Z7491 u18 18) u28 28),Z2843,Z2843⟩⟩,⟨⟨Z289,(R Z4510 u127 127),Z289,Z289⟩,⟨Z1025,(R (R Z5481 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2024,Z6835,Z2024,Z2024⟩,⟨Z3231,(R (R Z7689 u28 28) u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),Z4864,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R Z5596 u96 96) u124 124),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2266,(R Z6996 u28 28),Z2266,Z2266⟩,⟨Z3503,(R Z7809 u98 98),Z3503,Z3503⟩⟩,⟨⟨Z583,(R Z5053 u127 127),Z583,Z583⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5732 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2560,Z7264,Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z805 u96 96),(R (R Z5284 u107 107) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1898,(R Z6729 u52 52),Z1898,Z1898⟩,⟨(R u120 Z2914 120),(R (R Z7564 u18 18) u52 52),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4587 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5512 u96 96) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R Z6861 u52 52) u98 98),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,Z7727,Z3339,Z3339⟩⟩,⟨⟨Z479,(R Z4928 u107 107),Z479,Z479⟩,⟨Z1375,(R (R (R Z5624 u96 96) u107 107) u127 127),Z1375,Z1375⟩,⟨Z2320,Z7075,Z2320,Z2320⟩,⟨Z3548,Z7829,Z3548,Z3548⟩⟩,⟨⟨Z620,(R (R Z5136 u84 84) u124 124),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R Z5761 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R Z7292 u52 52),Z2640,Z2640⟩,Z3737⟩⟩,⟨⟨⟨Z158,(R (R Z4342 u48 48) u112 112),Z158,Z158⟩,⟨(R Z859 u85 85),(R Z5309 u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1930,Z6759,Z1930,Z1930⟩,⟨(R u121 Z2955 121),(R (R Z7610 u52 52) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4659 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5540 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u58 58),Z6885,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3385,(R Z7751 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z517,(R Z4980 u96 96),Z517,Z517⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5648 u96 96) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2368 62),Z7152,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3606⟩,⟨⟨Z652,(R (R Z5182 u84 84) u127 127),Z652,Z652⟩,⟨Z1770,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1770,Z1770⟩,⟨Z2662,(R Z7370 u98 98),Z2662,Z2662⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z714 7),(R (R Z5238 u96 96) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R Z5834 u127 127),Z1827,Z1827⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z7458,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R Z5455 u107 107),Z954,Z954⟩,⟨(R u7 Z1996 7),Z6814,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7666 u85 85) u98 98),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4819 u48 48) u112 112),Z386,Z386⟩,⟨(R u57 Z1250 57),(R (R Z5568 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,(R Z6924 u98 98),Z2242,Z2242⟩,⟨Z3451,Z7787,Z3451,Z3451⟩⟩,⟨⟨Z561,(R (R Z5027 u107 107) u124 124),Z561,Z561⟩,⟨Z1560,(R (R Z5707 u124 124) u127 127),Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R (R Z7236 u52 52) u85 85),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3947 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z751 71),Z5262,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1864,(R (R Z5868 u124 124) u127 127),Z1864,Z1864⟩,⟨Z2851,(R (R Z7520 u18 18) u52 52),Z2851,Z2851⟩⟩,⟨⟨Z293,(R (R Z4526 u48 48) u112 112),Z293,Z293⟩,⟨Z1049,(R (R Z5489 u48 48) u112 112),Z1049,Z1049⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6841 u28 28),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R Z3235 u64 64),(R (R Z7695 u28 28) u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4874 u107 107) u124 124),Z440,Z440⟩,⟨Z1358,(R Z5600 u96 96),Z1358,Z1358⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z7019,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3512,(R (R Z7813 u52 52) u98 98),Z3512,Z3512⟩⟩,⟨⟨Z587,(R Z5088 u84 84),Z587,Z587⟩,⟨Z1614,(R (R (R Z5737 u48 48) u112 112) u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R Z7270 u52 52) u98 98),(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R (R Z4154 u84 84) u107 107),Z88,Z88⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5290 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1903,Z6733,Z1903,Z1903⟩,⟨(R u128 (R u120 Z2924 120) 128),(R (R Z7589 u28 28) u98 98),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4620 u107 107) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5519 u96 96) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6866,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7738 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z488,(R Z4936 u127 127),Z488,Z488⟩,⟨Z1381,(R Z5628 u96 96),Z1381,Z1381⟩,⟨Z2336,Z7100,Z2336,Z2336⟩,⟨Z3566,Z7834,Z3566,Z3566⟩⟩,⟨⟨Z628,(R (R Z5155 u84 84) u124 124),Z628,Z628⟩,⟨Z1715,(R (R Z5770 u48 48) u112 112),Z1715,Z1715⟩,⟨Z2645,Z7302,Z2645,Z2645⟩,Z3756⟩⟩,⟨⟨⟨Z163,Z4383,Z163,Z163⟩,⟨(R (R Z912 u84 84) u90 90),Z5420,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1949,(R Z6767 u85 85),Z1949,Z1949⟩,⟨(R u121 Z2962 121),Z7623,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R (R Z5544 u48 48) u112 112),Z1193,Z1193⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6889 u85 85),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3412,(R Z7755 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z525,(R Z4987 u96 96),Z525,Z525⟩,⟨Z1461,(R (R Z5656 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2415,Z7157,Z2415,Z2415⟩,Z3612⟩,⟨⟨Z663,(R (R (R Z5192 u84 84) u124 124) u127 127),Z663,Z663⟩,⟨Z1788,(R (R Z5806 u107 107) u127 127),Z1788,Z1788⟩,⟨(R u120 Z2693 120),(R Z7413 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z722 7),(R Z5243 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R (R (R Z5841 u48 48) u112 112) u124 124),Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z7467 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z267,Z4472,Z267,Z267⟩,⟨(R Z966 u84 84),(R Z5463 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),(R (R Z6821 u85 85) u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7671 u52 52) u85 85),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),Z4838,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),(R Z5576 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6939,Z2250,Z2250⟩,⟨Z3469,(R Z7794 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z575,(R (R Z5038 u48 48) u112 112),Z575,Z575⟩,⟨Z1569,(R Z5715 u124 124),Z1569,Z1569⟩,⟨(R u121 Z2538 121),(R (R Z7249 u28 28) u98 98),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z764,(R (R Z5270 u48 48) u112 112),Z764,Z764⟩,⟨(R Z1870 u98 98),Z6075,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2858 120),(R (R (R Z7529 u18 18) u28 28) u52 52),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z298,Z4536,Z298,Z298⟩,⟨(R (R Z1098 u18 18) u30 30),Z5494,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u120 Z2062 120),(R (R Z6846 u28 28) u52 52),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3321,(R Z7708 u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4885 u48 48) u112 112),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1364 u28 28),(R Z5604 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z7033,Z2295,Z2295⟩,⟨Z3521,(R Z7821 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z591,(R (R Z5106 u84 84) u107 107),Z591,Z591⟩,⟨Z1659,(R Z5746 u127 127),Z1659,Z1659⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z7278,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4186 u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z825 1),(R (R Z5294 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1919,(R Z6740 u98 98),Z1919,Z1919⟩,⟨(R u57 Z2940 57),(R Z7593 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4649 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5525 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),Z6875,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,(R (R Z7742 u28 28) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R Z492 u90 90),Z4961,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1388,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7129 u28 28) u98 98),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,(R Z7844 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z635,(R Z5168 u84 84),Z635,Z635⟩,⟨Z1727,(R Z5778 u127 127),Z1727,Z1727⟩,⟨Z2649,(R Z7322 u28 28),Z2649,Z2649⟩,Z3778⟩⟩,⟨⟨⟨Z182,(R (R Z4393 u48 48) u112 112),Z182,Z182⟩,⟨(R (R Z916 u84 84) u90 90),Z5426,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6786,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R Z7630 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4691 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),(R Z5551 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,(R Z6893 u98 98),Z2194,Z2194⟩,⟨Z3420,(R (R Z7761 u28 28) u52 52),Z3420,Z3420⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4995 u48 48) u112 112),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1472 u30 30),Z5668,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2425 u48 48),Z7167,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3616⟩,⟨⟨Z679,(R (R Z5215 u48 48) u112 112),Z679,Z679⟩,⟨Z1797,(R (R Z5813 u107 107) u127 127),Z1797,Z1797⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7430 u85 85),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z702 u94 94) u110 110),Z5230,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1817 u107 107),(R (R (R Z5821 u48 48) u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,(R Z7446 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R Z191 u84 84),Z4404,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z926,(R Z5438 u96 96),Z926,Z926⟩,⟨(R u7 Z1984 7),(R (R Z6804 u18 18) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),(R (R Z7648 u28 28) u85 85),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4749 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5558 u107 107) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2204,Z6898,Z2204,Z2204⟩,⟨Z3428,(R (R Z7768 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z5010 u124 124),Z548,Z548⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R Z5687 u48 48) u112 112),(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7176 u85 85),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),(R Z5249 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1851,(R (R (R Z5848 u48 48) u112 112) u124 124),Z1851,Z1851⟩,⟨Z2836,Z7483,Z2836,Z2836⟩⟩,⟨⟨Z286,Z4494,Z286,Z286⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5475 u107 107),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3191 62),(R (R Z7683 u52 52) u85 85),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4859 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R Z5586 u124 124) u127 127),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z6985,Z2258,Z2258⟩,⟨Z3498,(R Z7802 u98 98),Z3498,Z3498⟩⟩,⟨⟨Z580,Z5047,Z580,Z580⟩,⟨Z1591,(R (R Z5725 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u121 Z2548 121),(R Z7256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z783 u48 48),(R Z5276 u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1893,(R Z6723 u98 98),Z1893,Z1893⟩,⟨(R u120 Z2911 120),(R (R Z7550 u18 18) u52 52),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4562 u48 48) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5508 u124 124) u127 127),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R Z6858 u98 98),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3331,(R Z7716 u52 52),Z3331,Z3331⟩⟩,⟨⟨Z470,Z4922,Z470,Z470⟩,⟨Z1372,(R (R Z5615 u96 96) u124 124),Z1372,Z1372⟩,⟨Z2316,Z7052,Z2316,Z2316⟩,⟨Z3531,Z7826,Z3531,Z3531⟩⟩,⟨⟨Z598,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z598,Z598⟩,⟨(R u65 Z1698 65),(R Z5755 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z7289,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨Z141,Z4223,Z141,Z141⟩,⟨(R u65 Z847 65),(R Z5305 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R Z6754 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2946 57),(R Z7605 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4655 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5535 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,(R Z6881 u52 52),Z2154,Z2154⟩,⟨Z3380,(R (R Z7747 u28 28) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z512,Z4975,Z512,Z512⟩,⟨Z1393,(R (R Z5642 u96 96) u127 127),Z1393,Z1393⟩,⟨(R u62 Z2358 62),(R Z7146 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,(R Z7851 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z649,(R (R (R Z5174 u48 48) u84 84) u112 112),Z649,Z649⟩,⟨Z1738,(R (R Z5794 u107 107) u124 124),Z1738,Z1738⟩,⟨Z2658,(R Z7358 u28 28),Z2658,Z2658⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z707 7),(R Z5235 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5830 u124 124),Z1822,Z1822⟩,⟨Z2757,(R Z7452 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R Z5452 u124 124),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6811,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z7656 u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4777 u48 48) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5564 u124 124),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2210,Z6911,Z2210,Z2210⟩,⟨Z3445,Z7778,Z3445,Z3445⟩⟩,⟨⟨Z555,(R (R (R Z5022 u48 48) u107 107) u112 112),Z555,Z555⟩,⟨Z1557,(R (R (R Z5692 u48 48) u112 112) u127 127),Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R Z7217 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z746 71),Z5258,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1861,(R Z5859 u127 127),Z1861,Z1861⟩,⟨(R Z2848 u56 56),(R (R Z7499 u18 18) u52 52),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,Z4515,Z290,Z290⟩,⟨Z1032,Z5482,Z1032,Z1032⟩,⟨Z2030,(R Z6837 u52 52),Z2030,Z2030⟩,⟨(R Z3232 u64 64),(R Z7690 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5597 u96 96) u127 127),Z1341,Z1341⟩,⟨(R Z2268 u48 48),(R Z6997 u28 28),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3505,(R (R Z7810 u52 52) u98 98),Z3505,Z3505⟩⟩,⟨⟨Z584,(R (R Z5056 u124 124) u127 127),Z584,Z584⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5733 u48 48) u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),(R Z7265 u98 98),(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z806 u112 112),(R (R Z5285 u48 48) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1899,Z6730,Z1899,Z1899⟩,⟨(R u128 (R u120 Z2921 120) 128),(R (R Z7568 u28 28) u85 85),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6863,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R Z7728 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z481,(R (R Z4930 u48 48) u112 112),Z481,Z481⟩,⟨Z1376,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1376,Z1376⟩,⟨Z2321,Z7077,Z2321,Z2321⟩,⟨Z3550,(R Z7830 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z621,(R (R (R Z5141 u48 48) u84 84) u112 112),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,(R Z7295 u85 85),Z2642,Z2642⟩,Z3739⟩⟩,⟨⟨⟨Z160,Z4347,Z160,Z160⟩,⟨Z897,(R (R Z5312 u124 124) u127 127),Z897,Z897⟩,⟨Z1931,Z6760,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7613,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4660 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1177 u85 85),(R Z5541 u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R Z2162 u58 58),Z6886,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3386,(R (R Z7752 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z518,(R (R Z4982 u96 96) u107 107),Z518,Z518⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5649 u96 96) u127 127),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2401,Z7153,Z2401,Z2401⟩,Z3608⟩,⟨⟨Z653,(R (R Z5185 u84 84) u124 124),Z653,Z653⟩,⟨Z1773,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1773,Z1773⟩,⟨Z2663,Z7378,Z2663,Z2663⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z716 7),(R Z5239 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R (R Z5837 u124 124) u127 127),Z1829,Z1829⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),(R Z7461 u98 98),(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4446 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z5456,Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6816 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7667 u85 85),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4821,Z387,Z387⟩,⟨(R u57 Z1251 57),(R (R (R Z5570 u48 48) u112 112) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2244,Z6925,Z2244,Z2244⟩,⟨Z3452,Z7791,Z3452,Z3452⟩⟩,⟨⟨Z564,(R (R Z5029 u48 48) u112 112),Z564,Z564⟩,⟨Z1562,(R (R Z5710 u48 48) u112 112),Z1562,Z1562⟩,⟨(R u57 Z2522 57),Z7241,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z754,(R Z5266 u124 124),Z754,Z754⟩,⟨(R Z1865 u98 98),(R (R Z5871 u124 124) u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2852 120),(R (R Z7522 u18 18) u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z294,(R (R Z4527 u48 48) u112 112),Z294,Z294⟩,⟨Z1076,(R (R Z5490 u48 48) u112 112),Z1076,Z1076⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6843 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3317,Z7701,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4876 u48 48) u112 112),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1361,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1361,Z1361⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7020 u52 52),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3515,(R Z7814 u98 98),Z3515,Z3515⟩⟩,⟨⟨Z588,(R (R (R Z5095 u48 48) u84 84) u112 112),Z588,Z588⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5741 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z7273,Z2590,Z2590⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5291 u127 127),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1905,Z6735,Z1905,Z1905⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7590 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4624 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5520 u96 96) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6867 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7739 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R Z489 u90 90),(R Z4953 u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1384,(R (R Z5630 u96 96) u124 124),Z1384,Z1384⟩,⟨Z2339,Z7106,Z2339,Z2339⟩,⟨Z3568,Z7837,Z3568,Z3568⟩⟩,⟨⟨Z629,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z629,Z629⟩,⟨Z1723,(R (R (R Z5772 u48 48) u112 112) u124 124),Z1723,Z1723⟩,⟨Z2646,Z7303,Z2646,Z2646⟩,Z3757⟩⟩,⟨⟨⟨Z164,(R Z4387 u107 107),Z164,Z164⟩,⟨(R Z913 u84 84),(R Z5422 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,Z6772,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7627,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4668 u48 48) u112 112) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1194,Z5547,Z1194,Z1194⟩,⟨(R (R Z2186 u98 98) u122 122),Z6890,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3413,(R Z7756 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z531,(R (R Z4989 u96 96) u124 124),Z531,Z531⟩,⟨(R Z1469 u30 30),Z5659,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z7158,Z2418,Z2418⟩,Z3613⟩,⟨⟨Z665,Z5208,Z665,Z665⟩,⟨Z1790,(R (R Z5809 u107 107) u124 124),Z1790,Z1790⟩,⟨Z2695,(R Z7415 u98 98),Z2695,Z2695⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),(R (R Z5245 u96 96) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1842 u52 52),(R (R (R Z5842 u48 48) u112 112) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2789 62),Z7469,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z268,Z4473,Z268,Z268⟩,⟨(R Z967 u84 84),(R (R Z5466 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6822 u85 85),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7672 u85 85),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4842 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5579 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,Z6941,Z2251,Z2251⟩,⟨Z3470,(R Z7798 u98 98),Z3470,Z3470⟩⟩,⟨⟨Z576,(R (R (R Z5040 u48 48) u112 112) u124 124),Z576,Z576⟩,⟨Z1571,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1571,Z1571⟩,⟨(R u121 Z2541 121),(R Z7250 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z770,Z5271,Z770,Z770⟩,⟨Z1871,(R Z6411 u28 28),Z1871,Z1871⟩,⟨Z2863,(R (R Z7530 u18 18) u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z304 7),(R Z4551 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5498 u127 127),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u120 Z2068 120),(R Z6847 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3323,(R (R Z7710 u52 52) u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z457 26),(R (R (R Z4887 u48 48) u112 112) u124 124),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1366 u28 28),(R (R Z5606 u96 96) u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2296,(R Z7034 u52 52),Z2296,Z2296⟩,⟨Z3522,Z7822,Z3522,Z3522⟩⟩,⟨⟨Z592,(R (R (R Z5108 u48 48) u84 84) u112 112),Z592,Z592⟩,⟨(R u1 Z1663 1),(R Z5748 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7281 u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4199,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z827 1),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1920,Z6741,Z1920,Z1920⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4650 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R Z5530 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R Z6876 u52 52),Z2136,Z2136⟩,⟨Z3373,(R (R Z7743 u28 28) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4964 u124 124),Z493,Z493⟩,⟨Z1389,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7130 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,Z7845,Z3574,Z3574⟩⟩,⟨⟨Z641,(R (R Z5170 u84 84) u124 124),Z641,Z641⟩,⟨Z1729,(R Z5784 u124 124),Z1729,Z1729⟩,⟨Z2651,(R Z7332 u85 85),Z2651,Z2651⟩,Z3780⟩⟩,⟨⟨⟨Z185,(R (R Z4394 u48 48) u112 112),Z185,Z185⟩,⟨Z917,(R Z5429 u124 124),Z917,Z917⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z6787,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),(R Z7636 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4716 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5552 u48 48) u107 107) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z6894,Z2196,Z2196⟩,⟨Z3422,(R Z7763 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z544 u107 107),(R Z5000 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1485,(R Z5670 u124 124),Z1485,Z1485⟩,⟨(R Z2426 u48 48),(R Z7168 u52 52),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3619⟩,⟨⟨Z680,(R Z5221 u127 127),Z680,Z680⟩,⟨(R Z1813 u107 107),(R (R (R Z5816 u107 107) u124 124) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,(R Z7436 u98 98),Z2719,Z2719⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36301 ok36301)
