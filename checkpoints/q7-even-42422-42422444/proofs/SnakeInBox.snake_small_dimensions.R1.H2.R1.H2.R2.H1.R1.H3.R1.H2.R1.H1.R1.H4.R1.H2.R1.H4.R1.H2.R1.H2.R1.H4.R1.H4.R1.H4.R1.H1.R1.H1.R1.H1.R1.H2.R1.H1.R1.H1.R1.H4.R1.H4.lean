import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94561624227851) (lf 57349) (lf 57349)) (node (lf 15436406946) (lf 9371810775139363586092) (lf 15436406946) (lf 15436406946)) (node (lf 59928551710733) (lf 101166881923120) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023603) (lf 936849887898239002) (lf 2023603) (lf 2023603))) (node (node (lf 11610988677) (lf 8633778871607937433624) (lf 11610988677) (lf 11610988677)) (node (lf 7449468971) (lf 1008908577555300406) (lf 7449468971) (lf 7449468971)) (node (lf 14161600663) (lf 7674638242969750470664) (lf 14161600663) (lf 14161600663)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 1116978477548240924) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672799) (lf 9371900854828492554298) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114603743) (lf 828755799320117260) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 7674755366246876266558) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 128649974415400) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 128656551526476) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266164902) (lf 1044936278552674324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162463))) (node (node (node (lf 1335443) (lf 123151745204235) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8634058105779951190060) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 5534689829625983565832) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 828753601639006240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1450125) (lf 954846689523826712) (lf 1450125) (lf 1450125)) (node (lf 3557187603) (lf 1053952271081603126) (lf 3557187603) (lf 3557187603)) (node (lf 8120868889) (lf 7674737322161552801800) (lf 8120868889) (lf 8120868889)) (node (lf 3227925) (lf 8781559997477323096102) (lf 3227925) (lf 3227925))) (node (node (lf 1677893641) (lf 1116978477548355612) (lf 1677893641) (lf 1677893641)) (node (lf 106115691389105) (lf 8633995066380284166208) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 7674737324360576057356) (lf 6913024035) (lf 6913024035)) (lf 3522875)) (node (node (lf 10625756967207516225564) (lf 1008911876090232872) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7047028807) (lf 9371999948313946046548) (lf 7047028807) (lf 7047028807)) (node (lf 61030076604459) (lf 5903651740395191353366) (lf 61030076604459) (lf 61030076604459)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 918844280247222279) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 126450682740788) (lf 128654404575394) (lf 128654404575394)) (node (lf 1513262256791076936) (lf 7453160220494521352200) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007725) (lf 7674701306558673305632) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 7379535382582227583000) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1008926169741606966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569931) (lf 7010429357724455305228) (lf 14698569931) (lf 14698569931)) (node (lf 3440925) (lf 999900284157935664) (lf 3440925) (lf 3440925))) (node (node (lf 828750302635262088) (lf 9371846795140289593372) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15235326147) (lf 136352327729216) (lf 15235326147) (lf 15235326147)) (node (lf 15571108036) (lf 7231817312605183361044) (lf 15571108036) (lf 15571108036)) (lf 3342661)) (node (node (lf 6644097059) (lf 14227767336) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 9150639026026098540640) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 7305703369191469744150) (lf 7315497005) (lf 7315497005)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1144037459110920203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532859376786292748) (lf 14227767348) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916691) (lf 7231862342004387381256) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122309) (lf 9150539907251877609496) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 1745053) (lf 7305604284502109274124) (lf 1745053) (lf 1745053)) (node (lf 3309863) (lf 891820490707484740) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 9150593952646429409308) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495683) (lf 126457259802696) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777123) (lf 7674584206371291693076) (lf 131407277777123) (lf 131407277777123)) (lf 3260753)) (node (node (lf 10773096719422698307588) (lf 11543150636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99739700883462732043010058) (lf 101164466003980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17047609574) (lf 6125039693076896153626) (lf 17047609574) (lf 17047609574)) (lf 864774695634010119)))) (node (node (node (node (lf 548869) (lf 11543085063) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531386380) (lf 909831586185822270) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 135255098540210) (lf 7453376403172240179226) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 95118293049477) (lf 864774695634141208) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 900825483422728246) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577519767) (lf 909828288926007304) (lf 16577519767) (lf 16577519767)) (node (lf 3244301) (lf 936849888703545382) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 8486276978811053899804) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251522628260181950494) (lf 9371954898024021098554) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338129) (lf 7674638245168773726220) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 7674737355146901635140) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 105557411676200) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106338197510) (lf 8265123246295321624660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 7305793440084505690132) (lf 66527500754985) (lf 66527500754985)) (lf 3342687))) (node (node (node (lf 1089541) (lf 139646432886795) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 123156845821996) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 6124985639985762959368) (lf 7449731147) (lf 7449731147)) (node (lf 2023655) (lf 8781397864592202580000) (lf 2023655) (lf 2023655))) (node (node (lf 1712265) (lf 837753097467379736) (lf 1712265) (lf 1712265)) (node (lf 102266595197074) (lf 954875276826345526) (lf 102266595197074) (lf 102266595197074)) (node (lf 8120770585) (lf 8560199052099731406856) (lf 8120770585) (lf 8120770585)) (node (lf 3227927) (lf 909828291207708714) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462613) (lf 102265050841116) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624272048) (lf 8634031095177303195712) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925347) (lf 8781559983183671934988) (lf 1925347) (lf 1925347)) (lf 3277119)) (node (node (lf 12953329821) (lf 918844280247222312) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874309) (lf 8634085152666482901082) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288167125515646877738) (lf 7010483406417541988374) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342703))) (node (node (node (lf 13221601413) (lf 13422362635) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 12482723892) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 6051225685288554807304) (lf 15101206733) (lf 15101206733)) (node (lf 14093884496544902529118) (lf 7674728328156437577760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261784) (lf 1053965465221333046) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7453367408067613327408) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 8633995070778330677320) (lf 14161633475) (lf 14161633475)) (node (lf 15570862244) (lf 8559982885914686996500) (lf 15570862244) (lf 15570862244)) (lf 3260743)) (node (node (lf 15235063971) (lf 1053962166686400552) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 128658296356966) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 1044936278686892054) (lf 69826438324271) (lf 69826438324271)) (lf 3416479))) (node (node (node (lf 109961364447364) (lf 16643981319) (lf 109961364447364) (lf 109961364447364)) (node (lf 95119232770189) (lf 1117012562409111604) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453277329477995986980) (lf 3252619) (lf 3252619))) (node (node (lf 117108257235091) (lf 9150593950447406153752) (lf 117108257235091) (lf 117108257235091)) (node (lf 104466155454618) (lf 105565599039546) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034767) (lf 6125039685380314759180) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 936857586492899398) (lf 3162411) (lf 3162411))) (node (node (lf 1279039888305635348) (lf 136349911810076) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14295834821) (lf 9372062992111659581512) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 7305658332095684329492) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 1368103) (lf 918828887084285996) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 909811794976522266) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007735) (lf 7305631313796454940698) (lf 1007735) (lf 1007735)) (lf 85765396856843)))) (node (node (node (node (lf 548875) (lf 116553870114827) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 9150503889449974857772) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 5460866824533992112136) (lf 14027432139) (lf 14027432139)) (node (lf 2023543) (lf 8560226083593100328986) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 1053925882802274328) (lf 385035) (lf 385035)) (node (lf 1369121227842879528) (lf 1035933474257109046) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135254024700054) (lf 7305766411889671651336) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162383) (lf 7453340380972290916390) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1035913683047710748) (lf 18143619768341) (lf 18143619768341)) (node (lf 139650863194298) (lf 136351925076026) (lf 139650863194298) (lf 139650863194298)) (node (lf 1585320401457250336) (lf 936849886958714892) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359031) (lf 8781695123058330501190) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 442408) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 8634085149367948017748) (lf 126457260597442) (lf 126457260597442)) (node (lf 16712016103) (lf 7674737328758622568468) (lf 16712016103) (lf 16712016103)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 1144016568389681163) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9150638997438796218412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 7231790284410349322248) (lf 1712209) (lf 1712209)) (node (lf 16712122600) (lf 7305703374689027883040) (lf 16712122600) (lf 16712122600))) (node (node (lf 936845490254872712) (lf 954846689523843096) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1387172460461588500) (lf 1117004865827602486) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7453376411968333201450) (lf 3162395) (lf 3162395))) (node (node (lf 101715631349909) (lf 8486367050803601473564) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115221553312) (lf 119859653066816) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 6493929535256949604372) (lf 15504007363) (lf 15504007363)) (lf 3408193)) (node (node (lf 123708011454617) (lf 1117002666804314152) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 128657491050586) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 7305649325995941199894) (lf 129207851638955) (lf 129207851638955)) (lf 3424627))) (node (node (node (lf 73735) (lf 14227767307) (lf 73735) (lf 73735)) (node (lf 59926403964965) (lf 1008916274136809524) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 7674539163777948139528) (lf 6107603027) (lf 6107603027)) (node (lf 140204310388959) (lf 8191264183819008819232) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 15435874358) (lf 34638576115739) (lf 34638576115739)) (node (lf 1843419) (lf 6493929530858903093260) (lf 1843419) (lf 1843419)) (node (lf 3293473) (lf 8560199074089963962416) (lf 3293473) (lf 3293473))) (node (node (lf 102814874558611) (lf 116558702215196) (lf 102814874558611) (lf 102814874558611)) (node (lf 42336097181763) (lf 9150539933640156676168) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616103) (lf 7231844334202947633172) (lf 61029942616103) (lf 61029942616103)) (lf 3195211)) (node (node (lf 12013887651) (lf 15033172008) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 139653681234026) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503516619794991923246) (lf 7453367393773962166294) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325))) (node (node (node (lf 614411) (lf 6346382606463792283672) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 1144040757645852724) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704818709) (lf 7453232278088559411208) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 7453340379872779288612) (lf 3350935) (lf 3350935))) (node (node (lf 7822122132367603810436) (lf 136349643374616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 7305631306099873546252) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309867) (lf 999913478834339920) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397525) (lf 954857684640038952) (lf 88521223397525) (lf 88521223397525)) (node (lf 13758931077) (lf 9150539935839179931724) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 7453250299084138692628) (lf 127008828350631) (lf 127008828350631)) (lf 3227993)) (node (node (lf 56628540153895) (lf 1116987273641377836) (lf 56628540153895) (lf 56628540153895)) (node (lf 128657491853515) (lf 101166076616740) (lf 128657491853515) (lf 128657491853515)) (node (lf 1007699) (lf 6493992588950267789338) (lf 1007699) (lf 1007699)) (lf 981870486713761803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432870411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388331929636) (lf 116559775957036) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13758931085) (lf 6124949611188743929864) (lf 13758931085) (lf 13758931085)) (node (lf 8523800679) (lf 7305649331493499338784) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 7822194189957278826520) (lf 647215) (lf 647215)) (node (lf 12886352044) (lf 918844280247222326) (lf 12886352044) (lf 12886352044)) (node (lf 8120967253) (lf 7305793433487435923464) (lf 8120967253) (lf 8120967253)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 864776894657511452) (lf 2214797335) (lf 2214797335)) (node (lf 35738356162593) (lf 109964048269376) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 7674701295563557027852) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359035) (lf 8781695128555888640080) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293661) (lf 1053944574500093992) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 126458065109076) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 8560226080294565445652) (lf 136355080093896) (lf 136355080093896)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 1008911876090232839) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 105557411676212) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 5903633718300100444168) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 936849888300892192) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 10200989720) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 1053958868151468086) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844702937114) (lf 6124985642184786214924) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293467) (lf 8781559999676346351658) (lf 3293467) (lf 3293467))) (node (node (lf 720660063086346376) (lf 9371810766343270563868) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 9371954901322555981888) (lf 5033746499) (lf 5033746499)) (node (lf 15638225093) (lf 7674521155976508391444) (lf 15638225093) (lf 15638225093)) (lf 3547567)) (node (node (lf 2617548835) (lf 13690830888) (lf 2617548835) (lf 2617548835)) (node (lf 7047028745) (lf 139652607492186) (lf 7047028745) (lf 7047028745)) (node (lf 129207784521898) (lf 7453232285785140805654) (lf 129207784521898) (lf 129207784521898)) (lf 3424633))) (node (node (node (lf 1122313) (lf 14630469643) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 1008918473160097844) (lf 59926672416781) (lf 59926672416781)) (node (lf 12470404363979179180050) (lf 828750301493461000) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 140204243271870) (lf 828753601907441700) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 1117021358502264886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843413) (lf 6051225687487578062860) (lf 1843413) (lf 1843413)) (node (lf 3162407) (lf 909831590682116158) (lf 3162407) (lf 3162407))) (node (node (lf 119859250954395) (lf 9150566931048665137180) (lf 119859250954395) (lf 119859250954395)) (node (lf 42336097181701) (lf 8634085142770878251080) (lf 42336097181701) (lf 42336097181701)) (node (lf 108203214782563847118798886) (lf 6125057704176870785044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 29139809902627) (lf 16643981352) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 666609718516678668) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 8560199059796312801302) (lf 140203773485287) (lf 140203773485287)) (lf 3441023))) (node (node (node (lf 9887652997285959254020) (lf 7526974227183351070744) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4228259887) (lf 17046683700) (lf 4228259887) (lf 4228259887)) (node (lf 14295802005) (lf 828759097586614280) (lf 14295802005) (lf 14295802005)) (node (lf 3178761) (lf 7453250308979743342630) (lf 3178761) (lf 3178761))) (node (node (lf 954848893111279748) (lf 1008892084880736284) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 69823350956087) (lf 9371864826031473524794) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 7674584201973245181964) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506477) (lf 7453367415764194721854) (lf 3506477) (lf 3506477))) (node (node (lf 10537312397) (lf 1116987273641295912) (lf 10537312397) (lf 10537312397)) (node (lf 43435608825923) (lf 8634085144969901506636) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805189808295) (lf 855785094202769428) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 88859811120685952419553286) (lf 102266124582956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921925) (lf 909818392046288934) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 7453250302382673575962) (lf 679987) (lf 679987)) (lf 112155286634507))))) (node (node (node (node (node (lf 90117) (lf 900814488306286603) (lf 90117) (lf 90117)) (node (lf 1884327) (lf 7527172396562072010796) (lf 1884327) (lf 1884327)) (node (lf 44535388872717) (lf 909823889604427824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1044936278955327514) (lf 1859795) (lf 1859795))) (node (node (lf 11611119757) (lf 85772107743256) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 1035930175722176566) (lf 4228243495) (lf 4228243495)) (node (lf 16577716423) (lf 855785093397463048) (lf 16577716423) (lf 16577716423)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 10256524826167014998022) (lf 774704901438930972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96111964126363120197550110) (lf 8634058113476532584506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587355) (lf 7453250294686092181516) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 8560199081786545356862) (lf 3326257) (lf 3326257))) (node (node (lf 6375612447) (lf 426024) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1071957876316946452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383))) (node (node (node (lf 1597587) (lf 442379) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 119858310889516) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 5682263782215928414216) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 7305658338692754096160) (lf 2040055) (lf 2040055))) (node (node (lf 1712269) (lf 1008889885857579032) (lf 1712269) (lf 1712269)) (node (lf 3959873587) (lf 13422362678) (lf 3959873587) (lf 3959873587)) (node (lf 8120967241) (lf 8560181037701221892104) (lf 8120967241) (lf 8120967241)) (node (lf 3277077) (lf 8560226090190170095654) (lf 3277077) (lf 3277077))) (node (node (lf 2214797321) (lf 1144000075715231772) (lf 2214797321) (lf 2214797321)) (node (lf 106115691389089) (lf 112163071557696) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459523) (lf 7674755338759085572108) (lf 7181459523) (lf 7181459523)) (lf 3162431)) (node (node (lf 10625756967207516225560) (lf 1053947873035026472) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4899528713) (lf 136353669906516) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261609034) (lf 7010456384819777716246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 1008916274136809479) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107691) (lf 442420) (lf 128655344107691) (lf 128655344107691)) (node (lf 1513262256791060552) (lf 7674521149379438624776) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 208915397509228) (lf 8191210140623480274976) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14161191059) (lf 102264782405656) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184537) (lf 1035947767908483126) (lf 136902151184537) (lf 136902151184537)) (node (lf 14698569883) (lf 7231790286609372577804) (lf 14698569883) (lf 14698569883)) (node (lf 3473693) (lf 1044936280431722544) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 7822338307344378200092) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 139650862661696) (lf 13624729795) (lf 13624729795)) (node (lf 15571108004) (lf 7305604288900155785236) (lf 15571108004) (lf 15571108004)) (lf 3162439)) (node (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 136354475212896) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7453277321781414592534) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 9740205152083657170950) (lf 15435874315) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11068532857727317475340) (lf 1117009263874179124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 7305649318299359805448) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 9150566928849641881624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 7527136375461634375738) (lf 105015911211163) (lf 105015911211163)) (node (lf 1679517) (lf 7453178237092054122508) (lf 1679517) (lf 1679517)) (node (lf 3326247) (lf 909834889216999492) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 128656283091016) (lf 13758931139) (lf 13758931139)) (node (lf 128108608643271) (lf 6494001592850987663380) (lf 128108608643271) (lf 128108608643271)) (lf 3293521)) (node (node (lf 11611185315) (lf 837764092583657516) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 909804098395127820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017663206) (lf 828750302701420570) (lf 139654017663206) (lf 139654017663206)) (lf 1008889885857349639)))) (node (node (node (node (lf 286727) (lf 11543085067) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 7822338316140471222316) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124496039062568972) (lf 909831586588475454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 991349) (lf 7674755346455666966554) (lf 991349) (lf 991349))) (node (node (lf 112711552835717) (lf 900803493189976088) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 918839882200645686) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830104774) (lf 936849886690279432) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))) (node (node (lf 10268893331) (lf 8633850931400998748188) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117051) (lf 126456320278586) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338081) (lf 855785093665898508) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 7674755369545411149892) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 109955995058216) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 8634058127770183745620) (lf 13490512067) (lf 13490512067)) (node (lf 57731273269289) (lf 7453367392674450538516) (lf 57731273269289) (lf 57731273269289)) (lf 3408225))) (node (node (node (lf 872488965) (lf 981886979388424203) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 9150593961442522431532) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 6493920521460625080328) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 7453250305681208459296) (lf 2039929) (lf 2039929))) (node (node (lf 1450145) (lf 864774695634255896) (lf 1450145) (lf 1450145)) (node (lf 1387172460461703204) (lf 1008918473160097846) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549291054011318296) (lf 8781559980984648679432) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3277079) (lf 1044936280029069354) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 9150422815860589019164) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624272032) (lf 116561118134336) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859779) (lf 8560226075896518934540) (lf 1859779) (lf 1859779)) (lf 3309887)) (node (node (lf 123708011454621) (lf 1008916274136809512) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120437257) (lf 123159932829786) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 7305631311597431685142) (lf 131407411962059) (lf 131407411962059)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 954875276826345483) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 12885426228) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206729) (lf 6125012661583527231496) (lf 15101206729) (lf 15101206729)) (node (lf 14093884496544902529086) (lf 7453376406470775062560) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013756563) (lf 9371810764144247308312) (lf 12013756563) (lf 12013756563)) (node (lf 16644513944) (lf 15033172022) (lf 16644513944) (lf 16644513944)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7674728336952530599984) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 112163608428616) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 6051252713483388846100) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 11476983971) (lf 14630469672) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 136354877866086) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291535) (lf 7453340372176197894166) (lf 69826438291535) (lf 69826438291535)) (lf 3441021))) (node (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 96768634470564) (lf 15033172020) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698569875) (lf 7010510420318724866056) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657349) (lf 126454038577176) (lf 86321931657349) (lf 86321931657349)) (node (lf 104466155389082) (lf 9150449853951027707962) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825498701915) (lf 6493974566855176880140) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 1044943977549987910) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635340) (lf 139648446742556) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111478853765) (lf 8265096220299510841420) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288199) (lf 7453232284685629177876) (lf 135805324288199) (lf 135805324288199)) (lf 3424597)) (node (node (lf 30239321546787) (lf 954857684640120876) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314768067) (lf 909811795379175450) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947)) (lf 85765531074571)))) (node (node (node (node (lf 286739) (lf 119852807651339) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 8043735273822407524396) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980293) (lf 5682227753418909384712) (lf 13758980293) (lf 13758980293)) (node (lf 8523817079) (lf 6125057710773940551712) (lf 8523817079) (lf 8523817079))) (node (node (lf 647179) (lf 10200875032) (lf 647179) (lf 647179)) (node (lf 1369129474381430828) (lf 12885426230) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135254830006422) (lf 7453340364479616499720) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 10469408796) (lf 13745439023113) (lf 13745439023113)) (node (lf 17047224511) (lf 139650460008506) (lf 17047224511) (lf 17047224511)) (node (lf 15101321425) (lf 1044936278015803404) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 8560226109981379395658) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749213) (lf 136347495350312) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 7674755343157132083220) (lf 15638257865) (lf 15638257865)) (lf 3424615))) (node (node (node (lf 1409392645) (lf 900825483422728199) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 136350985551916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535523156041) (lf 7305577260705321746440) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905708339384) (lf 7453277327278972731424) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1204243) (lf 1008889885857595416) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1144026463994478646) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 5682263784414951669772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7674755355251759988778) (lf 3195163) (lf 3195163))) (node (node (lf 101715094446217) (lf 8633941003393546321948) (lf 101715094446217) (lf 101715094446217)) (node (lf 1597507) (lf 8634085138372831739968) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (lf 3440961)) (node (node (lf 15101075617) (lf 1144024264971190312) (lf 15101075617) (lf 15101075617)) (node (lf 7047094345) (lf 9150639022727563657306) (lf 7047094345) (lf 7047094345)) (node (lf 130857656139978) (lf 7453223278585886048278) (lf 130857656139978) (lf 130857656139978)) (lf 3252619))) (node (node (node (lf 188423) (lf 1117009263874179079) (lf 188423) (lf 188423)) (node (lf 59926403964941) (lf 13422362676) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933443) (lf 6051252706886319079432) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388927) (lf 8560199065293870940192) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15944596496403) (lf 9150485864056349065240) (lf 15944596496403) (lf 15944596496403)) (node (lf 34638576050203) (lf 1117019159478976566) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794261) (lf 7305586270103599759372) (lf 1794261) (lf 1794261)) (node (lf 3326241) (lf 8560226095687728234544) (lf 3326241) (lf 3326241))) (node (node (lf 120409073868947) (lf 9150539909450900865052) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734143692867) (lf 9371900862525073948744) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 7305631310497920057364) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 15235113123) (lf 15435874344) (lf 15235113123) (lf 15235113123)) (node (lf 1044945627757707400) (lf 9372063010803357253738) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503584176538449985582) (lf 7674728322658879438870) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359103))) (node (node (node (lf 1155085) (lf 702645108377616408) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 15704342580) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308434414017740820) (lf 7674593206973476683784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 7305793448880598712356) (lf 3449251) (lf 3449251))) (node (node (lf 954848893111279762) (lf 85765531172892) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35738356244535) (lf 9371846811632964010042) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 7453205258689818394636) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326251) (lf 1044949475108126800) (lf 3326251) (lf 3326251))) (node (node (lf 10805813403) (lf 1008900880973791272) (lf 10805813403) (lf 10805813403)) (node (lf 14295801989) (lf 119860458373196) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941383) (lf 7305703368091958116372) (lf 135805726941383) (lf 135805726941383)) (lf 3277145)) (node (node (lf 56628540203047) (lf 1144008871808253996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173263995074) (lf 909817292534661156) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1007667) (lf 7453223280784909303834) (lf 1007667) (lf 1007667)) (lf 10469212171)))) (node (node (node (node (lf 1204357) (lf 112155286749195) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 9150539918246993887276) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 936861435992506508) (lf 6493884492663606050824) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 7453223284083444187168) (lf 8523800631) (lf 8523800631))) (node (node (lf 9961593105864873558022) (lf 94568200896536) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1466419) (lf 954873077803057206) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 7674728314962298044424) (lf 6510256153) (lf 6510256153)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 1008892084880850972) (lf 1677910025) (lf 1677910025)) (node (lf 175926223028272) (lf 9371846814931498893376) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 7453367388276404027404) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 53330676293657) (lf 12482723880) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 9371981933915436531796) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 8781587009179482718228) (lf 1925227) (lf 1925227)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 1008911876090232843) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 109955995058228) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396644407632502292552) (lf 6493929528659879837704) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007723) (lf 1044936279357980704) (lf 1007723) (lf 1007723))) (node (node (lf 5570256915) (lf 1116976278525100056) (lf 5570256915) (lf 5570256915)) (node (lf 65424633159703) (lf 14227767350) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696388194831515674) (lf 6272559594774731063308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326235) (lf 855785096081817648) (lf 3326235) (lf 3326235))) (node (node (lf 828750302635278484) (lf 7527172387765978988572) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13356277955) (lf 126456722931776) (lf 13356277955) (lf 13356277955)) (node (lf 15638225061) (lf 6051225691885624573972) (lf 15638225061) (lf 15638225061)) (lf 3178821)) (node (node (lf 2885984291) (lf 1117004865827602472) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 126458870415456) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071985919098699946) (lf 7674593214670058078230) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 1144034160575987723) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926403915789) (lf 13690830900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 7453205256490795139080) (lf 1745107) (lf 1745107)) (node (lf 140204243140798) (lf 7305658340891777351716) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 46731190542357) (lf 9150503878454858579992) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 16643981366) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843405) (lf 6125012663782550487052) (lf 1843405) (lf 1843405)) (node (lf 3211559) (lf 936853188446388286) (lf 3211559) (lf 3211559))) (node (node (lf 981886983818403986) (lf 8486511165991677591580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 46734412128261) (lf 123158724870216) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214755541699262988326) (lf 6493992585651732906004) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833)) (node (node (lf 29140078338083) (lf 17046683688) (lf 29140078338083) (lf 29140078338083)) (node (lf 50033081294923) (lf 666609718919331852) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654017663206) (lf 8560226081394077073430) (lf 139654017663206) (lf 139654017663206)) (lf 3473791))) (node (node (node (lf 9887797112474035109892) (lf 7822122132363240767512) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7449485359) (lf 900822184887795766) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 7231916385199915925512) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211529) (lf 828759099599880230) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 1035913683047612444) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932668928030) (lf 828753600296828940) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178801) (lf 7674728344649111994430) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 1144008871808172072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56629748359235) (lf 123158993305676) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394310) (lf 909828289731313684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755)) (node (node (lf 88859811120685952352403462) (lf 9371783753541599313964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 909818392448942118) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 7453277323980437848090) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 116553870016523))))) (node (node (node (node (node (lf 155653) (lf 954857684640038919) (lf 155653) (lf 155653)) (node (lf 15436406946) (lf 8265042159511796252716) (lf 15436406946) (lf 15436406946)) (node (lf 59928820162573) (lf 909823890007081008) (lf 59928820162573) (lf 59928820162573)) (node (lf 1859763) (lf 7453340374375221149722) (lf 1859763) (lf 1859763))) (node (node (lf 13758603405) (lf 9150287705672744402968) (lf 13758603405) (lf 13758603405)) (node (lf 7449468967) (lf 12482723894) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 882806691161735176) (lf 14966907031) (lf 14966907031)) (node (lf 3178765) (lf 891813892429758502) (lf 3178765) (lf 3178765))) (node (node (lf 10256632912558071889926) (lf 7379472334386467536924) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96114251527134608856825886) (lf 119859250413626) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 139653010940122) (lf 7305703363693911605260) (lf 139653010940122) (lf 139653010940122)) (node (lf 3375413) (lf 8191291221909447508030) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 136347495333928) (lf 2080595991) (lf 2080595991)) (node (lf 12027736542807803314182) (lf 136353133035596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 7305766418486741418004) (lf 1908841) (lf 1908841)) (lf 3277151))) (node (node (node (lf 1597603) (lf 136347495350279) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 8486511174787770613804) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 5903624711100845686792) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7453232291282698944544) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319049) (lf 10200973336) (lf 1319049) (lf 1319049)) (node (lf 12550824099) (lf 1117002666804314166) (lf 12550824099) (lf 12550824099)) (node (lf 6510157849) (lf 7674755336560062316552) (lf 6510157849) (lf 6510157849)) (node (lf 3162391) (lf 828759099868315690) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 7084387479601361141788) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 9150503900445091135552) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181459491) (lf 8191264172823892541452) (lf 7181459491) (lf 7181459491)) (lf 3211583)) (node (node (lf 10805813401) (lf 12885426216) (lf 10805813401) (lf 10805813401)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609002) (lf 7453178242589612261398) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1008916274136809483) (lf 10000375941) (lf 10000375941)) (node (lf 128655344099490) (lf 136347495350324) (lf 128655344099490) (lf 128655344099490)) (node (lf 123709085556937) (lf 8559964864919107715080) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 9371783742546483036184) (lf 10403111059) (lf 10403111059)) (node (lf 12886417560) (lf 14630469686) (lf 12886417560) (lf 12886417560)) (node (lf 14698504347) (lf 7305577262904345001996) (lf 14698504347) (lf 14698504347)) (node (lf 3490077) (lf 7453340386469849055280) (lf 3490077) (lf 3490077))) (node (node (lf 32437673631771) (lf 8265060165114212745244) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 9372062987713613070400) (lf 14161600707) (lf 14161600707)) (node (lf 127558517031076) (lf 7453178241490100633620) (lf 127558517031076) (lf 127558517031076)) (lf 3211591)) (node (node (lf 11476967587) (lf 1144030862041055272) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324327) (lf 7674638250666331865110) (lf 69826438324327) (lf 69826438324327)) (lf 3375485))) (node (node (node (lf 10268778629) (lf 15704342535) (lf 10268778629) (lf 10268778629)) (node (lf 11068532859376786243596) (lf 1053962166686400564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 7453223270889304653832) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 828759099465662500) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 8486511163792654336024) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 7822284280641524072506) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008926177527169180) (lf 7674539165976971395084) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3424553) (lf 936856486981271620) (lf 3424553) (lf 3424553))) (node (node (lf 15944730714125) (lf 128653330300956) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 136352864600136) (lf 14295802051) (lf 14295802051)) (node (lf 135805726957799) (lf 828753600833699860) (lf 135805726957799) (lf 135805726957799)) (lf 3342673)) (node (node (lf 11611185285) (lf 864785690750533676) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 909804098797781004) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 7010483408616565243930) (lf 958563) (lf 958563)) (lf 1143997876691730443)))) (node (node (node (node (lf 155659) (lf 105557411659787) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 8265060173910305767468) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531337228) (lf 936859781019861066) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 958549) (lf 8560199061995336056858) (lf 958549) (lf 958549))) (node (node (lf 918828892453707908) (lf 918817891967893528) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 35737416605737) (lf 954868679756480566) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059885166742) (lf 1044936277747367944) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293453) (lf 1044936279760633894) (lf 3293453) (lf 3293453))) (node (node (lf 10201784466) (lf 94568469331996) (lf 10201784466) (lf 10201784466)) (node (lf 12886466746) (lf 9371981919621785370682) (lf 12886466746) (lf 12886466746)) (node (lf 53332689952801) (lf 882806691430170636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 8560226106682844512324) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 123151745204264) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 119860995244116) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 7674728321559367811092) (lf 66527500509225) (lf 66527500509225)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 12482723847) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 126455380754476) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 828743704423596040) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 828759099197227040) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1712289) (lf 900803493190090776) (lf 1712289) (lf 1712289)) (node (lf 1387172460461703188) (lf 1035940071326974006) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 8560226073697495678984) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349911) (lf 9371783744745506291740) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115624206496) (lf 9371900858127027437632) (lf 106115624206496) (lf 106115624206496)) (node (lf 1859747) (lf 5903633724897170210836) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 12953329817) (lf 1035937872303685672) (lf 12953329817) (lf 12953329817)) (node (lf 7047028805) (lf 9150593986731289870426) (lf 7047028805) (lf 7047028805)) (node (lf 131407411962027) (lf 7453205264187376533526) (lf 131407411962027) (lf 131407411962027)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 918844280247222324) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159329734856) (lf 6493947543058389352456) (lf 123159329734856) (lf 123159329734856)) (node (lf 14093884496544902398014) (lf 7674737335355692335136) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161240211) (lf 7822320290746845429784) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261784) (lf 1117015860944044086) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 8559955859918876213260) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7453376415266868084784) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 8265096218100487585864) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273482279) (lf 6125039689778361270292) (lf 57731273482279) (lf 57731273482279)) (lf 3342663)) (node (node (lf 12013854883) (lf 1035951066443415592) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 139653412798566) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438291503) (lf 7674701301061115166742) (lf 69826438291503) (lf 69826438291503)) (lf 3473789))) (node (node (node (lf 221195) (lf 17046683659) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1117015860944044084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 909828290805055524) (lf 3293443) (lf 3293443))) (node (node (lf 117108257235077) (lf 128653061865496) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816283967642) (lf 7822320309438543102010) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034719) (lf 828750301761896460) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 936859785516154954) (lf 3244331) (lf 3244331))) (node (node (lf 1279038238836817932) (lf 94561490010152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490495621) (lf 8634031101774372962380) (lf 13490495621) (lf 13490495621)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 30239724216359) (lf 1008900880973873196) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860459299010) (lf 909815093511405600) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931)) (lf 864776894657298443)))) (node (node (node (node (lf 548883) (lf 425991) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 8486457131592242069548) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 5903588682303826657288) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 6493992592248802672672) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 774702702281457688) (lf 385055) (lf 385055)) (node (lf 1369129474381430824) (lf 1116998268757737526) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108007568218308758) (lf 7674701293364533772296) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3244303) (lf 7453367402570055188518) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 1116978477548339228) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 9372062984415078187066) (lf 17047216314) (lf 17047216314)) (node (lf 15101321377) (lf 7305766414088694906892) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 8781695125257353756746) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732825) (lf 139646432886824) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453701) (lf 9150593983432754987092) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 8560199058696801173524) (lf 136904835915977) (lf 136904835915977)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 954868679756480523) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 139649520484396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 7453151213295266594824) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712122552) (lf 7674638256163890004000) (lf 16712122552) (lf 16712122552))) (node (node (lf 1543675923) (lf 1035911484024471576) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1008922871206674486) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002698) (lf 5903624713299868942348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244315) (lf 8191264189316566958122) (lf 3244315) (lf 3244315))) (node (node (lf 101715631349897) (lf 105563585773596) (lf 101715631349897) (lf 101715631349897)) (node (lf 4765294659) (lf 123158187999296) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 7010438369321756573716) (lf 15772442819) (lf 15772442819)) (lf 3506497)) (node (node (lf 1008911880453062808) (lf 954875276826345512) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5436416009) (lf 9371999951612480929882) (lf 5436416009) (lf 5436416009)) (node (lf 130857656139946) (lf 828753600967917590) (lf 130857656139946) (lf 130857656139946)) (lf 3375481))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1117002666804314164) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 6125039683181291503624) (lf 6107586627) (lf 6107586627)) (node (lf 140203773386943) (lf 8781559994178788212768) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 29139004465171) (lf 8265060162915189489688) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 1144040757645852726) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794253) (lf 7453160222693544607756) (lf 1794253) (lf 1794253)) (node (lf 3227941) (lf 882809992917844030) (lf 3227941) (lf 3227941))) (node (node (lf 102265051635858) (lf 9371900838335818137628) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734412128323) (lf 8265123239698251857992) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365607) (lf 7453205263087864905748) (lf 61029808365607) (lf 61029808365607)) (lf 3375437)) (node (node (lf 8338730055520019054755) (lf 15704342568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747592) (lf 139654620758136) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503584176538181550126) (lf 7674737329858134196246) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707))) (node (node (node (lf 42333143932933) (lf 7084252369413516525592) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719403) (lf 1144042956669141044) (lf 3288719403) (lf 3288719403)) (node (lf 14295916741) (lf 8560036922513145774088) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 7674755351953225105444) (lf 3547567) (lf 3547567))) (node (node (lf 954846693886673028) (lf 864776894657396764) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 112162668904506) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 7674566187574735667212) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 1044957171689521246) (lf 3375405) (lf 3375405))) (node (node (lf 10537361557) (lf 1053936877918584872) (lf 10537361557) (lf 10537361557)) (node (lf 7822338331541218279556) (lf 9150566957436944203852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 7453277320681902964756) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)) (node (node (lf 88858040197222780681601030) (lf 7084387488397454164012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128657491845314) (lf 909817292937314340) (lf 128657491845314) (lf 128657491845314)) (node (lf 811091) (lf 828753601236353050) (lf 811091) (lf 811091)) (lf 1144000075715018763)))) (node (node (node (node (lf 1335429) (lf 116553870131211) (lf 1335429) (lf 1335429)) (node (lf 10920940892388331929608) (lf 9371900847131911159852) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 7674584212968361459744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155209) (lf 864774695634239512) (lf 1155209) (lf 1155209)) (node (lf 3691421747) (lf 981894675969933366) (lf 3691421747) (lf 3691421747)) (node (lf 8120868937) (lf 8560172030501967134728) (lf 8120868937) (lf 8120868937)) (node (lf 3178773) (lf 7674755353052736733222) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 1053928081825644572) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 7822338327135587500096) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 7674728317161321299980) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 10625612834976808796184) (lf 1144016568389681192) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 57729796874311) (lf 128657088397396) (lf 57729796874311) (lf 57729796874311)) (node (lf 59930565173323) (lf 8560289130689348747284) (lf 59930565173323) (lf 59930565173323)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 12885426187) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 112155286749236) (lf 129205167022243) (lf 129205167022243)) (node (lf 1513254010252525640) (lf 828744803935240200) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1007707) (lf 7305766425083811184672) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 1143997876691976216) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 1117009263874179126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967070923) (lf 6493920523659648335884) (lf 14967070923) (lf 14967070923)) (node (lf 3375389) (lf 909828291610361904) (lf 3375389) (lf 3375389))) (node (node (lf 828746454143238280) (lf 7822320292945868685340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624713411) (lf 9371981922920320254016) (lf 13624713411) (lf 13624713411)) (node (lf 15235326117) (lf 6125012668180596998164) (lf 15235326117) (lf 15235326117)) (lf 3195205)) (node (node (lf 2886000675) (lf 1144026463994478632) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 9150621011627589025888) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 7453250300183650320406) (lf 7315742797) (lf 7315742797)) (lf 3473785))) (node (node (node (lf 9740061028098481635332) (lf 15033171975) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068262641749675245580) (lf 1117004865827602484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698586323) (lf 6125057697579801018376) (lf 14698586323) (lf 14698586323)) (node (lf 140203706269886) (lf 7453232293481722200100) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104749883086422042) (lf 17046683702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843357) (lf 828747003226963980) (lf 1843357) (lf 1843357)) (node (lf 3227943) (lf 1044939579503476798) (lf 3227943) (lf 3227943))) (node (node (lf 119859250946194) (lf 8634085118581622439964) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118569510) (lf 7305649324896429572116) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3211601)) (node (node (lf 29140078370853) (lf 1144050653250650152) (lf 29140078370853) (lf 29140078370853)) (node (lf 50032947060803) (lf 747674512212148236) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040935654) (lf 8781587010278994346006) (lf 16040935654) (lf 16040935654)) (lf 3506559))) (node (node (node (lf 9887797121270128132100) (lf 8264843990133075312664) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3154468903) (lf 918836583665713206) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 7305703361494888349704) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 7305703377987562766374) (lf 3227913) (lf 3227913))) (node (node (lf 30238247673875) (lf 1053928081825529884) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638576148511) (lf 116560715481146) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357382577569822) (lf 7453232280287582666764) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211569) (lf 7453376422963449479230) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 109955995041832) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 9150593979034708475980) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 936849887495585812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139)) (node (node (lf 1368226) (lf 8633941012189639344172) (lf 1368226) (lf 1368226)) (node (lf 59928551710789) (lf 909820591069544490) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023651) (lf 855785094605422618) (lf 2023651) (lf 2023651)) (lf 327691))))) (node (node (node (node (node (lf 286725) (lf 954857684640038923) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8633977040986658373676) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124497688531386436) (lf 111063023394890) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1728691) (lf 7674728324857902694426) (lf 1728691) (lf 1728691))) (node (node (lf 13758734477) (lf 774702701744554008) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 1116994970222805046) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 891813890416492552) (lf 16577716375) (lf 16577716375)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856673923078) (lf 7822194192156302082076) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608588390430) (lf 123157785346106) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 7453277316283856453644) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 8560226103384309628990) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 102258474139688) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106405347334) (lf 139651667968076) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 7453340371076686266388) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))) (node (node (node (lf 106663500726404) (lf 136347495350283) (lf 106663500726404) (lf 106663500726404)) (node (lf 58826892337187) (lf 8634085127377715462188) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 6051198663690790535176) (lf 6375989323) (lf 6375989323)) (node (lf 2089207) (lf 7674593220167616217120) (lf 2089207) (lf 2089207))) (node (node (lf 1450121) (lf 1116976278525083672) (lf 1450121) (lf 1450121)) (node (lf 12550824083) (lf 1144024264971190326) (lf 12550824083) (lf 12550824083)) (node (lf 8120967193) (lf 8191264170624869285896) (lf 8120967193) (lf 8120967193)) (node (lf 3211543) (lf 7453277332776530870314) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 8486340029205837201436) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288670369) (lf 9371864829330008408128) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892579) (lf 8560199054298754662412) (lf 1892579) (lf 1892579)) (lf 3244351)) (node (node (lf 106113677893785) (lf 1144019866924613672) (lf 106113677893785) (lf 106113677893785)) (node (lf 5436416069) (lf 9372062998708729348180) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133265261412394) (lf 828750302432985110) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 13422362631) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 139646432886836) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 5903651732698609958920) (lf 14027432137) (lf 14027432137)) (node (lf 69826438225983) (lf 7453367399271520305184) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 7527136356769936703512) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1035951066443415606) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7305793455477668479024) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 8633995046589074866204) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 8265060189303468556360) (lf 15235342531) (lf 15235342531)) (node (lf 15168209060) (lf 7674539170375017906196) (lf 15168209060) (lf 15168209060)) (lf 3227975)) (node (node (lf 12013838499) (lf 1008926169741606952) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 9372063005305799114848) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324303) (lf 936849887629803542) (lf 69826438324303) (lf 69826438324303)) (lf 3391869))) (node (node (node (lf 13490135177) (lf 15704342539) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 14630469684) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 7674584199774221926408) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907))) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466155454634) (lf 8486367067296275890234) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 909835988728627270) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758963909) (lf 139651399532616) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 7231871355800711905300) (lf 131407277777095) (lf 131407277777095)) (lf 3277139)) (node (node (lf 94569074278532) (lf 900814488306368556) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 101165002874900) (lf 129206375243971) (lf 129206375243971)) (node (lf 958547) (lf 7231844337501482516506) (lf 958547) (lf 958547)) (lf 85764591550475)))) (node (node (node (node (lf 286731) (lf 112155286732811) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 112161729380396) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 936859781422514250) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 8781559990880253329434) (lf 958517) (lf 958517))) (node (node (lf 253963) (lf 1008889885857480728) (lf 253963) (lf 253963)) (node (lf 11215908654132681343016) (lf 1008911876090232886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135254830104726) (lf 7231979435594699227144) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 85765531271196) (lf 1253401) (lf 1253401)) (node (lf 139650863194298) (lf 128655343566906) (lf 139650863194298) (lf 139650863194298)) (node (lf 6510223393) (lf 909828289194442764) (lf 6510223393) (lf 6510223393)) (node (lf 3522869) (lf 8560226107782356140102) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 126450682740776) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 9150566961834990714964) (lf 15503777987) (lf 15503777987)) (node (lf 1621353597059530792) (lf 7453376399873705295892) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 128654404042796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 7010429355525432049672) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 7231916398394055458848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1712305) (lf 918817891968008216) (lf 1712305) (lf 1712305)) (node (lf 11363716796102272647188) (lf 13690830902) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905947) (lf 8781650052977196253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326231) (lf 7453367404769078444074) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462601) (lf 8265006121918684200988) (lf 101715094462601) (lf 101715094462601)) (node (lf 869299194036617376) (lf 8634058116775067467840) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 6051207677487115059220) (lf 15772475619) (lf 15772475619)) (lf 3375425)) (node (node (lf 15100813465) (lf 13422362664) (lf 15100813465) (lf 15100813465)) (node (lf 4899512329) (lf 126458467762266) (lf 4899512329) (lf 4899512329)) (node (lf 131407411765419) (lf 7674566193072293806102) (lf 131407411765419) (lf 131407411765419)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 1144026463994478603) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 954873077803057204) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 7674755349754201849888) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7748434236364146507923) (lf 8265042148516679974936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1144037459110920246) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 8781316788803793485836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 7674755358550294872112) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 8634031075386093895708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135)) (lf 3162443)) (node (node (lf 15235080355) (lf 1053965465221333032) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 136355146301546) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503584176538450182190) (lf 7305793441184017317910) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3506557))) (node (node (node (lf 352267) (lf 702645107438092312) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 15435874356) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933397) (lf 7305658325498614562824) (lf 5704933397) (lf 5704933397)) (node (lf 3318163) (lf 1044936279626416164) (lf 3318163) (lf 3318163))) (node (node (lf 702645114753925252) (lf 9150638986443679940632) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 855786745484361882) (lf 8265042167208377647162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825498701903) (lf 7231844329804901122060) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260715) (lf 1044946176573243466) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305586188) (lf 918828887084204072) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14295867589) (lf 116561923440716) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 8781397857995132813332) (lf 131407143526599) (lf 131407143526599)) (lf 3539285)) (node (node (lf 56628003282983) (lf 11543167020) (lf 56628003282983) (lf 56628003282983)) (node (lf 128656552321218) (lf 909815093914058784) (lf 128656552321218) (lf 128656552321218)) (node (lf 974899) (lf 6125057707475405668378) (lf 974899) (lf 974899)) (lf 954848888546885643)))) (node (node (node (node (lf 548899) (lf 425995) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 8634031084182186917932) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432133) (lf 6051162634893771505672) (lf 14027432133) (lf 14027432133)) (node (lf 8121147447) (lf 828752502127362080) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 7527046284777389129752) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 1144019866924613686) (lf 12953460909) (lf 12953460909)) (node (lf 6510256201) (lf 8560145008904202862600) (lf 6510256201) (lf 6510256201)) (node (lf 3260687) (lf 7674728331454972461094) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 837755296490635292) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 8633977051981774651456) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7453340366678639755276) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 8560289163674697580624) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777241) (lf 864793387331960872) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899528773) (lf 9371954912317672259668) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 8781559987581718446100) (lf 16712016073) (lf 16712016073)) (lf 3539303))) (node (node (node (lf 4630618117) (lf 981890277923356683) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 102258474139700) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 7674512142180183867400) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708339384) (lf 909828290536620064) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812111379) (lf 1053925882802389016) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1035944469373550646) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002650) (lf 6051198665889813790732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277083) (lf 8560199070791429079082) (lf 3277083) (lf 3277083))) (node (node (lf 6789122479188201341064) (lf 9150449837458353291292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033730115) (lf 9150593972437638709312) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7305586274501646270484) (lf 15772442787) (lf 15772442787)) (lf 3522881)) (node (node (lf 1335331) (lf 1008918473160097832) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 136354072559706) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857655943338) (lf 7305658333195195957270) (lf 130857655943338) (lf 130857655943338)) (lf 3408249))) (node (node (node (lf 581639) (lf 1144030862041055243) (lf 581639) (lf 581639)) (node (lf 59926672416805) (lf 954875276826345524) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107586579) (lf 6493974564656153624584) (lf 6107586579) (lf 6107586579)) (node (lf 140204243271902) (lf 8560226086891635212320) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 46732801122323) (lf 8486421091800106762264) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909034) (lf 15704342582) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794205) (lf 7674521151578461880332) (lf 1794205) (lf 1794205)) (node (lf 3309861) (lf 891817192172601406) (lf 3309861) (lf 3309861))) (node (node (lf 119857237680274) (lf 119857237147676) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734412161093) (lf 119860189937736) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 7674566191972782178324) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 1351717) (lf 1117021358502264872) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 101164197568520) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 110621361574202983892762670) (lf 7674755344256643710998) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 7379400274593406222360) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 16643981364) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 7453250292487068925960) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 828755801064947750) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 900805692213231644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 9150503897146556252218) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932669026334) (lf 7453223273088327909388) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3457325) (lf 7305793463174249873470) (lf 3457325) (lf 3457325))) (node (node (lf 10805813397) (lf 11543085096) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 8486511192379956658252) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7674638249566820237332) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 88859811084653856798556166) (lf 8633913990591875072044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 101166210834470) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7453232287984164061210) (lf 811059) (lf 811059)) (lf 3624206347)))) (node (node (node (node (lf 1597573) (lf 119852807667723) (lf 1597573) (lf 1597573)) (node (lf 10920940892388331913224) (lf 8265123224305089069100) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436465223) (lf 8559919828922833928200) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 6494001599448057430048) (lf 17114800375) (lf 17114800375))) (node (node (lf 1319053) (lf 918817891967991832) (lf 1319053) (lf 1319053)) (node (lf 3959857203) (lf 1008916274136809526) (lf 3959857203) (lf 3959857203)) (node (lf 5704851481) (lf 7453376393276635529224) (lf 5704851481) (lf 5704851481)) (node (lf 3195157) (lf 8560199068592405823526) (lf 3195157) (lf 3195157))) (node (node (lf 2214797333) (lf 10469425180) (lf 2214797333) (lf 2214797333)) (node (lf 175926222913568) (lf 8486421113790339317824) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024067) (lf 7453376395475658784780) (lf 6913024067) (lf 6913024067)) (lf 3506491)) (node (node (lf 10625756950164884652056) (lf 900825483422728232) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453641) (lf 9150639019429028773972) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076801099) (lf 8781695095570539806740) (lf 61030076801099) (lf 61030076801099)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 1144019866924613643) (lf 10000343173) (lf 10000343173)) (node (lf 102266125508770) (lf 123151745204276) (lf 102266125508770) (lf 102266125508770)) (node (lf 1513262256791076940) (lf 7010438362724686807048) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1007675) (lf 7453340377673756033056) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 7084387477402337886232) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1144030862041055286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967070875) (lf 828743704692031500) (lf 14967070875) (lf 14967070875)) (node (lf 3391773) (lf 936849889374634032) (lf 3391773) (lf 3391773))) (node (node (lf 828750302635278472) (lf 109961632350236) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14161584323) (lf 128655746220096) (lf 14161584323) (lf 14161584323)) (node (lf 15637979301) (lf 828747003763834900) (lf 15637979301) (lf 15637979301)) (lf 3227973)) (node (node (lf 3422871587) (lf 1053958868151468072) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 128657893703776) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 7231916392896497319958) (lf 7315742765) (lf 7315742765)) (lf 3539321))) (node (node (node (lf 9740205143286557491204) (lf 15033171979) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11068532859376786292772) (lf 1008922871206674484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 828752500516749320) (lf 14295916739) (lf 14295916739)) (node (lf 1148553160883421374) (lf 7674593222366639472676) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 46732801187861) (lf 116558433779736) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 1144050653250650166) (lf 105015911276715) (lf 105015911276715)) (node (lf 1745101) (lf 7231817308207136849932) (lf 1745101) (lf 1745101)) (node (lf 3260711) (lf 1071961177267748926) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 11953832472922519257092) (lf 9371954905720602493000) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563297027211302) (lf 7453223277486374420500) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369)) (node (node (lf 29140078338053) (lf 94561624293420) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 792710508485935116) (lf 58829979623499) (lf 58829979623499)) (node (lf 17047609578) (lf 6051252716781923729434) (lf 17047609578) (lf 17047609578)) (lf 3539327))) (node (node (node (lf 9887797121271134789642) (lf 8486204919017992585240) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 4228243499) (lf 954865381221548086) (lf 4228243499) (lf 4228243499)) (node (lf 14967005335) (lf 7453277314084833198088) (lf 14967005335) (lf 14967005335)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 10469310492) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 7674593209172499939340) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 7674737351848366751806) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 112155286732840) (lf 2214846487) (lf 2214846487)) (node (lf 56630151012419) (lf 126457528238156) (lf 56630151012419) (lf 56630151012419)) (node (lf 9076843046387410583718) (lf 999900282278887444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539291)) (node (node (lf 15436406946) (lf 105564659515436) (lf 15436406946) (lf 15436406946)) (node (lf 42336231399437) (lf 909820591472197674) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 909828290133966874) (lf 2023635) (lf 2023635)) (lf 94561490010123))))))
set_option maxRecDepth 524288 in
private def p34212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95401a80788d2301c484b850f1fae1a4284fc0b50222040284ec0a104e1426e1c684908d2f026c34b87a50f0a13d2814d029046912ce2598676a1331a5c04d5097883a026a84acff100f9249648b82f912491a8e3d286a2a1270c640ce50918e8619e283dc05100e219c483d508f8cf2018a3a8c27d1f7d1d1e3e187508d2b026c34886950f821ecc33c874700be00241c0508d93a627542e289daa1170eac21d508980c6421e81081a2a10b0adc3705083846a004c0a4459f8b3e19da840c02b00f941fe80f86eca0f71074028833920f541f6028907b873e0e0a83ad075013541e63ad843ca0ef01441cf8386a0eb1a5480f80608d371a6c04d50738dda1ecc354906ea0e3191c27e506f80a2045c08144938a1a124a836d01f0ebd41ae348809a9f833f040fb47af8f921ebc2fd498785ea261a834c051041200bc02e506785a60c0a832d01f0dfd418e7dc80629fc7014402f8fe30cf1418608b820b04ee1b821d8c05100620ec402f4ffd86320a527e4c50d08811b860288ffd0f0e1b840fa8013000e3f227fec0510d021ab47fe47298f4a1ca27e9c09b1fa6068a82fcff70d693f6619a841f0ccb006404d8fd90cc941763c386f08e7f1ecc39f474d8e5a1d327f8cff10135416e023826920b307140f350578d26026a249c09b0882124c3485055a0420672829c05100f2017c828d01f0d11413e05c8100845f0b4c117504d80de08ba825c2190dce1ef2819c60b20654126146831e9f333e6437250478fae1c6e3e4871aa08b3fdc36650438f4a1bba820c7650e5a1a3a81fc231207b01e481dc6f10f0e1a3281cc7b90e6519be3378764a06f18b432187b70f921f1a81ac70b0dcf1eac37350338c2618b27e6cfcd0dd91dde3e487769f4b185c31682bd041a0c6a38ccfa50e311ee63dd87b88d331a6404d47698f921da2818c60f053e0ab27adc6e91eb60a3a807c1bd201e3efa397c31b0e5e1c62817c29f055540b615182ff05b14066307829f203140ae118902981363f6437550278f821ba2812c3170529408e3d986dca0431b3480fc7b30cf9404602a820b202140760298102a037045c0ce4ff380a63fca80cc2ab1f2a0b6280bc7d50e31405630782ab1f5a18b2809c6eb1ff20a42808c02d00b93eee3e186869e633eec14846778bf6190c79887ac8c9b19dc3264faf8c1619dc7d7500f84621b6c806c7c30dd5402e02a8ffea01305f40b1809b00f63fc634887c10d0919c63a6866f813619c434d46638db21b84331866f0cf21d2c7f850078d2a026a7f8cff100c140163d98746a0071b843c3874aa0031c041484fff837a07da7fec05d000a04027fdc079051e1a1c7fcc7c30df93fd67fa809a9fef1ecc3544ff58d2e3d540804ff381361a54334c6690d520422149c09b0d320a4c380c66f0e013fc600483829fdf011c0f34fed8f821a927e8c0531fa13fae029802f022e3fa602e8fb981363ee433c4fe78f4a1ada7e2cfc50db13f960c281009fc7198c35281029fc31f0436c4fdf8f861aca7eec1c504891d0e3e087429fb7026c3598fd98f861a4a7ebc6631fab1b240cf4fd39f721b227e8c0b91f9f026c34a8fcd8cd21aa40814fcb817a0432355c6ab0f4a1b7a7e4c10100ba3f1e3528fc58f8219e234fc7c30d3d3f0e33786e08f3b1f5c3e4879c9f831b8404d866f0d313efe0de81f49f7b03140ae4fbb81361bec7dcc7c10d213ede0e181fc9f6b070c0ff4fb3803e00940f347d38c32192c33bc7d30cee1f163e286429e470ddc24847178c263c8a33ac6750e2d3e567ca8718839b07340e786088b2b16543184fb1828e05a27d7c6131f353eb63db87078f921c1a339c7b90ce61ccc18d4fab850e0c6a3c5c6430a221e2c3e34fa99e96009a397c6770e5d3e9e30d864c9f4b19dc397831c9f470c7415f8fa18e5e1c463ea87108f171f243c54f9f83320c727cec0fb02713e6e31c864c8e131c2418e8f998ce61cca7cbc7d31f2b1f543824f93855a3d363218f4d0e113e4614e81f105791ec63d885fa9f1f1b043b5c7bb0ed51dd63ba87d50d793e3630f86589f17032c3044f89815a0cc27c3c77d0f1e1c7a7c2c7d50ee93e0e3ba87d50f693e063398715057d3dfe17482eb054a09027bec6c11ef71eec3844f7983a609027bbc61b05f20af27bac01b00460dd27b9c1c7038a0bb27b8c2ed1edf07141204f6d86160ba27b5c48508fa033a7b4c0c101dd3d9e1a183ec9ecb0d0c1fa4f63817a03ba7b0cb0b0b12266a7afcca3195a0e846504f5d85221b647adc7c10df518de31186368e471f043914ca387660e6c6514f4f9e9e12427acc62907213d5e00480050002107c1cd838102061d247aac7a50d553d4e1c88f518ac615ac3044f4f8c4e14127a6c7bb0f953d2e0e381c90c113d2631186309e8f188431b4f45883a10fa7a1c4eb0a211e063e087809e83187c31a44938f821d6a246c4930bfe123279dc33d1e753cfe1dd8f3d86760e4279dc40f07d93ce6321831b0f8e1f243984f378c7a0f7c2de8f35896a3cce32187751e631f543e24f2f839608fa2d3c63d0b7a0f7c2d34f2d84be3cae32186f70f561f32794c63d07be12ea793c57704093c9630586130c7215fc2c185850b863c8e316864b0f6a3c863ea87d288c303340ab445f88be11840134f1f8b7e275278ec63f05460bcc16b42058396081278dc1f10431) (ReplayFast.packedGroup 6 0x1f0c3438079048e079a168c12102ca082c02a818700da00b405b8279202219e433d87c10f86198435886d90d0e00640a4814b00f601e422a82d10b82428a069c12504f201bc1bf8d451bee313c671802d037a082c12582310dda1bc43d987870cfa1a348088079021e034c08680231d610dfe037812504f2061c16990b9037a08d437687b306fe0434087812d20110dfe13c806f05a606f411a86eb0f861a4c37687b30dba19f43338055030e008c059903d2176082c04d8fff0a96363c0b2802d003201841bf83930722347a6c7c54b198e00ac00c806106fe0e4c1c88d8ea17730d40b28c1ca17301bc67e8d6b049602dc0b2823320860522092c1251f951bf608186fd1bf639fc753806d030e0b4c14181bd046a1bc43c386b91d7a027c71990b31aea04a48598fcb1ae942de091819ea16701b405b816102911bf609581030dfa37e473c8c77030e027c7158319216635c47e581291d51422628783b5211142d629a8026a16704740b09055202142c60968ea8a15f19f43d986ff052942b638586f78f561bda851c05517fe2ff400c81f503ee147c15c86768dfb04ac081809f214642b41bd8c4f1bd642cc6a281291bfd0dee0de806f04f20b4c1bd82350dd61f0c37e90af025238dc8508ffca15f09e485750ad84f231c46fb8e25030e0b4c18c90831ad604a474350a3a15a42c46278deb2166351405e8179214542ce1058279023a404433e87b30dfe3ff2858c37b1f9642c21bdc27900de06f416982350dda1ecc36e867d0cce015405b903d02c2316c105802d1ffe0064030854b06660dec1c983911c9542c613c806f037a0b4c11a86eb0f861bf4857cc351aaa082c7fe50ad84f231c46fb8e25030e0b4c18c90831f9635aa841c11d02c241ce359819ca01319f464490111af53ac60de805500de1bb43d986670cfa1b7400c80611ffe0dec1c9854b07223822095c1031d6237ec73f8ea700da061c1698283037a08d437887870d7202746838ff9025638cc0b1903d016e41cc6ba412b825604327fcc06d016602f40a481651ae93ac608182791ff2420c6fc806d014a38ac18c809d1a06058c8048eb11d51402601480411cc6081c12a8ffa9d6304bc7e58d031c5637e403680551ae200cc856820d00d23adc05483c507963acc7588eaf083e100c80450ad9a0635c47158df902c6047c855c17b10dd420e02a827900de06f4052809d2106338c6f5824b030208c437587c30d261bf404d9067040e08346ff8df31c1a04bc0208069215302a41e28e0b083e3822841c1bd04f242a46878e370496058c84150a984f206f485290a7825e0432852c0b3017a40f4847d08f02c60584663508f99e605946aa508380de0b4c11a86f10f0e1a3481e800500f1419e13c9066a0e7049c086506786320a3a827c24b049233da81ec06f030e0b4c85281489ff309e473c8df700de061c16980a51c4a027467e824b02c608cc37887870d1a1ae482746b380de1b3c36587a50f861bbc35990829b973fe437546a9a07a08ca081c1030d523a447628e051d5a372c02a827700da06140de80a51c7e027468b824b02c608c437586f10f861e1c349868d013601e4014803700663bf677c8d871db204cc03480a9077e3c0420f8efc9f9b081c14846a98d5237ec73f8ea71b8601b40c382d30172015414181bd056e42a2354c09d1f9a1aa46fc8dbd1a060294715831902c604640c386b7208a0672354c27900de06f43548da519aa061c169824b046a1bc43c3868d0d7202946d68163209f01e400281488e4b0c5c16246a9837a01bc02a827903160adc05286a919c637ac125831904621bb437587b30f861b74349872503f6026c183854b0b9619142f08e0e8d530adc0c581bd00de09e416982350dda1bac3d987c30d521c9435b9067021e0c5c18c8fef858a38da7e6c2791cf237dc6dc8cfd00de061c16980b9049608cc37887870d7205240b180a51c491ade0c38055056e413a334c0531f99040e33486b71d223b147028c931b9602e40c2809f020638fa352c0b9030a19e43e086a520dd040e08b820b00aa028c78081030d4a0ed43e0908e8dc3008c1c846b78cd21b8473f8e7918e237dc6dc806f05a6061c05c86b70292027c71281611ad641cc022806f04f208d411981b70376091c0f38e5c8d6f0b4c03782790d6e1e943778235046606dc0dd82471fde3972370c66905061b8415b8da51b8631046de806d04160b4c0de82350dd61f0c37e809f1ffa36b2851c04501dd1b863708c4f1bf636940c59061201f027c6f54669a14e19a48078e7f1cf231c46fb8db919fa09e403782d3030e02e412582330dda1ecc35480510236040a807c2b721463692334d0a7201e429c03681870dc239fc73c8c711b7233f413c82d300a202e4125866904651b860c3806d00aa0a0c3708ea71b860b4c0de80b9215308d4334c6690dd91b861418055030e01b437082d3037a08d437687b30d521b747df820b188202e408446e18506061c6de8c7704161b82393cff70e4d429e7488ec51c0a3ab46498d1704ee01b40de820b0496404c118500f9bee313c6fd8ce31bf20154141820b00d6092c80750a5a08608d2370c11b0dc1410e82186b6a14701b414182b71b8631046de8cd504160b4c0de824b202608d2395c7870e55428675e820b19111d4e3968752a12f1f043584fd780d6)) (q (ReplayFast.packedGroup 6 0x1e6c010817906a703dc26f808c844b01440be806f02c202dc0168c0b033a089436686c90cc2407c350805f01ca0d4c83550199d0e414c8308d6b01a636e40be90190d92067c28780a31d39418672e905320c20ebc835c53f1d29418601680b700be19ec34f80e50a7e11c474a50539d0e05846b580d31b7202e480c867920a6001c11886ed20ab3fdc3d550538146017c1da8e9ca07f040c077853b0186182431782caa07b3a1c81e811f1ad6034c08c8db8a07b09d404e8cfd0496058c7f58e5d008205f4037800b0266034c0348db90152014c74e903b00f2001c01b82311d2a40341df9057083e3a6281dc0b902fa1a1434590970d9e05240ce8ffd859e0c5c186400b84ea33f412581631fd605f40378d6b217202dc01980790d121a1434586a1212e409c36780e501c6052c118819f08a2188400587050f1e3e1427484b49f933efc7128fc91ffa31c2817cd6b022e034c6dc4ffd9ffa3a1a816c17d02c200b41bf4ffd84ea3ff46b580d31b72045c8178249205940be08b9003205b397480c867900ba018c01883b91d2a14fc74f50198172404e7f687aaa0131c943435003837600bc7ffc23120fe01727fec05102fa2fec5fc827500de058408e80b7005a017433c867b0cfe1a0484b878f0d3e1b3c380814b01ca067c22884e9096a3e143e2824d05213f267df8e2502fa09d4037809d19fa092c0b18e871f92043c09781331b7235ac0bd8053006601e4342868b0152019c3c786cf1d3a23dc7fdc437033d1f56125827500de1f5400386869f93389467e824b1f92034c6dc81191ff309bc4434feb806a06ec7f2c079207608c27e4ccfd049609d46b580330e4a1f527e0c66904613efe04d809f19fa092c0528c7100563a1c7d3810f025a04c46dc8d6b030a02e40b280790d123ebe7fb901c9f4f0c8c1624f69a02608c27afc6430e6e0c721a0c341067e18227adc1890f1d3bf6211843c9db3189c28086569d8b0174758c6791fda4072748c2bd1b971c443824d8f8dbe3d540844d87816e1f22651d0030705302e0be908298130144844468784ea1a1a3eac06b1ff51f4603590948f9f01547e0464d8c7219323e6c42520f5198e02b86628f9705fc7f547c984fe40f2117c06f045d1f1e2108fc88f8709e47fe47c1885e41c23ddc6391f5d1ece03590528e2f18e438b47b18b0a3d7a3d6c17f213d1eae0bf906e8f5305fc83047a7883e41f23d2c06b21011e8e31f90188f4318fc816479b8096079a3ccc6391f4d1e561da8ca280c30144030405d80a2017202fc05100bd018e02880628b5318ec2d445a58c7616922d1c63b0b4512e631e84b8896b18f425a414980da05220fac05503e901f6035807c846301bc118414b80da052a0a7c06d029d0e1602b83848707015c1c1407980d601e21f1c07107c50e0602b83808713015c1c4438780ae0e1a0a6c06d029907ee02a81fa83ef01540fb41f980aa07e2084c053021104160298104820f014c083410180a604021f0c07107c101ee035807a80ff01ac03f42af8c1e0aba156c60f05590ac630782b088e7183423942ab8c1e0aaa11ac06f04690f9603883e48c5b182c31646498c72192216bc63f05ad12ee31e84ba896f18f425b42dd8c7e0b7216dc63f05b50b6631f82d88c9718e4325464f8c72193a119c06f04651e4e3dd87b08f231eec3c947158f761c52372c7bb0dc91b763e486dc8d7f1f2435f46678f66199a3b8c7b30ee11b563d986d48d431ecc350478f8f8241aa330c7c10cc11d3e3e087a28e731f043a747378e721cda390c7390e411c3e39c870e8d8f1ce4363478d8f1e1e323bec78f0ef91db63c7876c8eb31e3c3ac46c58f1e1b123c4c7ab0f411e1e3d587948eaf1eac3ab45fb8faa17ea3c2c7d50f351dce3ea87908e5b1cb43d447678e5a1e623b2c72d0f111d4639687648e831cb43a0473d8f0e1e9a36bc7870dad11663d284588dfb1e943c246f18f4a1dca367c7a50d9d1bae3e1873c8c871f4432146e98f9e190a36ec7c70c851b663e686428cdb1f2c32145fb8f5a17ea22cc76708b1006633680188cd719ac00c46678cce0062330c66100310dfe028837e8d730b4c0c3827f06051ac602a87508d5302e40298fe48d2705f485946218c1e40ba2cac6210b2904ae31186348207012c7b440d382523f2a04dc10301a63a447628e051d5a015413b806d037a04ac71f817d0d52345c125816304621bac37887c30f0e1a4c346809b00f200a4015803700663bf464946a99d8a04ac71f8e051d5a302c604809d192619f46c38fcb02523b62343cf5b046119f6105817d037a01b413b8055016e04740b0802d202219e43e086610d621b6437480192166052c7ff8fbf0462147c22a82d50c3a093433b412b9d5a06f4702806d1d8a09dc0928d87013e345c125803302ca40fa069c10302561bf40698dfb1cfe3a9c683806d030e0a0c16981bd046a1bc43c386b91ff23af41688e33216635d41bdc12902190b46096810c81a709e406982d11bee313c6718df91bd6082c035824b037a08c46e5906685a3061c168805506f631dc6818e2b041600ac18c816302460dfe82a805c86f709e40de837b214a0432168c06d04f239e46388e2519fa0b4c0b1802b04961aa2069c0d31bf2340c8588e7918ee04946b8810d0042006c16881b91cc604840b28e7918ee01b401690110cf6) (ReplayFast.packedGroup 6 0xd4e1258fe4844b002c04283531bf2338c6f581bd04960294627820b04490d4e00580850136391c6818e2b026a31dc1a9811b1b7a034c606c1211ae10d4e09a8c7704160c8c1a98dbd025a0b121a9c02b00ba19e47f6903c826b0c8c09a82c4801737dc0058e78810b02740428e7f1bf631fc04f8e3313020d4c0518ece8d3b1a7436480e3033a3026155870717d71cc418d4be981723b124c0c11d022e35d40698dc286a705f41a98dc301a635d40168161076a017c33f86cf0cd3143c0cf435381720d4c104820f1cd23b441da8fe3006213a629f8ec886a702e4835424da03a3d543354085813a026c0428e7918ee015413b820b049a35c404f8e2b06a6028c759435381a636f408b8df9030a01b41a9842308423ae475a865506260c5c6044353822e1e3c33c90ba849b37e4036827700aa0bc405b802d013e38ac0be8161023a404433c867b0cfe425c3c7869f0d9e1a4c0a580e301ca067c14f82d708a213a438f877d0969021605180848393152c2cc4085a13e06f402a809d0136027c0428207041608346328c4f194a316c654817d049a30d40698c41017204640698c41008e09d43348231046a091c167879b039200840af8352849b05f413a8161016e2fbc167811f039309d40378fbf04620a340ce86c90f1e107c2118421193e32ac6538567028b19542f04085813e427c0de809d01360bc40a2808517d22fac627824d1a8a034c6d2811717ea08946f982470f36071c0e485b91ee226043d18998849b06f413a82f1023a404433c8fe1204e07d41188235049a0a8c16c90170f89021604f8145213e09d404d901902fa02140878c0d01a636cc5fa8e751bae02e47ff8f130a7e3c2c01886a500b93ffe1dc86a900c53036087817d04ea30346d9cc09076a0c5c031907d0cf11aa68098678810b048c04280d3008a1aa2607c33b06e90216606812301092fce3c7869b0cf21d3485c408582fa015413a806f17e6303c6d9886f010a2234368819f086a10e48314db382c23654448853b0b71303e13a83b700c619e47ff8680828b05146f54c0d981a303c33e8d928d5336cc4488d5f0d5136ce5fa8e751b661a9485dc3b500c542e603090b380120e026afc2471ed12fce5fa8bf302c2357a858d0452039429613b85511eba07da84fc00b1bed42563c78fd4a0f31e3c83c50199c8e05f400581bd00aa09d4037809b20320114069809d0146310465280b9213e043c28790950d321e3c82e86c9046a3ff40d15095821e034c6208421084642546538cab048e092432a8c65062a428e7b981e6a13f01140be81bd00aa09d4037909f0d3241743808235059e4094186509f81a6310405c817d037a09d42108423194e32ac32a909ea143057c07b509f862a0b3c1768bef054e057c0775095837a09d47e05089833e1b3435090230cce402c28f8452a10705f437686ef201a3fdc7f386cf20ae052c0cf819d09d20c5c653830f0caa32ac216901d193e41c62428c408ba71cf42e94fbf8dde40343679057033a10842118fbea03305f40de8275013a30d40b080b717de0b3c08f817d061a0c5c0ce86d184ea1b443648fff8e02409483e46a38d4619aa7dfcca719560c5c32a830e9c8f002c0de827501360514103820b041a3efc7ff8cf318b6386c71b8e5304960104118905d0d1a4064099903f00d2057c1e58079006e391a7ffc20b037a3ffc05290a1064640be09882c49fff09d47ff823120ba1a34052902e9fff092c0528c1c9f7f082c7df4fc9a0f62fba0a2c00b037a05147e4907f19e53f260a28fc90016026c05681bd1ffe41c483f8d0ea0e3420c0de80d320fe41c2841c1bd20fe0484663507f849608927ffc1bd04ea41fc7ff508180ba00ac687507f84ea0c8c83e867900ba018c01583b51a4541f60de9027046a41ee167830c9fff343c125802b1ffd41c608d8cd4828b027c71b809f1f9205140908d5501a641be08d8dac828b027c7e481451c6e034c6d680a31c9e02e40c2906b876a410e758806297df0524821823497db0b3c0a44145813e3f245fa8bef17da002c0de805504ea01bc04d8d55016e404401686790cf63f8481386610d3e07d480582350a3e187416a8453059e05143c780a3062a400e72784230842395432a8e509fdf407c0304efd876a3bf2229c0e308a603925fac2750492400a5f9c1bd00aa09d40378fef0492357c5f98bf5016e404401686790cf63f8481386610d3e07d480582350a3e038c072861d05aa114e310845320c317ec3824fef837a09d480182311abe1bb480f90109f93002c0de806f1f92043c7df906119e6092c34383171fdd418608781bd00de029460e824b0d0e0c5c1628c88a0ab0cd41c150538c4e195a7e4c00b037a09d40378fbf20a633cc62d824b04621a1c82e83170d1a40647e48feea03333cc84790191aa9414e0de8275014a307412582310dda41747fb868d205e0494620903d830a02e480e502f983a42ec61a9019806601e27e4c1331c6d3efe04f809d18b53da60f381c90b7139760de827504923da26dcc75b087535ae7aa901c9817195418946a9837a089613a8f6882f31ac435586a88017026c7df8e251f9240f46388e8700160474817400ba07a31c4743817919fa002c12581630056034c03c8db90d1202e482a4179a07a31c410b8e9f0422397413a80472032091c14682251ad6))) (q (q (ReplayFast.packedGroup 6 0x2ec13e81bd00de015400580a7014202ac0578c4f1926316c60e814d194a0b4c0b186b317de08d434e819f000a40343429057086a01ea0a6c18702fa38fa05dc00b17f237dc5fd8e790cfa31c43528cfd00561c943d68e2502fa22041408ea1015e3a74448805f0f6619e433f82530446425c3678149029a067c05d850d1e6922461c983b707560e7c74f8e951d320cec443c567072122060058df70cfa31c43528cfd0f5a38940be87250056014403680af1d3a0ed402f86790cf619fc3c78fbb0d9e01ec21a819e8f5b02ac005472582c602ac71246a9895a053a352c0a100151a76169827f212e409c346801304691a361698187029119f6053800a8b0317842ef852f0b7113a6287843a807705f4839400b8076002c75e4453833e01ec1a9cfbb0d95002e01d800b1d510b56015816306fd0ad60fb8017070505e613b85510ba1026e29485b8810b1a7c072400b807637fc04d810f001606f413b8085049608c482e806f00aa00ec723817d02c60ad434c8225005200dc6448ee301523bb420f8ee7077e01a204dc03b1bfe002c0de8277010a092c118905d0d1a1bbc367806f00aa00ec723817d02c6067c34c822500fe10d464480a91dd9021601d8dff0076343c723800b0076026c04e8c890246021209ac3b50a1e018c810819e810b082c0be8277014636cc776403b81360bc4042803b1cfe37ec7538c03180a341c13e81bd026a38cc0be816302ee39a416a8c7f130200ac112825302f235d40698dc301720d4c762417984fa06f40b1822504a600ac4c081771cd205f46028c0305e205e41a9c20f1da20d4c02f83af09d10d4e33f86cf1e72067216acd071cfe09f46fd8e3302c605dc73482d501a604cc6e18119008202a4767806902c605f481d8353006e3b241df8f571d990d4e03c807b048e100c0f38ec900420da407a42d59a0e39fc13e8dfb1c66058c0bb8d7502f600cc08f8e7f04fa05f40de80b717de0b541678e6900820bc434e8fed06a640746e1812f110201a443981f1062a21fc3138593071a17642c0435390de04bc80e8dc282ef093c7f541359d4e37ec683813518fe00ac1a98d7501a6370c0c2817702362fa20bbc1310412083c7348ed1009605dc81f4353824202dc0158c05180605e4104820f1cd23b44229812d1b8606141a944538646114c6e182d1059a032406386230cc314ec3044453816e0614015835386a602b47674353876a3f8a112c02b1fc905e60b280b7005606f4036827d00aa017433c867b1fc2409c330869f0d62402c11882350c3a147c12782d508a500ee042809b0016015413b8225007637e4671806f037a092c11886ed201a407c0bc8d4501a636940bf905706a6313c105802b022e01721a9c2771bf2338c0de81791a8a092c037803f026640241068069215238320bcc16700660d4a01dc03b02f2340c33e811d022e35c40698dbc8cfb00ac0b18bfd17fe082c0be82f106fe017433c867b212e3eec34f807904b2190c390867d1ae2034c6de80b90f523c740a4467d816e1a4c07182bb853e0b5a0bcc277037a05e401582b482f3082c5f18be50cfa331c0698cd50172045c5fa8cf702f200c468d853f0416335408b8d270d4a0ee40314179822e1aa402e403b807605e408c8dbd01a6047c6b841798076340c63b8163032205e46de812f01a605ec44141798076340c0b18c7703220aec0148033006e35c4757813300d205e41e5820d1d6d0aee05c803b1a06058c63b817d00aa0bc415d8207041a398c75b804101523acc39281331ae2143c0cf86cd0d961a847fb8fdf01c61eb40a4829d0fab18847ca82d68e4b058c03483cb20763abc343c40300f50aee01d8d0302c631dc0be806d032209dc02a8179026605ec03388f7015240ec759807b0a1e10cc84a41799a0621bc0bd803f1ff2224412382551ed2398a01dc03b021e0aec0148119110e05e40b18033006e1a1c10680690e4a034c6ec83cb1ba11c966ca83cb1b151b460698cc68d0f1c943ea42bb837a09dc15a811902f33354069811f198d00ee0de817d00da09dc02a8179040e083415d8687110e00ec1258163006608c4377900d20ba1b3c82b868d033e01fc21a86d101a602a46eb46d18152364a01dc0291a4e335409780d300d2331c1e5803b1a351a1e02a8277037a081c10682bb000a05f4368868704963f02343c02902fa349c67b80a91a461a1c0998069078a3d5c68f4687998e00ec29f8d1a857705f403682b5183a349c67b80410152348c3438cd5025e043403480b305751a1e0548d23008205f4036819101720aec034850f216204cc847819e85770f2c1e28d1b1fb2347a0bcc1bd02f21a1c15d8887983a310401980d318690aee15d80d3026633541258ff885770644847817b057600cc66a812f10dd1a1e0bc81bd032209dc15a8c1d19aa04bc069908f215505e60de827700aa05e436880a90d0d1b4605c817d00da3074125816304622fbc16790828d0f00a40de806d0da204cc343826d209e221a343c1330d0d1b460de817d0322423c15d80331a46143c368819e857741fc6634179837a01b413b82b5183a0aec0548178857706f401f8133057633dc343c2c511220c5c6af86868577075c124826d110d0ad60b1835282f305e415d82b5017206f40be806d032209dc02a908f17de18fc1a98be31a46331c72e850f2111) (ReplayFast.packedGroup 6 0xb9a6e1cf7b0e6503e605f815481e703e400d80f29b7b165c7a44db38c1a1b626d6c2c30c6936961a183909b0f0cf41ba4d75853a1c3c1554d718eda1ba216dc2f505b5357e1b48d5588b611ea6a2c6d90f1216a2693c6030a861504027833f06e9348e1b785469a3f1c747bd90309a3708ec1764cf38a5216ca655c3690a81329e27584b8994b17e416e4c9f8a5a14ac0134c93a0720c72644c0df02d931de313865a98e31e2436c4c5b85e20c72627d0170d79310611d85b4983b1f1414f901705b93036281865a980f08ec1734c05853e0b72601c06d00d606640b54bff88a212ea5fec2e306292fee313865e8e9701543a590051f86401c00781f697f301c4214878e97eb0aa45f7c01b03cd0d4e0ce835300f10c26169830897d30ed402f48919f761d123e4c339074a1eb61c186d1a122018235ccfed0d091ade0b38078860709e418c83028d6314bc2d946a587fe00dc3e846a180620e641c1869fa122017a33ec3a3075e3b1a2c0c0c502a910de2648460886b178429785de8867189c32c437f80f20d4c0cf40e388b63d2a05dc141021900ee01b840300f9002e005803b0176029c63b80e3024638aa071c0e306fe04946de437f814e046c63b40e3814e303463b40bb8f5a00ec07180ba860f14dc85a40e3860e038a1bdc56f0ae61822183c10f1f96048c83740e38242048c6aa40bb860e09f40de803b00161eb433e8c4f18b602ec62780af191232940718c9304fa05f40de832101a6310405c80a1183a058c7e440e382fa06f402a81770842107c6538c9f20e206f413e82d3046a1bbc39480b9056e1f240ca86b88177316c0be8c350176044444880e2860f00ec33e8c710f5a048c71242d5868e0d14304417780de09fc1699028829b0d041ba40e39926361c61a40bb986a058462d403b8176002c01d817701c60534754422388a212d20a6cdf9029a08241078e631d6e02840578d031d660c1c352853f1d5d05361908df9029a35c40698dbd030a02e40508d030056017433c9097060e41ec0a4414d9bf200b402e8679212e1a74167869305a9038e01d8ea9007637e4756818701760a0c0bb806d00aa002c0a682091cc6028468180e30096088c1bd86b71b7a04a405e898109c203d21bdc02b0d4e3d547dd867f213201ec02f8433015e3aca111c16306fe38aa071c0a11a0637e40c3828300da01546b88165015602bc7158eb30446038c334422380561ecc03c84371fe1038e0b280b7005601b436686cb0d92407c3508fbb1fbe1e3c02f80e301ca01ec0a484370c4217041ab84070eb21c320a6cdf91d5a061c14190851b7a0284681802b00ba19ec7dd830700f201ec2e0814d01a635c20a6c05d0cf61a7c33c90970506061c8428dbd050e02dc0a680e302920bcc1128222860f058c16ac0ab1c5508960dc90691f8a07d20a6c14d205a38aa111c621215a097a0bbc03b0016029c63b403b8176002c0de827d044600ec0bb80a119c600ac6ff8321015e1ac402f8679204e16020bbc17702fa08940558e36844b05dc0be818505aa0824050827d037a0c840558cf306f6089216ac177031205f413e81bd01420b5421a8cf31ca200ac02e86791fc2409c8058235059e0c5432a8e550aae121472542d581420c1c0bb818504fa0c8483e867900ba00ac01680a10da233520bbc27d037a015405081770412083c16a8d0f1cda3bbc05580af1c6e3bb40b186a50a7e3b8a440c5670e470ef41c842d585aa0c84037869920ba1606391823085ab02bc19082d50b02058c112c2250e47091c14c4437886e10cc2294581815e02ac7298e4f2006108c20f8e551c96159c2f042d59a46108c2108d291a4a19542c0417781421c8c0bb425388421e3a0bbc1bd04fa22041188177046a0bc431f82871a1e38dc16a8253180e3ce2391c0a102ee0c1e13e832520fa19e48404177837a09f44408235059e1a7201dc00b007638140bb8181015637aa0bbc2230076002c05d80a119c600ac702827d037a01bc02a81770412083c6f98e0d1bfe02ac6f580af1c161ac402f86790cfe409c391878f0d9e08c4211841f048e383c70485670bc20a643228317033a0c1c0af8167056e35144c08da48d630ed4705437f864e40ba0bbcce3005609f40de8881210a017411a82311b4a19e41278fe11be61ac41798dff029a37ac1bf815f02ce26046a2414d864e04b444441358c4e140432d403b844602ec00580a1015602bc0a6803b1a2e38fc78081630d4a3be413e81771ce204d4107853f1e051a9601583ab08061a3602f905100f504d60b181348077053413e81bd00de015416982350dda1bbc8068881203e3fdc7f386cf20ae082435b837b0d1a02cc00280b700be2fa45f7803b062e1a9471b8ffb1dd92fbe6d68ffb1bad2fa66aa8ffb1b250dee847837b19aa058c6d64be58d061d4422046a582520b121bdc15f06f626043528d0e9303012c47bc0bd025203ba1bdccf702c6386a01dc2d300760dec71b488184fa01bc02a86ed201a407c811905700ba018c805803100560e4c1be854b1a363cf468f42238176002c1118881014e313a440c27d037a029c05080ab183a316c0b1817d110222466208c8901a61a7461a82cf016e2fba440c17d04fa06f405c8bef059e0c341908c888e4b3fb47ea46b38a521502352c1631c6d1a76190830c886b05f40c28dac8447)) (q (ReplayFast.packedGroup 6 0x2d028a6c5f90559307631f8c1c948f184c30b8a46a297125c24c8a5494eb18e431d8a7482ef061c0bb508380d6420a74fc4211d3d0c2613f8308a14b083485251498c0a0ba2880c0b7220119be01a866ea0f7062483d4eb3885a3aca702c0b91c091ade01986b6845f09fc11747c1831e1f023d9c02b0f6544a620e9128a20700cc881514785f21e627bcc5ad1ef145162ab8662a28717d425d4c7f8c0e0bb2632cc7f18ca082c7344c7f840e082463f51418c020b9a89fc5910c611d5e36c8757081144f618586588d2b1a5400180111cd944ee16a8390a27300441c0513787da026a89ac5290a8544ce19a8384a0cf092483347ad8b5e1772331c7ad0cc544c632a8504a25f189c2318503091544b602580f690ef21ec43b849d11093c3e05780ab0a311ec678787b0a2570bb41338f708f2b3c3c3ca8cac9e1f0e8c7874e33805638ca264c0cd09911aae1da850f0881041e355810681e300fc05e812701e114ce2998026a2530cdc1fc83e0a24f0bb418a510783960902719ce3300b9420617180c5061a2ff40ae84632102189c2454e5b9cb6082c88351258ad2080a891c4cb0a094486062810ca23f18a42bd511d847609aa82fc1cd03fd1bae82f814e86bb0e9c2018037083e0cd485e8745200a1bac3af835d093610ea88dc335083e00ec3449119a00a0e0288bc29d0ced42d62ab90b4a213059c88451158d121b540f044538066114a889c4cb02ad44460bf8e0886a7059c1a9510f82fe443605a901ca217063480e510984aa01e2879c20b04ee43ca883c2091ccd44162688156a207059c03d510180660594072445382ce114a3d4c2b70f5143fe31484948cdf095403e443f8cde10fa87ec76509e943ee38782b0990b321464383af1dc132161d1839719093eb63168fad055943e6105827721ef1e3c7048679000a0172774c3a3076a3ba287ac1bd0f9d402e13e900a844b082411250f383164212878c4db06e943be12a8f30a1db0e5c63e50eba04607da874c61f0c61439e08c817f0345439675c8fe2a1c717bc1564f0f876a0ee478741c189ba055a0dfc1c1037e17ea870c749200a3d54803800d2039437e38586e7043543762938542a1b7180c2fe8490a1b316642938546a1af0a0c8424de98e0e0ac2670cce11bd205946784ce182ce05846704fd18c261922623c3e90b65308e19c83e0982b06147e84c139826309460881631845304e6098c1502ca311a609c16702c2304a3d6c017000e1eb2319c61f0c6543561af86eb0cf5434e1cf83ab1b11434661983951861433e33c874307012246448807a9cfb41a433c81f30f1d302614e8c088d430cd43504e5b9cb6084473e4d4fa0ca0a4261dcc3b022a30aa61ec119187934ce0888c3c8227044c08b811d1a65044e6a781131b4d363e6c781faa19b0be43cc90cb86361cdc3ef50c986160cb2863c3df0811399610582091cc943163e780170711430e293857ea18319fc3a4839f0702002402f430383020c0a85fc2770f9d198e33181f69f4706140c38fa2a17b0cd41cb8380a17306e485ac28503ed42ae07a84e101dd42a621d8fef9fde1d7a84fc56d1f69426e20a908f867a0fb2844c5030629420e13d9006899313240ae50818616140c0ae507f839a07f283dc4b1029d41ce029818d0d3141c6232834b0c1141be2658f66a0d7062c08446f384621bcc39685d0a0c7413c304503f8c2e185476c906309a23b642e186170c162b1481f84db155d418e56885d915ad413e2d5834b07dd40fe2f485eb07be16f436c87890b451dee3c4877aa07706c409c502f8eea05aa816c6250cad40a62e08406a04300fc0344ffb8a4e3fea6c3c5430a82013c6c350198b8201dc206c6d90eae1032809c4eb096940461b0836d004d3e3e0b78f8f08e54026024808c9fab183c7ea50038a4e0e342bf4fff8cda3dec1554eab9d56344c1258ec29ff7164c2a04ff98c3a147433b4d0184aa34027f8c2a90c113fae6a78d3f02c632fa7f2c29d01b20ab27f1c29d05593f66314909a87bb352c0b18cb687b70f6c1ee86648e2f182c17f87169fab3d343104fcf8f6e3f2638386209f8b0f7c2d14fc187be12d27dfc11918411dbe387876e9f5f069c16545618ac218227c0c2c302553da6194812d06591f2621287c898e331c42d24f579df218b2781c71b0e253c067c087d89d731c3c75c4ef98cea1efa773c0a706613b4614f8f929d9f13ac25b4ecd8056017c82887a49d93185c15182ad1d8b372c15f4ebd82ce05846724eb98f7e18b275bc60f0e0e1b7412d82b08fa718e42df85c50fa53ad60e881d30c110cfe19f845b0b260dd2391c33b0e453ace2ab83869d5f0fbc26a83f49d5b01c4213878e9d53085c7464ea78236041a74fc50909f53a7617181549d3318643254e9584ce39fe0e2823e9cf3119424183470c1139d61fd83f9198539c672a82cc9cdb1a7c1c04e5d823632c272ac6231ca70b1431a4e51815a027c66446d1883e0e7c36883869c9f012c07a4e4b8aee07fa723d06d087938fe2288f369c67414403c4e2b8b6a3d92712c0cb05c2057470dc503061d383e05a80b919653836065815c9c1717047af4e0980a63f3a702c1851f5e1ad40a44dff809e009a6fdc1bb049e41326fcc6550bbd37de14b808704dd37ce13a81bb049208c26f5c2e306193766171823e9baf16946e8c2f10442) (q (ReplayFast.packedGroup 6 0x21543c98a1b07be129c307863d0cda3dec167840b100e20144f5829d0c2e475c7c9803916aa17d422a84571a8a03940dd86a296ab183c31e866d1ef6475c01c829d0dd21df488b85250a45102e307863d0cda1ee47bd86e90efa1d6455d829d0c2e0aac31681d7081616141a7854894372db43078a1715720a743368f7b23c20aaa3c9c4e116dd148e31e8f370f263ca40c48523016e487242ac4e117250d661ac84e1149d214e31392368bcf12d492184ba86b3138c167815f09c20d642f38499172d179e5e18ba90c1e2834321870f0dd21df424e8b59249e2d1c5aa8a05108621141ef829d0c2e11445ff8f9305563cdc33b80b701c2076c0c4852324390d662708f3316da2e2c30786e90eb2465455e8b8f16a22e7c4298a1b10aa2dc414e843907be40a4204835906a2129430786430e1e3e4c15581db049e179c05b86a3220146562518b4e88170f7c203840b0a12093c8ca84b49e672db45c5860f16d62e5455a8b4d17122e4430b83df0dd21b743ac87b71e6618b290ec1491fce19aa5b6cb6d0b8216f450b4b6d96da16fc5054f33875a48725d6cf3317592f062708a60975b114425b4a5196fa29445d68f29178149662288f28a2db45b41208f71803a00941ba4ba98c7a18ec5d44ecf94e23dc42a14ad98c762b625bcc4511d9d28365bc85bd0b7e28325bccb790b82289a5aecb5d11a5495e24c849d0942233a92acb9d0b7e28625c5c63d0c762e2a8b8c9d10b1a2d6a5decbb30c1e2b345de8a5122e22f025cbc49716c92d7624d849f16b92d4e5cb84a316a5494e15282e6a4a32b3424b8aa4a2970a7430b82bc94e31814296920494db18545384a55851a0c6a528cbad08a22e52527ca4f14aa29b424b8a62949f29448a584a3149d2946528849d14bd493e55a849d153d234e47488d3092e2382926d23b05cd492e30992498c2e185456a52478c161b72922c6171485490e0a191c494cb18f431d8a64a483260c2c68a52a47f1624537523da4760ba28e2c4e723893c1622d91b49c8748f4782850f1c8548f628585091c8148ee15282a7004d3e4e3078f92a38b471491b4bb38c7a18ec5d94f7f86163dfa91cc2e71ef2182291bc30b0cb548d63e28f851e5148ce19e83eea4630f7c809522f854a14b4304520fa41e16f42df8a0ea45b2ec42df8a22a4572f3c2df8a3297072e0c2de85bf14212e0e51885c1170548a690785bd16e5489e0d4832ca44b0a6c155522382860ba2865d0cb0c95271e15581dd138d48860ee82aaa43f16fc514521d8766101a901d1ad05f2432a809c63b0f8a3e1436c878909d6329c80981430bea17b42d4864d0442480a90dd1c70a8d485e7a581e6976b183c90b4ad98c7218f45da49d795b2275c90cc1dd23ad485e36e92158e620c7a909c199241605ba3abc0770ead484612a82b0a41f2e042e08a2ea41b0cf41f951e388b6462a32ec65d23c5482e30786c10d8e3dec32192098be60ab2903c4eb23e5481612082eca4070bc41755039833240e2900c60505cd47fe0688fe2a3fb08dc13851fb8f3e1e442ac4d758c1e35d23cec5c523a61e7474c516da2da0902339c6730c59302617c8c08a3f3474c3ce91f2a3ef0d24245516d8a5a45b28f8c70f23e147d63068f32a3e7171430c8648a3e317bc15551ef844209c28f6c199233147ae0b2840aa3d301dc0b751e7804209028f2c29b05d93ffe3078ffea3c70c2c8df51e183ba26fa8efc29d0c3a17ea7d5c2f11f55461e0eb9186899b133430451dd8c72190a8edc07302dd475630f8656942b18ec50591d514294766023808ca3ab16f48ea51d7853a0aaa87dd0fb0c85475636c878923a714742e285a29aeb35d432142639e56098a8e8c0770dd21d6420551cf83323d7a8e6c2f91ebd472e143826aa283122c1899140a3330be48cc51c98bf211ca8e3c1d7055547163008f6c8be31c34387876d0c8617c4239514da29a11ca8c0c5bd2301470e1a183eea3830f3c02183d4a37f450432d51bd88a2465a8ddc15705d946e629391b78c5218228dac6270c11436686c8548a367008c00f80f4a3630a7415751af81ba0ab28d6c61b05f2192a1a5c34b07e946ae314848aa32f18ec28e86150f5e465a7cacf950575450e31f8ed18c1e3b422f3d1430bca179c2d4877b0975450e3e28d451f0a450a8d4cf3317fd469e3128582a34b0d2c19e854083a7074c0e28542a347091401283f4a2cb45943ec4b59893212745ac51a18216009a8cfc499093a2d6a830c29d20c23f8a8cec3671ff5466e0628156a3331c247f1465d861619728adc63922b5465e3db862ca1c71b7433687b71ef6438c31651958bea35128c9c0df232306640b7518f9ae211ca8c6c14305e21e4c14d82e8a317188c245518992ca037c5ce51879ef60ac28c2c5c516c1460e2e28b98a30314746a24de99bd21eda8bfc451202545f601382a70f63119c30447958f621e528bdc467019d45e67f18dc3063d45de16f865aa0730c7c81c862ca2eb3dec3bc4f839f0618b28b9c29704e545c614e8ff8a2df30147ca8620a2db07142a3516b86ce151a8b4c37122cf07942a351658f7240ca8b1c96901be2e8a8b0c60b0c1a298a8afcf7b1fc545760278272a2b71b743db90329a8b18ec6a251598c4618228abc19902d145560e582448cbb197432d86250f59454e30f865aa2a302fc07b514f8332) (ReplayFast.packedGroup 6 0xbd416b90470c9d3b3e38a87d88187030406186089ca703343044b5196a239ec1078c789baf26bc5b0858916c90d36232834c9a8b188417a8f9498ff3f3c8194a11942246b25e9c1f11eed2d562948b550a8216e426b8b1e977b0bd45424b9f95ba0bcc5894b1f867a2c7a5aacb550bc215943d984e30a5216e426b83ed0046078c1a48ff0972f18245c7c0c709212e068ba862096db06f40bb4a6d8c5a40cc5364b55810609c25a8c20d042e31a23d9c4d709ba14a411d85b50b72138c1f68349067a15042c28547004a3d9c5a88b550bb22db40fe808304de0a1c05380af09c22e042cb860105360cf40af8e53021e2e3c0eb8247173e2ecc5de8b97092e26bc5b081f118e61ecc67f4b9793822e5c5cc4bbd9576125c5514bb394c2125c5294b9f973e2ecc55789b9172e2dfa5d9c43915462d845cb89ae973f296c21c8a52972f3c6c81a82aa971f2b2c4e88b5b17762dec5c9835703e23a5c1cd8e9296ab1374294823b0b72138c1f683491ece2d445aa4b83a2ca3f425c0c3d10b312db61738b598ca618225aac50522812d4611d8b1c963f138c1f64b1d81060a5c1374ad38c5215f2556c10d09212aa6309861715b929c63098bb894a30c2c09a45338c7648d2298c6290c1214c42994a3185e2488c25b4a2f8bf212da512c10f059928861c683ce943b410421d4a1b894e237a3b7c76f08e50d661ac8704942b0a748d74a13a28e28467cb91d6941f18f431d8a20941718f431d8bb093d707c42ac49d797fe1dee3bd85a290ab0f7c203482787be3cdc2848406900b141424747938a82013c0f346778b2e43a20a4c4a516a10396270814901ca29ac53084971b7a294a2fdc6250cb1172623291b489e311941c5834c86b33e1425b414981ca3d2407283590292135c27084e30b2e1644278830b0bba3e322e3cb4b092e2dba278d20f0c1e2b6436e87d709e2171c30785c9092e2d5c9188b668b932e949188b8c8b8f2e7424b8b6289e32e045c38b73240e2dfa1acc4d706b20394270814909c643a42cb8591241e183c278863b0c861c3c2e38ac514460a743c945c78b8e2cac24b8b188b8f183c31d86430e1e171c2fd85c91432125c50445fb9732125c5b045c987be183c31d87c50f0a1ba43be86430e1e14748c085a30b8647547c684e705e212d479c85f904920aaa2e3ca0f155e48644dc44f189e218f45d844f1a41e183c321870f145e275490c8ad686b3135c1ac814909c217ec2e384e30a96149c278860f15b2483c374877d0c861c3c5d28827028619da278cad9241e172430786dd0fae1c4c5628a2310b22cc414e84f11ae91726307920f0dd21df436e87d710aa050c40245c78bf62b640a484e109c6171c5d28bb9241e11445e6860f0b920a7456e45c99ff22b722e3c60f15b2483c36e87d70b8e17224e3d0110a8117265d785c5166246b456245c7a02613ac1ef91f3163e451c55644f1a35a451c7bb81dd03b617242e384f10f9d21568098b7909d60f7c58e91471551201630786430e1e19de767854308170a6c8e3435989ae0394271920f0cee18ec2c885970292183c270815f059e190c387835905362014036840b146a48844ed440b8c76183c90786dd0fae102c307863b0c861c3c7c98855141e27bc51188090c3611445aa48558556183c3c981dd08a213ac79b89b8900b18ec307920f0dd21df4402882717492016307863b0dd21df4321870f0dba1f5c2c8840b100a2de43c9d2211395102e8c18b2b235a2aea1acc40b02860d62205c63b241e1ba43be840b0f26209e5c3925917711e4e3c98a1c881718ec374877d104e102c40248278f26285450583df1425209618982e8900b2de4511440b8c761f143c286e90efa102c5bc8bae8f272e9431d87c50f0a102c5cc467789ae17ee271920f0292183c56c86dd17a21f5c2fd8ad7228e2cfa2fdc4eb176105262718a0d0c1e2efc31d86430e1e28a4565829d029117ae311913e87ab1b743eb864881cb135c072435b8c7218ec5e94359a2da0bb21aac63b0db903960728a7701ca29ac2708227893229820a4c2ab03ba2742072c4e306b203940a48bb683bf0e341ea414997662e0c30786e90eb21df40ef8451044e0d542f58f2907be3cdc0a184e70a12101c20484710f26093c0a489f0849f0a747c9414986b60f7c3078b83176619b47bd814915a60a848c0824f055d17ae3078b830cda3dec5088ab1053a48844dd435589c22ecc0ef822708a2183c5c186e90efa2df45288f370286139c3c98bbc844f2e0c30785ea829311445d98b830dd21df40af82cf156220944138f2906aa0f7c79b814309ce13b43c9814915a61ad48c082270ccd17ae3368f7b13ae28c20efc4e11745039627180e52452077c292c49909c22e320efc60f1752287c3368f7b15820a744e340e589c60d64072849903bd148e293854483bf2efc50684510c7a183c37487c50efa1e145bd83df1e6e3ca4273814314e2148c2fd81df0f262892291c5eb0c2e18542d18ac70b86164c1c6911e83bf183c31e86e90efa1144794806d02863cdc27383df0cda3dec3e2871102be0b3c2508e050bf6201414e867705563e4c160852503be015429148058f262b1a2fdc51d230217ec11091e48fa7139c32d479394e2164c1c686290afe122c8838c7e8d470a7415f440b8fa6171428e8dd681cb18f4270815f16da))))) (q (q (q (ReplayFast.packedGroup 6 0x541c048ab96a22d7a454c4bf02b1222645488aa90df222443749a18c120b7c2dc48f585ea0be454048899112066c0cb88f4911326840ca88f890df223c444819910dd2cb60658154933b0be44ce4b01957e2c041798b2ca58b104c25e908ea393037c8e48f928a6716f429952c388b646da6efc3bb0a8134f60eb90fa9a77037c7c9477b87be16f43bd84b487bb0f7469d4ce799ce377c0b28d4a99d305946744ce199c234f2960c163033d15ee312852f0af54afe23184cea1bf437c15752bd804a008c154529d8a4e4a7295dc0e9021604f295cc63b0b7a1b7295bc23724994ad6011823b054e026c176815307d9459e1b99166a56708ec84e911c8543140c82940d58542035415652b18646302a957c6171d72475a3cbc6750f2d4ab67fb80df0d9a19a2848d09124854aae13b81f68e771d0c39d4891a4860fec448510d83164432649c617192524564a980dd12294aa624c84a111cd4a9e4af849912a14a9629785b493d718744f55035a06a0862951c2e5086e48e2950c29d0c3a07c491085590ee61c1294fc52f0bb216d28e5c2f31e3a0c6c11091ca8fab0a7c3ea529da4e2160a94dc30b06514a6675a8240a52f08dc176457b8bb215ea3d1c1470f453be617f86170b1246f477c90328afb18942ec857ca4ef118c1a451bd83e246f28d0c21724ed068628681a0a0cb014413a90989fa349fc10890649ebb13ac7e841c189a2070216bc2ff05460b5a266c4cd05d9378e02680ee99bb08ec17582e70c0a032c88985b8967b2cf46f18cdc99b709547ae4b3d82ce3372573c16702c2336a0fcc28303f12a4659e8ae705fe2a428a2c42d22894356018833707fe43540304de78c3a07c48d0472f9e3a0bcc3974cef8c1a1b7266fccdf02ca05846774cdf99be059c6f34d3d9a7a3312676cced197135366a081631aa134f66a981631a8533b669e81631a993376676816119b924f61cb84711279378e0b28de2a22b010490b4035806a095488a866ea4ff00bc93f5295842e018a949c02f00bd30f60918c3ca523082c8b9528f805601e2946c4cb211d4a2e0e5856903fd4a2627a80b3250f12b40ab5285849609d414752839d6a08fa832d065051d4a0613c8fd29b4706046d1527f8422017293ec02b00bd49ee15182d8a4f3013c1b280268d973f7c3654ae5804a008c572527784ea0a523a0c7410d1d256e4ad887f033624c293ac91b11f207c44ad52738a4e16442a15271839607f27b1c03f1ec549be3a5838324db004400b87ce89d30e6c274526b80a601541604d4f9a9e0182934c41d0879499e3038601091d49963c387daa4c7119c248515b8c16456a930c04f1f2d3e1e7c384b6a4bf09dc331525d93aa3c062de89b88cd7186c7808798807b0cdc01e866aa4b7120c23e8eb4a0eb014483a52598ada1c8a928c42b2179493e20f90bca487109419c83808d1b0ebc1ff868ca46b03148895231831a0422914c5290b69488e17887d2a43b19fc02f52158a5e3102908c4d70a09481e2d783eea3ff037c7f151e5a3fe11ea8f0c29f05b146f615182bca35f46b47678f76a3430a8c17982bca32f310411d9200a32b0da47fd510980664422860c41f2181443e13d82948613061c18450e18222443a73ec0551cf93fe631d8ff887b701c41ed44b38c7a12ca7d2c60b1f493fd60298ff49f4705f47d1507d84fa41f285ac05321c1328e2ab8ca3216946061d591758062017a8b9c6df0cfe017400381f69cdb045c860839f1eaa1eac00a80051cd945b60368c14a2cb01047d44eb7a2ca096632082591d6e48528b2c6dd0cda1cc47bd9211063d45862808518a28f037c8185141809a0dd27d8cfb1227f3df48184c93992618b288fcbcf0b7a2e1288bc4eb0f3144060419172a1f3010c0345047809201340bd4f2f8b6a3cbc2c145ff8bfe180406750298a560d942a04ea58a92150c29583749cd33f7c33d4ba788a211ca454c2f5115126f64de8ba6968b14b40f18542954b2a945a24d339d0208246414c2d804e054491e425f894e2daa114c22904bd044e0898c591a6630b2731c29f20252a1e0ee8a869cc3092418d45ef8bde3e6a590c5c10b7e2c823d8c6290f6133de67b8e690496398a680cea51a0239824f1c2f905ea278a809c2f505b12da6294854316d23fc602785408d0f00dc3434fcf8c0a071c3c94bef80422fba7cbc33d004d2bb65768aef093a2bea576c49915d93cde80e800d0f1d39968d0813886930d241f649978a52265a4ded24f094626f262fc2f10e131c241554b158c1e4582552cb1505e62b7a54dc2f506392a1e52a8dc30c4126f654d8a9f09322a924d3c5c11379234e54388d2933b0bd453d49898b8209924c3c995133a0bcc4d348cf919e261c4c44aeb95d6317c7328e588433077410c4aed89462bb263cc1dd0c413076073813c972b182c8de4b698a5216e482c854296bb0b1c0a04b55821604da5a6c60b232d2bae5b48c78932f2d542da48cf85f20bfc4cb48cd919e23342538b4c919f128424c88ce952b015487c48d395d60bfc54a414996ba234c0a48b9496d308441038c6896bf3234761820b1d192d4e5b48b5f16a52f1e3078c1c974f494455e4b6996d22e9c24b8bc696bf127424c8b5e9e670bd416b48c585e6231263cce7b1cca31e2572c2a906811a5602b8694951b2b9417f8a8c950f0be417a8a868c9f) (ReplayFast.packedGroup 6 0x7e60fc9319199a02a42c7c0a7197a4a2c0528cb50686331c038833b1986332420d92cb083a143c1d3843b10821d6c2c7878ea63307e41a1833b198602a420d92cb19920ea45a541f9814a32d41c88485196207e465c85770ada333c666931b204a108c98c531b84f64b7298cc17f00a6143c1d9916d9e6e11020fcc485196211f41c8854b263607e466685671ea6333c142916d25f232cc660908985c2032c844815c83f34c6c0548cc9014a32d498c81f904ee4b720fcc3910a961214658817f03f2330487a916d19763e2c659531b815233240528cb5090a32c40bf847d0722152c2118ccf110e0dec666931903f2330432a8315197e48ec7a48065059507e615b810703f14c6610692dca62f460466153158ea21f1a989c28325f14c3e215930f19894c467aa87aaa61f10bc2138ccf198e0d0c443530d9d6a0912354c24507ea0b3c354530b99624c260529307823232d2982c42d199d4c0e0fe8cb88e93494427d86fd0e910906608821719820c6413c8fb7196e00bc7e88247049232ec0e58f27040a0904662854b0b5e1f246635301a4e201bc65d52f38502333c13a8cbd074a4bca97fd27119750f8e20e833707c542f620f875f200a42f297ec0ab19794bee169814ea5f3062c02982b71b1e401c7f99023002607ea6c7c00d001e363a381d2ef03450e962bb8cc50ad233341d28c11015202940538cc9196a32f413a824904260a4438186d18ea24b221d2c577198a15a4666802f074a085403086790d021b443808cbd04ea092414846d1815e3324368841f084633142bb8cce8da302bc664802f0a964be43688cc4a5f302ac65a805100de15dc66782810f961e3c658818319454bde0578cc9083e10846518cc4a5e7029c60880ab196a02bc66492f319724bdc97a81fea5ef029c60880af199202ac65a92f319724be466292f703fd4be60558cb5014e30440578e6d19914bde0538c11015e33240558cb525e632e4012811702fe01441c88393118a4a4c665850f0cf219fc80f87810d9e4b5c27d90e71982191418b8312a5eb107c2108cc5118a332a979c06f022e05fc13e82090f96435c2108423197e33046658ccf25e30c8460552ef821e045c826c10d19613ff613a82491fa23ff482652ed8e863c9c1028cc50a9615a41c383a519994bae1dc86790eb64a540918cb51ca24ba621092e78a121102972c28708620e4c0c880b125c2019c658912124e232cc65c806d02fa015413b8ca30927108424951558726332472880a9078232d46088ccd02464a520b9d155197209dc17183150caa333c25f88a902ba3ef40b984e3016632c465a8f67198e01c421492e3823244428aac2e30396455472582050d6241bc27188a8a5c3029c65e83c5234633341068213240a32e28d1c0a5196a019c08c88929f170b8c26492e1198e132c8d1848302ba16c47c552e180a6107403890990d9e046428781a3062e37aa96fc01303ed4b760538cbc9e6f1d7c3ad8ff71e6d4b6e1e2856d07214b660c082790f1d4b5e037827f200d4b5613b80af19794a2e13a827704f632ec65c928b199d4b4e1248cbaa5a302947288c11073608440178060a59f108c6674973838632dc2a2c1cf0396075c05280a9014e32f41368973078a0efc2a24973839632ec1248cc9196a143c0128391118a15b428c8ccd042625ca7e6c2491f99495e2168386a40b3edc65b46f385021bca87ac06f21e9429665d90859bd632ca840c0c51d393fae1058c111fd640960548cc89fd7155c2168f311822029465a92c907362c0e581875e9e630a14105839f2289316620792328ecf060c2e8472d89963d92371c0a5196a163e0bf8c5882f31544106827702f2173c21186451992163c00380a9182201843408701204a0c4a2c7c551041a09dc0fb86e30ece163a2e8c551041a09dc3e7806f00da003c65d8cb3214a07dc17182470dc6090c396859b0ba11f3e13b80550f9e1a6479881b7037a1cf41238cbb0ba2376411f859b05be48126d3c73d0ec5347e6588ca3890a332a62cc48519612cf66588e5d21092c361088cb6960740141c34ad587360e8c6648a9181523042350ccbf0d3f04bc21ac3a318210e0e1c18cb505a204b40628cb3030e3e9c660438382fa060c0c08cb31996330423f8487070641fc65c4383890a420465d8cc5224204bc60883a3021e11fc2438383199e195418a82e1086a18221c1c3831d66002434f4383885a155c0de806f050a0154651838304160824802874d197a32dc34190071522043c09686a100be32d4661802902fa060c0c08cb319963304062848708fe0c847a58e250682009a548d121196605f4541c0ab196928062ab8335085a0e224fdcd1f23c115862b2856091bb29546e19220919b18ec58141498292233492b84a90946237243ec87b10fa126444249f588b6123a4f9cb3d1fd527965488b0d05e62b524f1ca9105f20bd454148cb919627944fa82ff1401232e4f189f305e627ea462c47d0906073245ec889118a232a444c88911792a9662c811b1b4d234e4698aa49a5b046c09081231a594b362448608960718f431f8b029ceb39d46c652cba596364c1ff8cc8a597100c1fc8cc69fdf3fbc5af52c9883e143c1cd8440a58f007c1c84045808a03da934c75d0e8e0f8a836c04d01ed2d7e1fc926896a30ed4220906d00bd2a0670490b5002b)) (q (ReplayFast.packedGroup 6 0x15434d87510612331411a8ccf018e008c32280c90a9615441c88ccd1ed60e4c1e08ccb0f8e3322064cdf9197201540628cb300da1f2484c8fe7061233141698cc7045e05dc66080c9018e02cc01190f519760c54167814f095a0fd42d892cc861308d4667822f1bf232e40628cb300da1f242ab842d061232d40be874b21890b4e11a8ccf045e37e465c80c519661f2421482d3198a155c1848cb502fa0f92184c0a51ca20e6c8a28c1085a70c243228235199e10a46fc8cb900aa0314659806d018e1f247b58ccb03120b4a184c235199e10a40bb8cc11bf232e402a80c5196601b406387c901660c246628f6b062a332c16781891fb641ea184c235199e37e465c8557086908d618485e1018a031c0648177198212cc11a8cc70a960dec21a8cc4846b16ac2d782350c1112ce18485de886b08bc6fc8cb9018a32cc3e4842507ca05f465a80a51ca20e6c3318c1087cb2b54937430982ee33046fc8cb900aa0314659806d0192031c3e480230c8a194c32a8609199606247d38cc7084e0b4e25890990dfa13f2117c177198237e465c8055018a32cc03680c9018e1f2401182b9199a08bc6628f5307260ef41e083c5198633246088031041632fc65e832101560c4c65a817d216a073433c8ccb0f1e1954967422f82ee33046fc8cb900aa0314659806d0f9202cc011822f199e155c7f5842d197a029c05580af182232d4664817d197e426434c87cd0d3a0c847f3873d198e0b3c189814f0c8a12b42eb859b07e908be6fc8cb9057233340bb8cc10192031c2b0822f1976178406380c90ac23ee42ee422f8046031406380c91bf232e415c8ccd0ac21b7c0bb8cc100aa32cc03687c9044208d430491270caa332c0c490990d361bf43a9822f1f4e331a11ac653224d08be0c4833909620f942cd85e30c8a13f20bbc5a11fce10d40628cb305e237e465c80c9018e00840bb854b06f615846628ccd057208d41178cba846b061c3e480b3004606f416990f52016053c21286db095a331c80683f50b3608d215cc20d041e32f4159c0a7182108be2bc85ad236d05de2d08fe7086a0314659818705e237e465c80c9018e02cc01180210dbe05dc66387c10af20fd465d84ad25f505de011843514020314659806d0f92061c6fc8cb900aa031c06486df0d3241742d087291fce0bc4059802117b21bbc2bc85e31976191432881bd05a60c24117860902ee053c15c82b30a3616fc25946ef80aa166c24386090b5a1bba500c435018a32cc03687c9030e37e465c80550046031c06486df0d361d4c2d08fe705e202cc0108ccb1402331c258907b05a632ec2bc85ad0b3618241f2833909123312500ccb31d5e1f0602a859b0b5e1bbe5b68cba8dbf1b7c665842b084e33146638fa725991b7e2428cc50f82109466345a1886a031465981871bf232e402a806d0192031c3e480230cfe42642d08ccb0dbe107c2428cc48dbf008c06380c9086a19fc0628cb3030e01b43e48df91972015484c85a119961b7c1788021199202bc0548cbd1822082c3778cc5084a331c3e0854b201632ec2d785788f8317742f085ab0ca21822377c37b22aa0e422d0c4210856332466280af06f60e448aa8cbc886b333c0628cb3030e37e465c805500da1f242d08e692132401c37e900502161bbc6628a011d66330c1c990f908691bbe0628cb3030e008c2428ccb0c8e1f0474f84ad096233246638391088e3d9a2d0c629199e0314659818705e237e465c805500da032406387c90166008c01086090a5e15e465d81bd05a61bbc11a85a1198e39a484c8fe7029e12b41fa4e69818e0314217842d19963dac66246ef80da1f2405986ef201a3f9c82b814f085a10a42568cc51eca331a2bcc2e9048915c62b885790c111f263e48df9804207f23e4c0b30046006c65c8285050609dc13e8ccf198232f465d92d5199202ac0538cb5182249a4167923b05c632cc87e912b196e37e42ef85dd005e082466586530a1a1f24064846b19620fd408b8cc720d239a483d47c98a960264304837b0ac23314666839f0f9242a466383f7209d43f665c827d19760a0c660926905c6008c00d923b050a333c01085ad21fa332c233917d090e033a87eccb904fa32ec1428ccf0b5e331c1418cc124d20b8c65982cf04ee32f40558cb525aa332404c809501661434258907b21fa1aea934ccb904ee32f41418cc104fa32ec010823f052e0c327dcc6530b5a18227d3c5ab1d5d38ae65f8fa71969073e6d28c11076a14242108e2b199a0ef46619181039e19e434187810ea213d484584ad07ee3d9a715ce2b2526018c65b820f1f6a32e2715c42117c9073e0c68189196232cc0e78281821e44820e7c0310a1210845a841cd80a21424210878f0eb6422c98e83f71ece12b434b41cb918a332c0e78509199e072c65d828100de108c012839124b20e4c1e28cc3182201449348e2b08c607342448cb11cba06347dc9180a4d3108c2188cc725964c742d0833724d14c9e0c18492a64b108c991c0af19914c8610580608e9b1d346618443249e331298fc43b07ee4a2698c8f6688874a241c9850f08860fdc35991c2a63b10c466392cb083a10ea944c3c5032210c414380b0982b029465a92dd0d23046402a80710306108428782770d221a6c60a8e0902be1d949448cb2a63312b427a50b58246017a420d0b50701) (q (ReplayFast.packedGroup 6 0x13740a2843706f5032689184dd2225001e0118007198a053c65980cb019a0324216842b084a107c6678ccb198e332426583f507da16ac30486510892448a064c0c919621f240598173199e054c0bb8cc91ca202a465a8c11022e44420bbc17703f232d20bbc007198a37e465c839b02e6333c0bb8ccb015632f411a80a51822497c2a580c919621f24029815317e6062c0a28cc0846b37e465c81f9196a02940558c11041632f20fcc173199e054c0648cb10f9202cc9714173800e33140648cb102e632f40578cc903f232d473682b283f34bf40b9c007198a37e465c8557019232c43e48feb02e605fc65a80a5015a30447988cc8837b40b45fe417782ee32e4064800709ce053c65980cd004243fc1004177819232c40de82b702ee33020dec007198a06f46678557019232c40c687c90166363c7f9417782ee32f40de84e7029e32cc0648cb10f9202cc65f83211bd60c4c65d91d500de06345128e08837b05dc65e8153037a2a0a0a9c14f1966008c0108152837b05dc65e80c9196206343e480b31c12045c1594177819232c40c687c9016605dc60880a5196a07e466781bd023238220dec02100de01c465d8cc7037a08be2d7824483f30324658818d000e33143e485571fd605ca0dec14f1966032465880b3059e0b8c66082b724621c9c1814177819232c40c68007198a053c65987c90046008410581730aae333c0bb815380de01c465d8cc70b5e09140a983f482ef032465887c9031a02cc72e8e0882e71d2c9368388829f03240a185ff000e498a082c3171815001e0b98c11020a152c00380c919621f240118df919720adc6608cbf029e05fc0c280ff196a32cc19180cb019a37ac0558cbb197a06f410581f71fc219e40bb8062829f032465880071bf232e465f82b7198205cc608814f020a152c02987c90046006c0fc8cbd06420c4c18686450c4a48ec117820f0412333465b85630ace182466780cd196601b434c873d0bae166c895422f8046006c0648cb1000e0adc66087c9020a152c0a78cbf03f232f4190830d247643d465d8deb22f507e60648cb1000e32fc15b8cc102e63044082854b0f9202cc10581f9064632d408b8d6b22e507e608281f90ade15cc0648cb1000e0adc66080230036008411741f98f92053c082854b02e6304410590f5197603246588007056e330466787cf03f201b418b908483f31f3c14a800f21d61bfa0b9c105071a05cc064802303f23d64233848e829f0324658814f18224c240a78c11019232c497080a903f233242108cca82e70324985414f819205cc72e814e845f45f41864173820a00840fe8cb9041e082c6668cbd0ace4c94667414f82e6025c082854b019232c43e480b300c640747aa9173197215b40a74173812e032465880b31d6104160648cb10166008c1c8817319920f0c6088e5d020a025c80e8fc705a50416011839102e633241e18c11019232c4082817f1ca232d20b9c02307220e4c0648cb10f9210c411a8ccb0612304472e822f012e05fc0c58185196a330465980ab197a05cc65d83e5077a330c8c086830ea210f41fb906f259510d60188fef087a331c1fb906e87cb30441c98bd917b6333494a82170d021a0c380875123420a44705843c845f008c0648309182239741c88393196202cc80e81051eaa108c33f8ccf045e46040318cb91986083c4408ccc8613008c1c88393019232c405980a5077e4c2465a8cc302fe143c80e86af014e1d4465e8443263908d601183910726032465880530f9206342108105182202949848cb51e6e1f1a082c02307220e4c0648cb10f9202cc082901d1c123d54001921c820b032472e4007800e33245488235197a008c18483910a9603243e48e5d020a3d5433f9291197215b466683b9252908d6991800780460c241c8854b019232c43e483e5199612cc6088435020a39741da8cbd0d5a3d5411a8fc30cfe32e402f800703f512ce052930703f110d606487c9020a1ab47aa8e5d1f860ed433f84fd086a32e21f2c02306120e442a58467019232c43e480b3031a10847f9806d1b1e32cc65c80cb0ae10c26064839306123d5433f84b318220f9465c8235197a0b4c6648e5d09fb460494a8cc30763496466642d387820eec72e8ccd0762330a117c021084608ba11ac021046a0b4a1f2c4b318220c247aa867f0d5a3f0c1f244b386121abc3a88393014a0f0c1df8cb51992330c287931d0e9a4b721f2c39301921f241f2820f199a0f041de8e5d262e33221f2c3e500c110d6105932107cb001c0fa4309819232c4184817f196a02946088105819232c40598e5d02090c260648cb101660422169c0c919621f240598023015e029c0558cc9182232d408b817f02023fd47aa806d000619fc659805f019603341c983b71ea6333211ad325045f392c66741cd8f8633020bbc3931ea6053e1dc8ccc819303146598309198a03240c48ca28193032465a8e51046a333c0558cbd084608bc0bb8cc11bf232e40628cb300da053c3e740c9846a333c73480c5196605f40a782d3198e08d4667822f1bf232e402a806d0f9202cc011802121321a647f3873d019243d42eb8cbb0b361aa20a7c309198a08d46678df919720314659806d018e1f24011854b0aa20e446668f6b07261c8c1e083c51996330c66481cd182103260628cb302fa01b43e48df91972) (ReplayFast.packedGroup 6 0x2bc66483b506f648120a2c679005202ac65a80af199200446088145041e08246668cb70246460429f8cc2828b00a40558cb5015e33240088c11076a048c03140298022304465e81f91972082c0a28cc5090212242428ccb02ee19e43ad92eb199a00a46648421076a4b9a014c0111822001c0568cb50246018c93f805d05a632dc014838f1f5105de65e81f9197209dc0088c1104160c241da83b9199239446668177196a0b4c36781230a9645ca184c145198a12146658011182232f40fc8cb906121b343af817725d233220bbc781028a33142428ccb197a07e465c8277002230441058051015a32d409181830a1607340d18cc7062e0c6466083130c8a13ec27b842f02ee12b46678da50bb23d920a2ccbd03f232e413b80111822082c1d286790e863f8456a83a9028a07dc00b83848753004400380b105a232fa1d2c011182232f40fc8cb90416001c086810f0d42018a0fcc007021a07e46628481091241fa0fcc10f197a004460881f90cf249fc90241f9821e32f40088c11000e1d0c65f82d10d3e3edc0589243196e331c108927f03f2152c1c39133085a330c6678c59074a16bc65d439d80620eac03042b582fe32d214ac007021e03fc82641458aae154c0a28cce84270e7c03041cba5de32d20dec209037200bc03081e10dae1a02008c1cb002233340548cc9037a33141ce841f0a960f0a0e5c1bd198a004466682031972029c05482b9197a332427e81ca837b06f42218cb704260f9465c42138022333415a8ccf014e32f40548cc9088632dc10980a5196a0ea43b187010f8633040de82771f9a0a541488cbb062e091c9728f7906260c341c882df0b91110e0de8011199a029c65e80a91992029465a80411f6a32e402a8277041a0ea42218cb102fe4b846d28069198e043c20e8f36875306f40088ccd015233240528cb507520e441c991a30f8e347a1d4c33b0686330c66383a916bd06f615a8ccf014e32f40088ccd0aee32e410680a91992029465a84431962143c0de42b58022333415a854b0aa232e42498fb5196d124e0088ccd056a153c66285511972152c1f2c54503fd0ad681282b5198a0044666839d085a0f0e0528cb516064b2215ac011199a001c15a80a7197a08341098cb9196e01040e1802706760d1c2a042b5856a32e44b981fc856b4c6c0528cb50786332c0c183e51982029c65e82b50f850f962178011199a029465a876725b90f0e3718011199a4c6c0528cb5014e32f415a87c30886330465885d1084633241e184b2856b015400386ff0df6408c5fc81f72172331c0db8cb70686010401341cb84ee107c1ce855308821d7c8029023056906f60de80a5196a05fc13b8055002233341d984931996468c25941bd814a32d40bf827700aa00446668093076604648b64011815233242218cb1037a333c0088cc5078a159c4438da5004a163c6638e4b1996305465c4011814e32f494580a91992029465a84431962107c0bf81190736072c0088a80837b029c65e928b015233240528cb5088632c40bf8053084606f466281191e6e4b220e5c11907360f920dec0a91992108c2e180a7197a4a2c0528cb5088632c40bf83c5039632e428d806f00e201b465d8cc7196636942a592f919823e2c0de451b878a110c658851b0966332a28dc0a91992108c2218cb100a6029c65e928b014a32d40bf869b0eca170c0e58cb90a1a10fc1fb851b2512331a28dc0a7197a02a46648443196202943488cb4839702a4664856d0396080227ec0a50a1e32d2221ccbf000e429a1f2c17f10810e2620f839520a907e67da8cb70d021c0433c9027000e0e2466083e519620b440fc818119690f9633c9027071233047da8cb70d021c040c581f983f207fc10292f5197639448338cb487133ed465b81ff040a06dc7fe8cba86f700bc85a8061196a084497e43098416001c80f8063021e043472e43039962062c59e42d387460ebc662872319850906294854682a70d1c2a34145828a33342b38cc50a9602a460880af197a02b48928cb9041609dc65a81230482018c92f868102a61c0414a8ccb062e0c646058cc0828b02a460880af197a333465f80ad224a32e41058cb50bc21914120812300c61a0438082d307820f1c6628cc30f8633040a28ccb02a6060c285874885a726b42cc888b058604e44cf897d01f6262c18c829d055a187476242b39d3a32ca120c3af0746330c6628235867622020fcc051040a3ed465d8cb700de09fc0178fe8839b060c75641798776330c01883c1199a0e4c21880af088e394465e91c300c232d42cd86790d021d3c3808179039905de2178ccf015e32f42138cc70776330c018839300c219fc3678679012e02b42238cb52386048c285859b0b5e068c65d8317063241f46604153885633141e0930e829f03246658cb51822045c07d81390a16223a064c0af196a304465e80c91972053c66083191822045c04c82411f6e333465b85691fa20814969414f996a30440648cb90caa054c0a79123198e109466281738aee23140ff414f8caa383c659814f059e0c520a9c0fb089205142bb8575198a109466392770921032608b80970132001c3d48cc10caa302c18a8317059e03247078cb3029e141c38181450d9e152c948414f812e44c425686eb0f55032632a800705c203246638425198a053c25f9130829f)))) (q (q (ReplayFast.packedGroup 6 0xb4e05f8156857316e484d8270856b009411f42b385660ad462b82091c3d0ad6108820718a90ace70a8c530416384a14ac04100d10a4611d827084fb183c79c422588ca0e3c2484215842a29c210bc1af0a31085681f8baa841f008c00f80ee83f707ec06d80dd122507ee4a880d914c107e64b480d914ed07de2da83f483eb474c28e91fa83df30f455241cf8b8247420e5c5c100ee098a0ddc25d215a0aaa0bcc5fd195505ce2e19228829f3d3490c414585f22952080c23b0b71032631e860d175900a6210818f0f1d004644488bd05f20bfc45f400f89aa3d92003c00f197200a465880071f6e32dc97992fe801f32fc0148011001e001c1418cc104ee32f4190801382720b12007c007015632f413a8cbb04f6333c13b8cb901320044608800f25da19e2007c0ab197a003c662800704ee32e49689204801f001c13a8cbb04f6333c13b8f271971001e01480111822001c00780131ca2108421181011996333c65c8303197e4ac4660400f828a32f40088c110416003c65c4013800e00440a280b10026331c65a80c9198a00a46588c1102e632e40dd86791fda3f840e5844b02f2053c66741cb9b4a152c96f87aa802700a465880110852109c00941bb996a05cc65c8029196200446088117028a02c465e80070192331402e81cb000a330c79f854b26224a420b9d205005232c40088c11022e051465e927f0cf21a04813870102e632ec83381bb198105ce34087010cf21d3c0a28cbd000e032466282051e4e152c667910f05221f0c18b824719820c4c88386450b36173a007c145197a001c0088c11001e2c320a2c0070192331404b80291962004460880af01564c946648cb5199e10840808117199632e465f92f11982435c15b82b9199a159c2f08139026a143c4594101819233142108423199605cc66740c9805232c4008841f085a10ac6648e510027333c0648cca801f070c0088c1103fe003c65e8217199a427c2b493051989003e05793251992333c20f85771989001e0098cb9000e00a465880111822080c7db8cb70422085465e8ccd015e02ac2b68cc9196a39b46624007801e00a465880111822001c08781171c55001e0148cb1039e0ad40e781fb0cf2409c0148cb1030a32cc0078013197204040a28cbd0022304400381ef197606ec90241ef9d3a06a46f541bb83763ff20e7c00f002632e40808011182201440e78fe88203001c037807100da32ec6638cb305c613140ae4013801e00a465880111822001c00981f9196e06e410786790cfe409c3678cbf044a07bc65e8ffd1976040418b8323196a05fc80d87cb02be01b41594101802230440fc8cb70372003c009820f0cf23f840fa8225204e07bc65e8ffd197607dc0148cb1020237ac73e8185196508960148cb103f232dc0dc8013041e19e47f081f5197e003c0088c1100a2045c14a8cb50f1e0c8c080420f83f232dc0088c11005e004c0148e5d00b907e601480111822397400981ef197a083c18b90af00260044608805d03f6000c0fc420f83de32f4009800f005232c40088c11020207e40c6817f199632d472881fb0d061d441078cc51e62302c667420f805232c40bf8cb51ca2063466581851966004c0088c11000e11f41078225086a330a112c04f0676009c2418f4a841f00a4658817f196a394400883b5182107ee0148cb102fe32d47288011217630420fcc1ef197a00a46588011152a30420f7c013001e32fc1908101028b00a465880ab196a05fc0088c1100a243da009c00f005232c40088c1100a2082c65e8cbf015e02ac1908cc9196a045c0bf81010f1e19e400980051c110406037806d2149004e0088be91821003e0148cb1002230440288cc10316003c65e80af0156332465a8117002632e415b90d7041e08946668101196d004e0078cbd198200446088fb7196e00bc0148cb1015632d408b80af1992062c028927119764b5c80f8be8801f0044608800f0422082c0f78cb7038632e2007c011182201440148cb11982062c007900720463fdc0a28cb9056e07cc009906a828b00446088145039f00bc9024145805232c4660818b00223044028800f0f1e19e40e58cc3000e3fa49778cb51ca23edc0a28cb68397004460880310395003e66080291962001c03780710006003c65d8cc7039e32dc0e29261198607bc0e586791fc207cc7db8cb883e70adc0fa41ef802230441059302839700446088007073a017472881ca839f00a46588cc100223044108930119720adc3fb414580223044108806125a233141db83b0820304043c790071fea19e481180050026460402f81fb19860e7c2a58723198904060578cc9005232c40088c11001a040429f8f55198619fc8c040298022304401480ab196a048c0a241cd84ce0a620bbc50d09f505160a28cb9040618a40bb4145805202ac65a81f9198a12146658183015e3324210850f002230441da8f0f028a01440e681ef071a26ac54f8845039d07be4e68ac710c6073e0f6878e839b00a40558cb5015e33240fc8cc50a1e12147878ccb028a004460880510a96073c66381cd03de07cc4c641f9828a1d0c01480ab015e33240088c11000e0e7c20f8eb324860e1c6678cc70a961eb465d827d0d2a0e0c05d4177828a1d0c01480af1992004460882030a9641fc2408cc525ee41da0a2c011182200a40a28cb90cf2) (ReplayFast.packedGroup 6 0x29409d4e698a562382730c6a90ae92a4626b8581257d022600d8089152109962e082649cbb11942984e5183ae47ba725d23b25850e1e17f911709d6051c1c34ae18442075c3ea4aa788a21dbc81849ad87d616ca326c4eb0c99267606f8fac86132674544899d06122b824cec9ad05e626745534e2ba05e12ea606c6271819343e2ee86588cbf18942ec865e9a1b38ac68783fb07f23432687cee30806343a715cd111dda0ffc7724e1fa13a09aa21bc43702ae0a9c91c4e158b8627aa709c5350b91383e23e92829c1714bc7974df9818e04326f2c07302f515ee2bd8f670ae5377e0a3807702d936a649f849909ba2d6a6d3c605181616d26d1c23b240204026adc08d2012011c1204d1f8c722d9c68f863b16c5347e6ad85031ab6347c69a84630c4e44bc32d8da507220d1c4d04da1860e1822077c2a701dd363e2ec92149ad7140469a4d5b8c7a2d5a0b9c22102e534d62ec902c9a63140c8a942618442098268fc63f15e13406281848e99cf18f479a4ce385c60562142c2852289319e2de8fc485f731cc6338207190107b615181ed05f60af266dc0d91f5930ae6b18c2b0412356a66cc121023634c2667c41f0701333625683ec99970bcc7308f1c999318f433649cd853a2732663c5bd1ff133162df8ff899870bcc18e4cc1a1da31ea65fc5d9234d32f611e82ec997718241729282931f185430b898e8aff1814300860720fe15fa65cd2830b7132de1b385408753075c1d445f98be20ab42f985f9231d32d62cb8630996748bc8be4cb1818611dc3484ca39b960b02650c62719333cf424841c38a5a070c2a147498e921cf262ac3fb0f490f7662a83dc98af315c0b281631aad315e003816119e93156673816702c2336261ecd1302ce38ea617cbc3233e2e4a611c077000d30560bd80e502b91cee0f98fb7077e0cec86e83908713195c18a4335880600dc1ca833507121cec1af4c1182fe062c7204bfd80d601c46714bf38c12131e26383488bab2cb46d3842304f617525f4c28d14652f6e20e83fb0876410403e4bd985fe2ba25d6c6eb08f52db60af911288d71824234c46b08d2009a5afc5270a812cf64b285bd12912cb62118440963744b48368546961b06bc0584b038a6e08e42da4af38236410a0c2caf3030a05fc0c58de495e72bcc0be81871b512bce6d18da095ab08ec137456d8c1e037c87d41f3a5b615b401281fe820f062c15b810703e524b60368f5a91130b8459647a991121ea44964acf8a6a14dc3754aa581ce05ea54dc1fb1106037c4524a95884641e2540ca8102f52a460bd84d702b90176016811d00b92a0e14c8ebe9503135c7de4a7180de09d48034a698be20ab2531c58f17a928de11d9228945f075c3844a25a26a0d9c2cc44b389660c723e0c7c11e06379a38cc2f30e321f02500c2f31589273630b8fac938f182c87149ad933a2bca4cfc6150b1218b24c5c0df157525f62c990dc92e72e742de8b6e92ab166489a4941869e090249cc51d13d51f761b382408e930bcc15186170e261cc43db8fa5057a0afc18e831b0e92438239ec61705e60a8c76482ad0e0a1c3c3838711202e1efc398914b24f63e9418e831b04ee3e8c05c81190e7a40722f7c77f0efa1c843ee85ee925330bc08d8d34924b255424e8940924716f452d49198686369444392a4922b008c00f80f691eb08547d648e18722436a462c2c91a7d22fe5a289c6917b0f046ef4359828e0d648184845908a1b32453cf8724f5223e51b891701be29fa444c7a9124921167fb903c8f531ea4422893891033dd4836484585fe2462420c3fb083a1f423e7c14701b244fc0b447cd89ce31da06dc7cd122a036c06c8a628f9b238444280df114d1f2e1798ace8ec70bd43b145ef8bde404a3e4c463091d07e60fc88f08f871c6c16e47c185e649ea3d4c2f505e6248a3d0c19915351e4606f8ed084bf128412f47679786126c5d1476385f22a123a9cafd0e9f24a406f8a488e9b151c1de85428e97457c360474984ee1cf680086ac84ff0a0c13f8e768e5323d459a47279786453c4b4470382c22a6a37fc7a114851bee300860726191bbe17f87988dd703a407680268dc705f496041f3850607ca114c5bf04511b7e03790648db7082c75446d7884a308a1f1c3f907c5085e22582168d53049c7b1457d8a5e15f2350c1271f951a7e015806082e305c4169469d8c72473234dc39522351a661a191f68be318342f846958c16183c534469180963ea2331c24b251d19462d78f6e8bff17fc1d1839b072e326a2ffc5ff075e0e9c65045ff9e120ed464c45d78e2a0af22e8c5670bb9173e30e91bc892b03ec24a436b81da0dac23d45ab8a4e348a2d0cbb9028e25aa2c7cbcb0b8a2f3a2bcc20719b515d6314849084cb01dc79582648ae717643584571818e0aa22b4c5c10db9154e2f085b28aa301bc815454f97de44b22a2d2bd05a9146e24880bd155913f611e81d489f70a7c15741179c4236d408b8c6889ef187c6d644b39f420af2249c6170887182c81b443d86160e9221ac63f05461eba213c79113d50fd620f843c87cb3d2416343c3883e39b21dbc17f033d0ec632a84dd24210eae08f866887530d9c2a443a586560e7e0558328870f1f5c38d8777145e0b621c2c073049634021c1c6250cb50dee186865a86130bcc17f8b1a860708ec95a87b32375)) (q (ReplayFast.packedGroup 6 0x3b9a01ec445081200f42708ea8888b116401e8f79088911663a48459233a00f42708409080d111630586430e1e10243a4803d09c211648ce85270b0a269c1139219164e11142bfc4991451116601e84e108123afa218cec513b5102626e803c849326e42c48b7e83d33b244bb40d59576128445c403d81aa00f479741df8a0204d41918518807b07a426c80d5122600f42048a60807b1d2406a919d007a161452d81df164e29ec510857f013a278488380a71f6e483478480771a0633dc1248d068813128445240d583d2136406a81e91e6e31644ad91ff0e1e102426d8f2a881307a430584090c850f2606f8be71a7503560f487490a4e4674305858501aa0a74204844508620f2447f8b270c8624343879218888b182c4b986430e1e475c0eb854288630f2469d440989a2282a1e4d19d164e483a06ac749233a182c2c28abb123e2b5c557863b0b7a35c406a43a9956a126425388b083d300f43a483c906d207a43a48585079e0e3479741e98792137c3a483c906d20ea47958585081207a43ab440992b60ea61d483c9844e1d2467683c91d7d101e4b98499177e16f45bd43c9943600f43a4860b0b0a28841a789a7164e15fc9078a0b0dd234f43b681dd1c5900f61e48f2f007a239421887490b0a0da426984df1416182c90787570dd227bc48f8aaf15ae2b143ac8077218d0f2601e83a98e9216142938caa83d3134c505403d8e9200f422282270e9200f422288e50e92161467483a91a7903562b68f77239100f63a4844b19d2089c472920f080e10c43a4860b0b0a1f1469e871103ae07a47548617053a3acc93592a7053a483c321870f0dd21d648ff80d516de28645ce885100ee076c80c8cc508120cdc1ef8459007907a630587c50e2210c43128523069e0eec1e48f8b2186185c14e81e91436093c16080d1015a3e72674c63b19d1101e20384df0e9237842034d3d9a7a33a2756c49912bd34f63058d3d0c861c3c8eb8ea89a7b4954554c499243d1d5e3058aa8880f101c2698ad911ca483c218860b1a7a278452d89131e121d5a69ecf0f0e920da430585851abe15240688d3c9553190c14e870f1e3e0aaa203c74911ca3ab4787920f0862182c37487591ec6101c4f08a5b122601dc20484d11e11101e907860b1e1e190c38786e90eb21f14388850715520e4c14e824f23ae49ac0fd8f8712a225244b28471080e0f7c26889569f0f47fc06a8a1910a22dbc25581db203201dc378803d08113d8e3ac920f086227bc48f8aaf15ae01dc20483df09a22b12756cea91d5a089a768c49914d53ab69538f0f241e182c321870f23fe286490c89a69d532b2c725c499157538b648691c9143123963a4844b11c9316647f858912c5256e62c899091cb23943a4862b0b0a2c9c75f895b05963aa25afc0a304dd2cee057832c91cb2d7c26c862b16be1d242c28b45232a256c1008b3b059206d447280af1c4238b41068893094e27426f0c44519db467475f4ce9973a12645df4b5f96be112c3a44b5f8c560b1c2c280af168a07f43a48585134e162445583c916be3aca658c5dd1db1089e1138a6a98b316245684b27968a07f453d4af9828202f409f4aef853a2a124f2d1ff1595278e4f189e495cf33b45738ce91bc12ad645984a115692b4e2288fc0956f470c62c83d295432b1c24c8ab6940f2c9c1798af88aff16141c684630afe47045038fd894f718a48014a07821614c23a4c7490b0d23060858e688e932bbc26c8a070c562b4c1638ed115de149c8b38585168a40a4013854303ae117c2a08f87048e392c53d8aa10c4a490458c8cb10c12475c063870702761d244604e4b8a4e459c7254ad395de281c2c285272052459c26c8e4b15de281c2938585168a40a48b3845f004e2a8431286090df6031c3128585091e2b4c32a8297065a2d2604f826e954349042c285270a86075c5778f871da2347c3058a7b23ae1c3c3218ead0b0a281c293854303ae49048eb87051e423b4430b8aef22ce2d14814802708be2a8446082ff0c96170c5694aa18c52134c085880494f7347c5508a3b153229ec2de8fd4940f281c7688f631a3e182c321870f1692075c8eb8a529693161486e4a079da22a8a501cb49140616f45034b498b7e17045a44ed195de13647684f8b93de2abc80c891e9f1340fc55445a18b422c4a7c3c5271e4d3b4625191709b5312a425188e695a718a483f8ad295df2bbc5a7924115de2d8c5518da9053a347c69d919f0b7a136c5a54aef8b1a3b42460caef094e23027bcc4d714153dde0eb834f0a453dae57283749ecb03cc0034f6396c616fc5044f5b8e0a1c447bb4f5586c6150279bc9c10b122e6279ac29703660cb2798c92314e52396437858911c93cbe91f8982967726942c48b3a9e572f242c4925c97932f242de8b7e9e4f0dbc2a04f1f83ae1522787c6390c762f4250dd2a914362e4a784ca5b14e60f7c5334ee5a11a192a771c9af1da312744e04ec98b1228b2762c58917993afe4d385891d672eec24c8b98934f269c4e04eb19e3e25da4d3c49913a1161e2c389af0b122d822c3c58d0b0e274a4bdc9a712f53ab65e885bd170d30be2518c2e9d5302bc7c44e9f84ce026a73ec0df1d3d256e1b48e7c827b030c09e48e592b606540cc88e49d3f24142e0893a9cfb161481485410c0614b45d64e6d8c0a3f3c2a1413b827a) (q (ReplayFast.packedGroup 6 0x18ec30585bd0dd21d6425188271539227e31d80d119da223622189c70c2a28fc52084a3164e28ea203c63b151e2a2c51c84a30b7a271c54480d11abd097e0cc91e88117022c539803d255e097c0ee8617053a3eb4203888d11fa037c4df488d89b2223212fc08b14e60a7401e861704be3eb4203888d1216037c44f488d911a022c12f8a730c2e00f431687b70e0e1efc39b87b50e221c6c45889fd2432268a446c08b04be29cc30b803d0c5a1ee414e8fad01a21edc38391d703ae039446a88ed111a48642e082571266137c47e91ff20722e42499c03d141a40e44a3488d944e126450b84df111a128c50148ed8116097c5398617007a18b43db870701ca124c47692191266250c045825f14e6185c01e862d0f6e1c1c24988ed243223f24a1d1ff137d24ce30b808b007a18b43db870714e6097c24988ed243218f426989c891db289c507849909a6285a46ac60b13fa2ccc24c8b2909be2c8466484d3165d227e26c8a1684bf097c203808b0c2e00f4539829d09be46247d6474f88c6189c680425f8c2e00f431687b70e0e022c539825f0e9e227c8ff89730c2e00f431687b70e0e29cc8ff849309a22e2a3a7c4d904bf022c44f8bbf0c2e1d3c01e862d0f6e022c53992af03ae1c1c7f180d104be18ac81c828704e6231e04e809f16b9227e045840712c922361b485470c0611ea3a7c74f080e022c4998617007a29cc14e8fad01be1364594474f81162ccc30b803d14e60a7424c8fad165203446af84a3162d101e27184dd01162efc203849909c225ca203c407007a124c26b8ba8880f138430b803d0932110c26b8b8a8117101c26d840701161d3c04586170c7600f455484428e9f137c30b803d0c764954221408b807a2234203889f09b6137c04588c7044e185c31687bf0e6e1edc38d8707255e3f8c0eb91cb0e9d231e30b862d0f7e1cdc463895111aa2bf2045c08b09be05ae11386170c5a1edc38391ff1d59022e26f86170c5a1efc39b87b70d7e2e4c4a88a6103324abc7cf903903ae0bc4143827300e6022c0b5814305d248f430283630a8d23560cc8cc2918f185c31687bf0e6e1edc38d8a5f15f6228c957488d880e00f426f889f0c2e18b43db87071119227e271840688df14742e289ea880f185c01e862d0f6e1c1c203863b08de136424985bd113e248a44ec49d14a521f614e899c88df1374203c63b080e00f49078492880f18ec01e846f080e124a237c03d0c76124c2de8b7b0c7621f401e86170c5a1edc383846f092616f431584a3113a293449d92af2072066416389a903ae0a1c683809f04e522766af80d11fc6248a43ec617007a21f2237c4e10c76185c01e862d0f6e1ed438388c711aa127444e8b4714b22c9c7f18b7708de33a246ac617007a18b43dc860b12ea2daa463c03d09c2185c31687b70c76182c24c89730db922de28e8e14916b18ec456c9730925228e0eb91ca913f25cc8ff8948913b18ec4cc48998c5616622dfc5bf13c1225e4918442912b02740538272911b24d452591ff165521f631d8b23088521e6152823710e30b4c17642c9a022151a12fc25f059222dc25084a71572136456442c984be23b412f803d0942129c16488711652253c5c8819519260bc417c8135174121c616484a704be136430b803d0c5a1edc3838cc512b90b262508e1704bf097c06a825f059218ec01e84df115e16f42218615116a13646d488ad06d21112164c25f01aa129c254825f007a136426f863b153e2aac1b485bd088a110c30a8ac684bf18ec01e8617059221e44a1825f0c5a1edc43885bf19dd21c630b803d0c5a1edc3838871113247fc44a487b8c2e18ec2214879859218ec01e894d09be124c2df85bd112d21de22c88d08593097c01e89430592136445286170c5a1edc383829d255e3f8c0eb887723fe237a43bc62b10ee21ec4be846f169a21fa164c9430c56097c30b803d0c5a1edc38382c910fa237c8ff88a28593185c31687b7036a18ac164863b113a137c24985bd10f2227c46a92af033240e444681d71a0d227644e8c7109be231a4a1c25f0c2e18ec01e84a1128a253431687b70e0e136c24985bd12863f9452b494d89b2251625384a104be185c01e8945129a2e2452f4945894e097c30b863b007a18b43db870709be124c2de8a591fca25125c4c29d19b5097e01e825f09c618ec67b849291432284451c499114526662de849284bf185c01e862d0f72138426e84a70942182c271825f12eb16f466484d7171122c68eb803d12ea34f490c88b092eb25d466589989c2f13845ce4de18a4e4b0a6b8c85f18061fca69ec61723ae19cc103914a964f164c5934cef99de237a683ce17050e081c13592711c412a6e1058eba83f72a6c0fd88de964716f45914cf78b7a2362676c5bd155d27a62df85bd13d133a628e89f6998b3f945394cab8a4e39a2638c60f257105de210817694f7164c53d41798b2e05e2617c52b1ea92ff60368bfc8df70b7c37d4be785c64a8a5b7c60f1d6d15e613b8578956b18ec6384a9580a23fa20fac5c503e9288613d8a948d1b00dc3464385850e0e12129c18304a505de0c1817693ef183c8ef44e9883e13a20d0c1830341239631f8fd48d33188c34c48b185e627da23bc609068211dc8a0475780d643ba3a4c62b185d116624e84a911bd11161c6862908b6146c6aa4409814a) (ReplayFast.packedGroup 6 0x39ac7408c83165e06e401781e10daa1a243d28d0b01463b6c1da81bc86c7090489a8367112a0d8c294916906de135431384db1652009c06185990ae6105413980ab16aa052219fc23b057100460788247011644d412085290c564acc19f830f07ba0b1c4a383e912fa0ef41e383cb104e387c513823909321284808819b0022042c24684ff137d0fa616392b3061e091c7b888811eea0c2415485990c521ec430480430092118c597815b1af2342c6fe8c8302ca048471943dd81e2022c12091350a5218ac8b383651c3e08e4013836909a6116c2cc8a391bc2031c2ba433f811603c495987cb0116090489a833f077a03c42948a3f047240441bac46706e10cfe04580f125661f2c19f808a86e3189c5c791b4867f44d431585830b3103c60458241226a14a44aa80f1067e0d8c1b883e9188e15941ba846319710dd6294923b0d5a11aa19fc08b12aa44d44a380f1067e0a6431582c70b2609041a7899508ea3dc47ba83dd15d6010c1ba8469126e0cec2e191ab09a2139c5c18b5287bb2a341ee85e912e111d626980f0867f4a7c31284630a062bec32f82df15e903c64aa808b226a0a644a3862b058e164c120852901e216ac1b18371067e3b8c189876908ea0c22492c62922f91da67358e81040e3aea23ac6290d5a45f219fc08b01e225542d591350b26176476c840681e3255404591350532251c31582c70b2609042948995147232fc3b48aeb0086423c0788407226a33cc2b282410a520cfc23a8cb8867f09041b291350a5248ec356845f0ac103c6045913512aa09042c989470c560b1c14c89950a5228e465f876915d6423c67985650b86026c054804321f240240d7851909ce0cfc5c18cbb0922136407889248ed32a348ad89da8d5b0a9435643dd8c5618b43db87070ed225b48ad83dd093a2712492c9f3124925c68ad897a92db25c44b6849d1cfa45324b6c97f0b8225b24b8c9710b8226d24aaca8b01160904599898f12a92cde5a584a316f52cce1b384db080d263e0458241201244d44ca862b07260f2c163894705322ccc546898f088630045f88be117ee2f5c12a81bc92ab18ac4aa808a9517022c89a82410c562a2a16ecc0505ba0a8c5214a398ace3d9c6794877848a387a413cc831d0239ac41381bc861328e4184445990ee11642508b4e8d5b44d44a384fc8ba7174c35649958b0a44d401e497b932a25ec2494b33a26a09041e5829915d52cbe6998e6a95c72b8c4fc4b2984720ae2580cb0113b1238e47183df11b52c8e2b98598964311848cd848e9293252464b497980ee28ca480c901137601dc4bc4b179cb631bc1038c7c9613027404f813896032fa45a04afb8a5e17642be8f51234d2bd6941929e95c7170457a45838a5e18942ec8ae30ae63d9c2c14ae79192110a571c5d9158349c49524ab985ba2ffc554c22115430f6404d4a9f93de17045574a898c4a17645448572944b2894120471983321c6254ec19909652a66100894703852a364bb85c113712a2e1b48598951312f432b43cf879e02a41e94a7f8b0a1acc01e4a7d92c228ca2fdc5d9061a17ea52cc6250a5e34d45f9857290e308ec4384a5788c646d2526c3710a8d290673f85b8947f44dc19e809a935b337c6a680068b6f0c3468745358b6a16dc29a83ec92c317045c24213805e084a49bc307135a009a464c6150c2e2a823e5c5030e53189c1bd419b8e521f2a0cac1951192066c4b048c99192065449b48e98fbe3a62173c31305cd22164748884947b28f417f82f915c528f653e82f5151528ee232915887cf2e948c18b9c856b14d415a83e68f972c243e58b388baf186c32585d70fb10f5631c83d49473234c24e8a2796022a3417a82f914fd06560cb8195166d285e31f8b1291d323a40cc88c8941f18f431f8b0487cf0f9c2dc4a0d8a0a12323b3c76711e1280e16a849093fb3cf43ca48d787ce026a457c8af03e2235a4f4c9e9075e0ed476549e999020e9c63d498980ee2622104c2091825277e19d8f58929f253c1dc83ad0766326a3d8c52f0f6127261d78c1290ff07c443f499d99c2304c1cc8cdf000e26740b18d408f631ec472e8026937f423c2a949b3a1a636341cc8d909353434461b49a3a59639d46c5499d9aa20e646a949998a5e4b0a4bacc27040e30a24a7c94f075e0e9c656494f993a0ed4786494d93a210e44dc43dd9362456c4d9420987ba08245734949988a0adc63a48d991b2239a4a3d271224a48a23a4c74916c5236621c88d8928b046c6da494398de0e5c6364933926631cc1d78e9692670ed41d38c6c91db17842da48d5875e0e8c77048b1916231cc1cd8c6e91630e8c1da8e9a913f099c7b745ed96b617b449f488d875e0e8c33e82111ce5209e7748c8b0736321a3acc5911e8d1d268c28b668e0710e45c245ed95e22d9c551838716ad101e8cf8749169d097e1088a94839f398c38190308117022c56b808b039e00f426d863b19da3e2422141cf81162b2c0458e4b09be073c0458ea8839f00f404584e10c761d644f484430bda101c12f80d109a6357c6aa834f039e2a642518aaa839f18ec3058827123627b456083df039d097e30586e90d8a271c51f8a3d121e097c4ef4759807a022c270889f0eb22aac2518d5f15311d66269863b0c1616f43748443111a1d642f68d5f1aaa0d3c413891b15820f7c8f58532904f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa167408c831dae0a1476f4b4d88fa3d4a5a3c03d0c26110a59ccd1b0c0a040259bce7f01352cce1b48240965f14a48ce85529653116c1b2837319652c6e26a8529146e08ec8b488d7249a48ec68d88b508c22d6258bc1d711c92c367db8a7a91770ea445d4afb88fe121c7a54af5890611f47a5488b8186393a09fc13f03de222a1fac41d07f2422a1cac39507e910ae1708e0c802b3fb43a1842b002a442a577cd2d15de045408f8c3895df34b47df8c24959328641468b2a930f261c6e08dc519a20d746df4987823238d46758e2f06ba38c2467c8cf130d2b1e648839b19292afe1868f8c94cb2234532839718f524260f8890890ff21fc43949299252048408a8c3e956b41c41f64a8b88be11ea532cb171ccd15261b7854894bf137c0084a599d0a10ac7454a1f8bba47524f6cc571bda315c75e8d4693cf26b41cb8ce0864b0c945a449c78a5a078c2a3497f9e9625fa3bdc51d0ef5271629488ec92f7147455a45ef85ea13ac4bd81470bdd26d67be816e9367021c05849a9828e478227dc9a909f6075c139826b00e608840b78c4f057526a6382870d202e1b1415d816f044201cc137498f936626a2381cbc30e062d924bfceb51c3d228611b925286570c5419544a7914212842538a5e92cb2594616497b828e2de24b8d29f24e215f24b6c087052121ee14d81d710f5259611e924c92ab0c2c356438d8a5e176494f838d24e2469a49bc7391b71230611d8df6916b08ec17348ad8046055a44ec4d31395225e14f8aee89fb0a9427e487d8a02085a43dcc071f564472413c4ad1ecd17ee6c785fa8f97134c53344fd8a6e13f20bcc17919691dbe3228ee48ed3183c83047178a4e2302379c2df1b4d1b569868e1e8d5b08ec66e91be8be30b2c2f6c1ad065907ae0f586f28b430fb408045838c2e2afa24ac4e7092915fe18a832c8a47290c17f8a488927296c539860b257111d61968faf065111ae2258067161911a695e9070877b17045b9437588b62eb21b1ce5b162e318a1aac62d2066492219fc0df167907d60618b1a81e3170451a401180221384078416b99da2b5a078c0f102d63aa20dec36d06c230b20b9c529147232fa078c0f102e607d430b8995141649742214173932a185c3158011037a1ecc0fa8529048218b4594913501e205cc2c1833f0b3106f60fa89950c2e18b43dc80f10c162a340de41738f6e1c6c0b941bd9992272a0b9c9db13361c5c0b982d681e3004427081bd03ea282c00880f1053a265426e840712fa22b424c8bbf17562e545dd41bd83ea06f4008862b226a09042948b2909ba44041638a1b080e40441e5810b18390cfe80883bd06e90ae62de8bd083eb135c00841bd802213740788617132a11a42bf8a1882d7137400840f180222f0400884dd1da103564f085c114b500460de8011132a03c40b58abb15ae33b424c915b15962b7455d849d01aa0d8c551416b837a03c44ca816b116a2e720b5c61701e226540b5862d0f6e1c1c59e91ff1e6105ae0de82b9067e0ae44c180f114e605ac30b8011132a13444be8f0914de07c40fa8a7909420d8c45242b981e20ae44ca835487bb06c428c437188a20b7215cc2b912c90d8e0d8844b22c105ae0de899502d50d5630b887c8613140c42942b9932a21ea078c2b9132a09040de8a43157644d4078859315a2185448f80df069e0c241aa92b3153d0c264e385f124110b7606f876f23fd0ae630b8241226a03c41de8529037a265431687b70e0e1c6c15c8227053a0d8c91083712566387c1aa8753044208e416b901105ba47fc1ba896a85bb0dd45d242b9932a185c31687b70e361c1c89a824101e20f2c0de801105720a741b1922106e24acc70f8355044203440fd875303620aec09c82f1052e3da215cc9950c2e18b43db871b226a03c42c9894714de260c48981f105724acc70f84d114920884533814705b90ae652d89131ab627842e0807717ba110a078c0f1037a2a8c24e8aba81e306f420389950c2e18b43db871b0c5644d42cc8241037a3dd47b8852906120f7495984d105520ae452c822106aa03c43a943dd8612265430b862d0f6e1c1c0de836324320dc650c91ff12190d8e4e091ff11fd0c2619f81bd86120da41b1824109b226541b881bd094e151c301852b0a5a2eb445c43718c2e0c241b489950c5a1edc38383710c2e0da42698241132a29cc532889686e3151c30191e486c7164c29141bd8c162aac2358ac9037a18b2184c4d90612136459b899506c6387c1ee84d906e211d42518d1f092511d64ca86170c5a1edc315847486e3265430b862d0f6e0d8c31590d906e6387c1b283dd09b216f423a84a309a62d8c2949135047208ec22d8599004e17b451c837088eb1c6c6388221177e44d411d8599160e0b5c15d8bc505e20fa62ec843287bb13640f041bd8b7a06f21b1c4d9132a0d8c2518aa30946347c30586170c5a1edc5048569166d0d8e26c8363132a078456586170c5a1edc383921907ba0fa2235c6150c2e2b1a234ceb924310fa61f484a31a3e124c4f343e993da124c31e84d3143d0f7654f921914510d8e26c89d1094626ba1aacfad21ca0a7c542433f913a2982184cacb09462a8a0f0ca6b0946294a0dec3550f6d03c616b85a105b90046315808b0a52090489a80f1048e00441fb836f06ce0b1c4a3889506c6135419f830f0612) (ReplayFast.packedGroup 6 0x2adc903859b1cee09d4331824b250a057c0b18233062e21bc6fa82cf15f205521ddc0a918d2028c67d80af1d0e4244742801907820eec45590d51d0510b6710813f135612142858e8a87ff02a463480ad02463882147c4ff1d0602bc73d827b015231a402880a319f600ac03580ad1c420ebc85a8679051e3a2c21781830f1d0a3e05780a9014633ec0568e2109fe3a0c634802b075e42d4147867f0d9e19ec7dd901f0246014473d83ff1bea058c0be868d0cc601ec03c819d21063a1c73b83f7048e0c6421684c71cfe3dbc7408e8505be16c41a188bd1ea615021ffc67b1f7619e427f8e83015e39ec13d80a918d201440518cfb005601ac0568e210ac64b643c78e8102fe36d40628a0907fe3a1c26592351f7a057c33182e31ced282603e807b0496057c74e8e768ac702bc05480a319f602b471084ff1d060a3c33d8fbb085a10a47428e87068641bc39684cb07ee112422391030a0a36947ac8d6508fa15f42b189b581861a42147c6810e0219ec7dd901f1cf609ec634805115d63964884866f1fae09546b283ff02be058c1478e871bea064c05f9083222610bc74544ff815e39ec13d80a918d201440518cfb005601ac0568e2109fe3a1421683a3216a19e433d86810e861e3c7dd8701030605f40bf8e8b1bea36d44d78e591fae09540c98aeb051d26be06280a9015a02ec062848708fe0e041998690927f440c6b244ff87760cec7ac80af1cf609ec0548c69014633ec015806b015a3884091893f090a36d44d784291d0e103c79d84ff089926be0bf833b152a444457580b315ea37fa49fc0a918d202b47108123015e39ec13d8051014633ec0358e8b0a1610bc0c190950d2e057c0b184ad164237d208ece2118d2045c08e88d79f9635920e1c1c303f923463ad86aa9183271c5a285971ee122d60eb89949147458c53b4849a28e1c147c2901717fe2aa4602476988a2037c3b445f98c1a17e232ed1971b46337432e85e0857b08ec4e241eb857a0b5c27781ea8c9b186c17f864c908f03647f2819713691f7e2e0860f0cd91d261108aa1097519d628c90e90cea3d0430f872b8916123423382d08d33187430c8ade8abf157c5634675910e04ac311802308ca0b44247464989960fb22afc3b507463bfa0f6c1631a2503c60788b86803307b449f84dd00322d942038495974207b60f68a5286e3190c8f8844283db00645b283710022075c0f692af154507b60f6801916ca0dc400881d71696182c68f8585007a2a8c8eb90291ef612545ad866d0b8228245b58dd7256a134c578857b16ae0e1c5b3449589b207b600c8b65169e12645ad84950b0a00f455186b3069e13440f6449580322d941b8801103ae037c158870f0f7e12645ad903316ce40fc316437180322d9426f8b4f0932136c5ad43059f2a40c20f6c37116ad046e29491690476235c91d88c1116903fe30d82bd1d9e1e6200cc12b0bd62d8455189af03e2046c504801916ce07b40eb81e503c603fc3828711171e2bc418285c3146e1d22182caa300322d9c30d8a53053a1c1438882bd05e23c8408d8a090c4617ac5b08d1f092a19245b184e70a52368c34c917c81ff0c144688aa314a63f948d8893f01ba03fa0f6c3050bd62d8455189af03e2234408d8a090c46294c00c8b671a3e19d45b1874903da125628e861b053a1c2c38287871e421c444fb855f23e60b042278377092919d633a87050e222e3c9598af08ceb3f945d4893f0f662bc2182c11b141217ac5b08a5315460a7400c8b67058626bc58c8bd30e2619d438a87070e361f7c39982ab235a075c2e18749239628dc578411b9546294c00c8b670236234416189af16320a3410cc1dd1811046e5298aa303da1c2c37386230bd62d8400c8b670c3626bc0ee80fd16c22a8c4d781f10c62161408d821a83db3f9450a893f01ff13845a740fd853a07c465192188033294c00c8f4880b70c2c33840198c3e07b457888a316320c2c32c85c3087a0b0c46889af1546191442488470b0a16445b080190ce2282200cc1f10c3a0a7490c81dd25421c2c382851f0a421b9c388821904360b0415e828900b603fc07e83050e560062451caa31146282487485850b222d844d789eb83e21092451c31711460f9431948a383da2bc44518b4f15460a74307861f0b0a16445b089af13d647fc49f84e309ae1ecc5a58b5716c6114466349eb8c3a07c438587050f0e1c4415e82f10cb22e442e1893916c5228e551829d03da2bc430f90e9135e16142c88b6103e218742128a0909c224fc33884d905e22a745ad46719722343a212d219051a40d20f6caa321d216445b08585135e294c30f81ed11a23e0458c8de705e61c4c38a8a870e0e1c6c3998a0905fb228c31041ed8c3a07c4424884717521c2c38287871f0a1c442e781ed05e20bf432c865b0b86139c281855d13d62d5c2fa84b5248610943384ba9942a2d3c81880d91743138449f4b9581b2065c7d84b918f661ab25c7c2ff0b9d08a6146822897173744796422983ba08a48568c789713288c14689ca96ef305c60d82071831073e39b870f0e42073a5b5c1e503c6009a45dc5710c110ea645d83a9157a126c56642efa4760bba2b8c1c70ae12d763048f4b019649822bcc0bd06821a420dcc1b90af2081c9554b5989221234231850496ab44840bd4b53879643e2121c0e50485)) (q (ReplayFast.packedGroup 6 0xac00b8e8707f60f045ed82892151005e0528c69005602ac73d805d00f23a24210819b002e10ec854875d15d63eec3d28247049608ca00bc0ab1cf60294634806b00ae01e4744842103360fdc20183391d0639dc19e827507de166c00b86ed201a417480f905720e649f40c48db5021e44846fa4017849609d402b82311be606dc00b8e5924c244645388189031a37d40628db482ef01ac02b80791d12066c993805d00f23a24210819b02ee31a40538e7b04f209d47408e7700c21d7c3ae90051f7608bc9218e86845f01e474485af067219bc72c81c51ede08bc12382e3076201fa19cc3f70806481c19e8e8282ef060c03c8e890842066c02f875f0f0610ec1fb83fb08063a1c7419319211d017e015819b203e42d202ece8f00ba39ec0558e2100ae066c03c8e8900be1f1c3af875b06721e042e681768673066c802925680bf388403580791d12066c993405d80d6015c03c8e890842066c13d8b2d264e1d7c3ad8e21203e1e3c49680a5031a37d46348db5050249f2018c00f1d0a3a2c02e8e870672027463480791d123a2c0cd803100be3a0a018c03107ea0fe43af873f06bd017e7438339013e38840c180a11cf6015c03c8e890842066c02f8e77223229c202fce870142027403c8e8900be084c1348f6f0a7e2da2109cc6915d6084c72c405f867201e474484210336433a02ec09f1c42060c0508e7b00ae01e474484210336017433c8683203e1d0c3a88a7100be10ec5968e7706660fdc9038e8e80bb01e4744842103360174220405f833601e474484210701017604f8e2100ae01e4744842103361d7c3ad900500ba44e4129405d814239ec04e8c6900f23a2413c827b04ea3a047478e770b5e01741f7833320e21e9c329854b0bc501760508e7b04ea39dc13d8e8f013a31a403c83891d11003e03c8e891d16108402f805d1d0e0d0c0078cfb013a02846348e7b04f609d40308e8f1cee1d7c903901f0713021c20a86511d062bac1ce400f9d1601e47448421001e1a3c3a88060801f3a2c02f805d1d0e0d0c1c48c69014e39ec13d82751d1e39dc90385af001d0e2602e8e8700f23a2421083ff1cf602ac1c443ff8686066c13d827500c23a3c73b875f240e407c1fb869f05121e921c4c05d1d0e025403c8e890842066c1c486790d061e043a8931e8763058c6fa43899c4200ac0cd90b480bb01e47448421033601843af875d203e1cfc3a38fbb00ba39ec05080ab014e33ec7108c69005642d202ec19b00f23a2413c827b04ea3a047478e7700ba33ec1fd866f1cb207141d88e83046a013c19b8c69014a0e2449f8e20876344a434384ad0962057c6718df487130cec1df802707223d642b780c2866f1b6c34f405d850e066c04e809f18d2388419b8e8d11564a5402e810f11ae045a19bce8f033601e474482351d0600c41fc833706bd017e03c8e891d1610840148cfb013a027c0308c691c4201e4744819b024601443af875b203e094c001805e80c3066c03c84411d1100a603c8e891d1610840cd806b005236d4029818d071100a603580791d123a2c210819b0762388405280ab18d239ec028802b085a24b40148df51d020ffc5f2806087ff0314634802b1cf6066c03c8e890db60a0493e867b0d063eec3a88a09165a0ffa216c02b033601e474486790eb6018421d8b2d0db60ffe20183d39d1e08d474143c198d200ac0288e7b00d601e4744842103360fec5ed843b2152091c125875b15d639dc49680291cfe37d41718e8087633a2c0c1806b00f23a24210819b07620e263c786970eb612b421d83f707f60e221d8c191033601e40288c690762019c28c87e3023e1a846b243b18a32210a0cdc0791d120e4c1da83a707360ecc6348e831d0a3a34053809d014a0cec11a8e7b19f63884747850f04f60f04745819b03063d4c1d8848100a636d21e0c0791d120ed463480a71cf60e6c74283b31d1a0e9c74182351d1e09ec21180a51c42143c04e8cfb00d612146da8053023205fc21f828f212a0fec1ddcd65033b02fc743419b80f23a241d38e83076a31a4021839b1d0a0cec91d80a51c42143c1d98e8d0e4615ac11a80a70a3206741978e8117f6066a1d8c0791d121084035843f0d2e0fdc1fd84ad07133d9c743428f82ce1c94870419da4760e2203cc0a3015233ec634802b051e3a3c1ff8079033a017a03cc28f1d1e02a46348079033b0ebc1dc83a31d063a3411a8e8480f319e43a19027051e3a3c0518cfb015a388403c8095012e060c0c0817d02fe3a2c7408df51b6a0ec42c09081059e39dc6fd8e59135e04fe2428e8480f319fc367867b1f7619e484b83ff015231a40568e21014633ec0578e7b00f235940b391090d6e06743318e59048e0c6473b8e7f038a3a041678dd90d2637d203cc67b1f7619e43a183ff051e3a3c0548c69014633ec01580ad1c4202bc73d83bb027e3a1421683f700320f4c1e38e8324a23a2c05f80791fae198c12383c0817f057c0b18df5017e444a1e9c67b1f76407c634805107a62adc79d85af1cee29c43318a5902c6132c6fa442d9d9a19bc123824b07833964119c6511ced04fe1478e8f015202b40578343046636944438f590c6e15bc45580c3136204fc216848108921a44008423386861a04380867b1f7619e4813828f1d1e02a463480ad1c42028c67d80af1cf60f0422584471156) (ReplayFast.packedGroup 6 0x36d408b83b70d9a1b24369901f002a1d448ba80431d0a2cb41e9402d801e18143008607048e092c0594003801e01e474480031d0600c402e8c69230219e433f86830e863fb439c86cf0ea2493c74284851b6a00b481e8e811bea44340c580cb1aca01847108171095a132c8948e8680c3143c85b83f502be444c743405d8062000c741819b00f23a24053809d014a017473d8cfb1c423a140358403090a36d4287805302fe0a3c5108d651d1e00fc03086890d163fdc3b886cf207a12ac1db8df508da057c8a84061801e180403c8e890d0e00ec0af8163048e092c6fa8e7717ce03e2018c031014a388402e82311d0901760018e83013a33ec01b80791d12100c92787450e8e3eec02e4031821e003c6fc80031d0601e47448c6900623a1408b809f19f6100c0c64031890a2512001c0791d12000c04c80970846107c20e8e8f1d0a3a1c11a84851b6a00c405c8c69128a018205cce810336029c05283bf1cf60cbc71083191631018600786050c02181c0cd8c6900c2388404f80ab19f639ec455802b15e6353c05c8247049637d4059ccbb1ced018663480791d12143c02186790cfe3fb436787ab207a42dc0598b6d1be9010e634819b24fa018c67d80a1115500c603c8e890006107c74284851b6a108c747804318d22514018802d1c423fdc28786cd020a439a001c003008631a40308123128a048471081251ac9010e00786010c0e066c03c8e89014e02940218e7b1c42143c05d849106760efc91d8391062a152c32286550baa3a3a05dc0a51c42027467d80a71cf6010c00786010c0e066c03c8e89018e12145568e8500ce049c6b2816700662244743833d1f2e45940e8838504da281426e890480c3000c007819b00f23a2463480311c42143c0308db5018e121405d8e85009a430436786f1095611b405f817d211237d205fd0a10cd1018603c8e890062388401686af0ea21aaa016c0311c4205fc007819b00f23a243d5903d000a37d47128317005900c6007819b013e33ec93e86790e863fb40188db5207a37d444482e1085606a470d4031801e18140cd80791d12031c242810d1d0a06b46679243061a0c4c60583331d0e0b7c89781f68007003c30286010c0e066c03c8e891d02000c67d80311c4202940558c691cf609e40308187031637d46da84851d0a0a0493e86790e86333c92183331d0e19245ae83f702ed0186634802b1cf601ac0cd90750db614fc57540319d0206440188c69014e0cbc0188c69014e39ec18c82790302000c67d819b00f23a242878061021e047c08c8d651f9636d2030c06b1fa620e4419846b0fc100c60c0800319f601ac007819b00f23a24028802b0a1e048c01690b50cf219fc7f6878f0d9e09fc17b86e3216e3a9c6fa815f1b6a0b942c04003833601e4744809d0142027c6348e7b1c420c640c0802d00060312016c50f0246421c85a400f80f23a24007803119f60184741802d0846107c20e8e8f1d0a3a1c23e8483082a418a016c03119f602fc634809f1c42048c03c8e890a1e2d440308e83006233ec04f8e21017e31a400780791d120014016802f1aca396409f8e8f02963a141e18db5090e11fc2bc414b80c23a0c0188cfb013e388405080bf18d2003c0cd8485046a36d4455817f15e504fe0028009000602fc634803119f6027c710812300f23a2428780a11cf6003c0cd827b165a44443af8db5200a12141c08e84818b014496c88d080c302fc634803119f6027c710812300f23a2428780a11cf6003c0cd91750cfe1a0c3678751165a3a3c030809703460c5c18c8c0b1d0100c605f8c69001e01e474480311d0603144a2835d027d03160188e830296031471080ab1cf602fc634819b00f23a2493e8ecd0cf21a0c123825504961ce43a88e591cee3bf47b78e8f0b3616bc1f18e868063052c0628e21015639ec05f8c69033601e4744819d24fa3b34341824704aa092c3a88e591cee3bf47b78e8f0a7e16bc018841d1d0d06760a5800f018a388405580bf18d201e474489450242359405e8487090a11fc1a0869102ee3a120a5c00f00f23a241fd8e8708064b1474140c5817e31a4015800f033601e4744850f216a048c33d867f0d063eec36787510dc637d40a58e83033a0fdc1fd80c4833b066c03c8e89220601ec21d8d65083a06720a5c0bf18d200ac0cd90b50d061d4433d8fbb00f23a24287800f08061a1c1fa9103077502fe007819b00f23a2404e80a519f6388428782131d06100c0a5815f02ce058c6b28df5017e0b4c74384ad083a24dc894414b813a33ec03c8e8904263a0c201814b1d0a0294710850f001e066c343868b0d1e1b3c3a8843b012e19a4118c119090a36d2109c14b1d0a066c1df80188297027467d80a51c42003c03c8e8904263a0c021823107ee0fec743833d098e48cc8478649095a37d40b1817d0466052c05980b91b42121c6da42338da21aea118c0791d12107c0528e21001e066c274875f0eba40143a38fbb2166017604e8cfb014a38848818d6500f601740af8163095a08be1698df484270294710809d19f601e47448403217a13a20c6c0791d1242f41ca41779cf6396410990510cdd03169468e8680bb440c03d86d70775003e03c8e891d1614240074031833601e47448e47066d003e03c8e891d1610840cd800f1d0a00c467d81771c4202940558c691cf6))) (q (q (ReplayFast.packedGroup 6 0xa8c07c80c50166298405f8a6708a2229c16c84e70e3a34d438a85cf14dd04160628135017103e601e8a73002a29240598a61017e299c228860b01f2248c2718913028e491431687b70eee2ffc2ce8435148503e606280b3017e299c31e8443207e089a062c0bf14ce18f453c80f9018a29cc2df8b46818b02e400a80f90166298424e801901de2cdc1ec80c481f329e44c18015149202cc530849d0032290c5938ef914dd031626e8a79002a292405f8a6701662984489814717fe1dfc39086fe802b02fc0628a730a5200540808c410b8603e453c811b06060d248478f670c0229fc5c184e7091503e600a80c514e64acc4c181e30c56363c53781ff148607c400082c701eb0c2c5c840158166005426e8226802b02e40628a730166298424e84a100322294077887d002903be3ee8010802b29e430980ef149602cc530849d0172244c05f8a670c7a075c00a844309b6035200ac9e1017e299c31e860b102a205c53f84db14860d3c52d80d505f240640e582650d3a00543dd40ef8172244c4f080c514e602fc533863d0c16136c528806314b6035453c81d70396456c1108a3f14fd031605982270b36022c2cd80bf09b63c2449180b314c2299c228863d0c161f147c285e7168e29e205fc4d1017302cc11340b78a5204040f181e5256a0fac01340b38f9602e429484df09c2004405980b7003246547da898314de078c3158d5f017e29e405d8a43058e026205fc0b7003202e4059898309b24654537899f0f6a1c447908a6b1eba170c51b8a49171e290a05dc6271e0a030c154830b0cb902e626f8983016e00648ca8a6f133e124c3db40b789b2128c53540b389b20784059863d0f9502ce26f80111f662fbc4f080b314b6182c2b487b708b6357c34891950c4e29b2059ca7f06d2490204cc1f10001025e94f8e0f1c1500a693b8028812b0a5444a407f8c1e053a03dc28d05f2432a03cd2af13dd018e26d801080c3487c5df405f989237bc1058df080bb080c312907e80a3185434c4045813a022c021cbcb000234344dd81f1156100fe03382ca807700fc09980f480630b8c122402d86863d6401691130f92055a016c3431eb23694010801b019a032c24787b10e5900ae42286e280533d9c2454017853a3d6c7f1400f875e0062001ca1b0ecd000600b800119f60274014800119f6027463480a11cf6000c74580171c4201e4744819b005639dc007826915d6018c98a868280570144037801584ea4c9a007c00119f602746348051014239ec0018e8b002e38840c180791d121434210800f0c0a180430381d1047e32ec16f8df51d0201b418c92808003000c74580171c4201e4744850d0842066c035802d08761d743ad87611f761b3c00a81a100f60004015825318d2029c73d828b00fd00560188d65002e388400a815f02c608ba016c0791d12100c0168e82806301e474480031d16005c710850d0842066c019816700ba3a0c0168a1d00f500b600a80791d120fdc1fd908f1d0d005e0018e8b001e027c0558cfb1cf6005c6b280310d6a00ec123824b005a39dc6fa818903a208fc0b280b717d900ee0188689013e33ec0528c690056005403c8e890076315403e8e831d0e0fdc8474031802e359404f8cfb014a31a40cd901f024249f200bc09f19f60294634802b015600540018e8b001e1804303819b00f23a2406081711bea062400b8031038e1a4419980431156079c29f82471d06100c01d874106bd010e0078031038e027c67d806b014a31a401580ab1cf601e474480031d1610840cd869f20ea19ec13c827b04ea3eec7408e8f1cee1bec16f823f0b5e091c62a8e868063027c67d806b014a31a401580ab1cf601e474480031d1610840cd8aeb1cb21a7c83a82550cf609ec13a8fbb1d1e39dc62a807d06723a1a00bc0ab1cf6027c67d80a518d2066c03c8e89009601345758e591d061a7c12a90510075005603c8e89095a005400b8df509aa00c467d816302ca38846b280a5015639ec021804b009a2bac72c82731d060954201896e8087003c2568015002e37d40188cfb02ca359406084d3214100c600784ad002e134c6fa801502be027c71081611aca03040224017802a057c03c8e8900063a2c210800f019622240aa8e8105ca063c73b801719f60274050809f18d239ec71086df0a1a0c6436781a30053043c08e4017801e00540af88891d02032c0aa82e51cee000c745818f00f23a2421080171cf602ac0538e2118d2014402f92d6802f003c00a815f019605541728e7700de2224740827f00063a2c0c780791d120a1c125801718d20294710850d00860c640b381a31aca043c01f80ee802f01e474480031d16108400786050c02181c0cd805900a200ac83a88410fa22bac743840316ba3a0a00ac0791d12000c74585090062388405580a5002a33ec0018e8b00c2025401483c11d0a005c743406180f23a240cd80031d16108427a86fd0ec21102018c0791d12000c7458421001e14340c180311b6a13d43b286d30232067a02ec403143a1a1a021c0031d16060c03c8e890a1a01ac210819b0d921b4c3c0875109f210ec322864707f63a3c2ef8e870b5e09fc014878f00ae3a1200ac0791d12000c7458421001e027c710850d002a00c60638183021a13d408787650da6067a00ac0791d12000c745809f1c42143404e8c690336) (ReplayFast.packedGroup 6 0x3c8a217cd6d000e35a434d8d66818702f447080c2885b0c84687442382560b0c26e88a514d6126c5e0442198822a12194c2bd138a3a5418a8328883f250c1d783a31d250a1646d8a5d16ea1f3c57b417182e20a12202ccd91875100e05480ad15dd084661589750422082c6ac405f80be31341038c4a880336ec2ab8dd487ff165c31943f59f323c6a1f7c45b0a350f8e62981211a950f0e1038c6081ff0a7450982f9219a081c07f40dd81ba17e21ddc621160d0ec633e8cc086af0a747488fe2865f185c17bcf7b0f72475c45a862c8457046c07a822a84271294109429195d6064a147c1d714bd065e2948f26832705a40608f81132202dc4bb828f11fe0ec44c1819313a2224c079884700ee137c4dc40b781820a3c47f819313a202dc0cb88931f0205a64ec899101b3260c0c989d10762034424c89c105ee273205bc983076203441ab80c1051e0ec40c989d1016e27041e180f2816f02dc26f870d0022276406083b101a20a3c47f819313a21b140b481430f1a05e42698019139625340a38f430a22266c8e289da816f0ec4068828f11fe064c4e8870d0d8a05a40b7878d0e0a3e1406084df137202dc20084050a22134c4e5814709d612bc4cd85e713b502de0eb8f7b0e1e260c30786431992239431d89cb133602dc4ea40c1851e23fc0c989d1076203444d2819905220cbc06c89d51d623c041f1915702de050c03983bb0e0e1cc418f831d050e0bc413982e909be03021f1c983076203443608f7b06ad03661488641051e260c4d280d91126064c4e888ff03320ec406883e3159e0fbc4bb8a8d16de05bc69191870d810fbe197819313a20a3c47f89a50332260c1d880d107a621c414d8991055a45e438682870d8a476c56a43e3865e0a3c1d8819307c60fbc43884e5018225b21f7c9c107c6272c22882910c82064c4e8828f11fe26940cc8983076203444bb854f16de25047c743e3865e0a441e984d515190f4e26a822e865f0a3c4c189a50326274447f8199076203444cd90310e0e1cc418e82f313210a464c183b101a20a448a1899a85230ec406889830522275431d832e8523260c14788ff076203440c989d1134a0664905816f00e6455c0a183d312ee08ec68d829105d60a6c0eb8c5e87a70ec41478983134a064c4e888ff0332034403b8b6f137218f426a89ca878712647c089d887770ec4068835713050ec61d8828f89c20a3a1d8c193077627644c1828f13a226441d8801103ae4abc17bc4a305ed0eee47f828f1306064c4e889910776137c6aa8f811e9226e4449884700e601dc4bb82970a7e09ca1ddc28f0776188c6aa863507ca0f0629c8b28877f478c11a91d487770a3c44e828f077627644cd83bf09c223fa1dfc991032627444c18b951126051c38c8387134a13dc4ed43bb83260a3c4e884a31abe00621d8c4df051f064c14789a713b10a3e6de828e86af3f8c4c8428f9382064c4e88289892e00620dfc4e30899064e26e84d113960a244d2899111fe1ff44c181bf0326276a0dfc98306ae0a2416384dd09a2272c31e89d90116264430b88ff1db213646b5838900c627044e9800103ae1da42a692ae83270a3c307861b05f218e4228876923fe037c38287072332005c79081bf0e62064c7cd91ad063613cc2aa90be873b185c351407b8c3601ea1cac18121250e2689281c2818303048964385816629da1c0c59b0edd097e21b8158805f00bc12f437188ca280a0b9c1730af90d7e2de885486af260c26e88ff09a2272c4c884d909b627044dc8dbd08a20d0619b82dc8673037c228814706b2488c4fd43339b7a0062144c983051e0a2426e88fe85130ccc14480df065d0cde1ab80188667137426c84db09a223fc4e08f0113aa14a44e5845101be2a344dc812313361684181810101ea264414d91a513b6186c16e858506ae3eb400c859713b10cbe1278990851318f426889ca81b30c5c06c810f1ca9095e12a82572425036647f89d91306036414489c11322273425482f783da125216cd12115dd0a3e26c89c0851312844ec428185323b0213fc0a7244d09ee8d2917c84eb182c1b8426d8c2e302417c81d7132a19ca12dc52902021ecc9308b1b2569094e28e8c66845b17646c78abe8457138c58d40978bb2189489e809680eb0f7c2de81471f6227ec81881810e161c1438687891f0a405c3628f29097230140b685f508aa115c115822d00ea168c2178664849714a400f837322ce44dc73f82408467189c4fa4231a57a384a117c0b72565089e393822716822ed453b422796821c9c31f85f30c762c445e78a77063e1cc49598707238d033e26984e108b6008c074810b019e18041c89262819f05640674213893e2e4a0fbcbd505ea2d0206dcaeb1202036a0f6c36914fd078628091d483a30d848be41cba4e23edc13541a1891a499c2b3913a833b171423792652359066e088828e831f259c4ac83df1295063647188ee83133fc42a141879c0607b471d415382a605de7d9839082a70e4479f815282e33b5c1d18c82829f1864865414b8a56151a09fc5c10cd904967d99059226d048e0a38848823b000408bca9b1905041612d82ae81b7036c7b240f9948607c44c140c58ef21c7455c40978bb234d43128096817318ac51280108167005452480bf14ce02e426e89131486260c0a380b305e20412059c0151492)) (q (ReplayFast.packedGroup 6 0x4720b1c0a71aaa14f47828571015604e2040c297013a189c22d8b4904d602047a5811d021603a409c411d804e0aa464f85c880cf0b2c0334103a49a22b417540678206137c26c86270086116c21e930d09a605641f8811d0e06113419880a11c023bb403381631a2104760558b488207010c26c82cd036a065426f8067889a1c0c71c404386d2010a022c0371ca9010e08e8d550086012c26984e100ce137c10790ab017a0b841f68d551caa0b3426c84e1036a040c22284d309be01140f783d7031a14ec16a4045888a3ed46aa8e55059a138408184df04720112170c4e100ce010c6aa804b215602f4107811d1caa0b3426c81b509a6137c1f682e1031a02a40f742e19aaa138403380430206111411cccf30a523c142f0411d806e08e427080671aaa010c08181d701a2111422d84d309be083c16582030662102404f83ed015a0f5c68685850a761824308834b0e1e1efc316811d179508e614b84e11aaa134c033804304ce029c02584d909be06d472a82cd041e42ac1f680bd03de026c0c6c2cd036a022c0c681951c6d010e03382e11caa019c22284df1aaa138411c80a104e2081417084d3041e0fb40508011015e010a170c2970473019c222826b04e6081404e8171852239c401b82cb0521019e26f836909a6019c1f88171138e0dd20b8c38b04fd010e1638042823b26ec04c8ab080cf134c26f80670177009411c406786d2355422d836b00ce2b3c26984d909c20dd41c58b27048202ec19488f71419019e1b484d309be116c03382391759019e03383690716355456784f1079e16141708b3303ae04ac07480d108b60dac1e880a3015e09bc56a830d0b5e4af44cc8da11e0a0814308834d11a604740b8434d8c5a1edc383834b85620e12170cdbd058d0b567828552847314dc11c82ac831f009c91d929682c7058c0c742ad87da16e2142c285129506560ca888484ff14ac1a64209877629aa100cb41178646444b441fb85560e120efc8a101c906ae027804107a1068e271911e82fb0b2c1d2416f82de09fa0bbc44b03bd00de0c985eb006d05361788356806f36f401b40f981f229ba04ac297065900de04a814d006d03f630e80fc829b188c318812b058605dc6fc810d01a2188c0fd8467029a35520bbc0d10c4604ac16180c303f5046623184608187116c64c8d54806f080c311809502560b0c061803704fe04640bb817d0c4618c429f812b0586188c13f80a3131e00620bec17702560b0c311827f02320284108417782560b0c311827f023205dc0be83270c62068c23392630316122c89085390a5208242168201097a135405781aa840314a41a5850509b6144c0d5c5ff134624ea0d1caad021a118c2308aef041221fa0bec12b064e0b0c311827f0c6214fc29d818b155a118c086846102f9062e2338b9682ef04ac161862304fe04640bb863082fb2bbc00c83ef10fd05de13f821102ee043423380c70cc105de10880070922118c230853f02fa00640bb887e82fb1014201820b186230cc1ae8c3682ef263c056899c8233029c87c809d00d20a5405480a500362ab4086846308c2046400c89e710fd04664c382071a9604646974037812a04ac161816f040200da0b7c20f072100de09582c3006e1b8408640378356030c02a812b02de2bbc1918327125208442028279041630840c5809f1b4a30d46188007006e05dc1238841015a30da0b7c09503563694061812b0586229443f816f064e08440eb82b10e1a1b140be80ad07c505f60c891da82df04ac16188a5012a030c43f801903563694311831705b20e4423282d5091e0a6c156870d0d8a0b84039842302da05bc0be80a1042210bc7d9905b0a0e2d7c0d189e90d9a082c7fb903d184110be86485048847006426884d5014602844f4820b11b230da170c12b058621fc00c83e307de0b8459d43ef939226b21f1c9a3083622ba16cc545072106ae31187230c61030e311809502560b0c0d582d91e7e0cec1f180c31bc50f8e09582c321f230a46b683af876a006216cc12b058643e4311827f185235a4109c3a3003106ae04a812b058606ac109841f003109fe1f780f28427029c04e9021052a02a46b18007085e09546ac41ab835608069638068835700641c8820f1ace0ebc614414d8a72182204ac09509ba165400c812b058613840a681ab092e237a0d5c595094a00620a6c21311cd025604a812b058636f4270801911d6127c5cc40959b7a108c2a5812b0586188c2708095086a07740a684e3035646cc1c8851a835713742a5862320be06a40d58cab092218241c8833b1f664af412080e4835704ac161912102f6027421b80a1021a2fbc108811f07c505366de80950a9604ac16184e10c06138c0a68323035609fc21f82011f6a3dc42a3414d8256188c27186070c060b0c27084410256152c10182d9029a138c23184670586137460a809d15de10da16cc46702560b0c086414d8256152c311863109c6118c30386030586138454c84dd08aa06a416c814d024a090216cc4570a8e2d4c82382d9086d115e0208047086e2d5457744558c46110644584770a8d025609582c30a96138427188c10402025426e843f886e10ee1098018886f113421b81f1117110de00c854b11623cf4499443582560b0c44d8019093e138450c42c1853a1874388877313ee0b042ad844f01f6) (q (ReplayFast.packedGroup 6 0x19c0ee881680cf0a34066806d00d601bc12e86f90d8a300c0338c890062208426c881c80cf0334146806b00de097437c86c518061bd47c2806d00e229ac268881317fe1364408404983ba064a018c29d00d601bc14681dd03750036435804900ce023c018800d045a01b4038806b0122204c40687e914d6204422881991c550246048803110a201b40358c8901261b0440f8f7b23fd024e036807100d608ca048c08f00620034116806d00e21fb43f887ef17fe1dfc3638d708093012442f808f819a023c048806d00e201ac5ff877f0d8e322440b408f89b22142024c0cd045a00c4435800d00da01c4035808f10b620fc40c8c0303321b0435e86c51c563dec7c282710e6a113c22884b910ae139c31191e3091e20a48cd88471fc6475c18f87e501a2075c1438d55021609cc19d8049031d023e0368071011e300c35e8f85194e024642c80318062024440c809110d6003411684d10fd220345358c0303321b1439a8c5b1a610246116806d00d60244411809309a620d464480df0e95024e048809310d6083c411806d00e2300c0cc86c10d8a3dec39a91d7063e0c740eb828705e2454c13984bf097a403a049c4d110460244036806b04721c343628c89012508e626891ff0125083e4118091006208b441f820f09a22182107cc030d823dec8ff84d310ad024600687eb053a003401887f510d6187c0068d310a060a847a482f10f92170c89785850fce03ec1bb856710c618740f882bf0f2e1572018c22d107a0244018806d00de033460186bd202e0b6c26a8109845e20ba066c00d0fe50246116820f00620f4c048409389a62e4a048c09109a22c1a048c06d00de0b6c38f86c5102e0034036806b0fe6322426988508063023c26a88670062134442f40318c72003442687f30b7a01c40378c030d861b1c3c48030811f08b441e400d90d608b426e84d710b2138c006806d00e218f427080930c1e0244400881b011e2072049c63d00da01c43ff880f1022170411c4091801a138c270863d0122201c42585c100fe1fea048c60f09c618f4036807117fe1de43be8f7b0dd2202c90c85c10ff1023e2e091a8806316a42f28642801b01c4035806f0106135c01882d505c2340c5fe800d22a647540ae842b004203347dc8244801b020c170806b00e200c400683111a2d003603882e100d6020c1928d2909c6135c0188bfd1f7a335416a8d2517c60034049808f012201b432384e1107e20c442d884f10ae0bcc22881090a66174a192c4d70062020c1708bfd1f7a0b54038806b0622345c246807100d62ff47de8cd50bc2024c038806b0a9615dc9898cfc85c3138c26b83491ece462c16ac4d70062020c27182d507e20fb4118850485ab188c038806b00de340c5fe815d1c1a132401086090a0a09142d68abe8063138c041806b00e20b840378d03046e08ec5fe80311a2e188c192886d05aa20f2192c5eb1a1d0b8626b87b307e10b5617c882284e301b4037901704e220dc42d82db105509c680b8f8500da01c40378ca7097632944184239a3ea2ffa119cbff0eea3222116c03710d5083e268883a82c71704516411d8abe0062067c94b164a06645be405d891a277c247402389c2008c02e85d909a6033c35884df1ecd033e94f85d90c4e4a7202ec05d0046010c313816f018614a46fc8f0480bb047406786270086116c4bf805c82270b340da8895022627cc46188750e5e21ca08ec023019e007400d82a908b614a48da40ed8046033c26f84d30496008c067823109a6137c89b80ed0046137c26980bb07da009c67984d908b644c47dc80c7046503b6033829701a717c41d240cf8046033c2708954819f137c27084d3004608ec31386ad0a6a302c59080291671019e011803700ce137c27084d3019e08ec3568c0b0a69033e01184df09a602ec01b822d00863954125805d819e0472011c023006e017431385eb0b6d017601190e91e82189c22d805d0cb203b46aa80d30ba21242076c45b0046189c87484d309c2017432c823509b2019c7a7919b22922ca202ec02321d2189c1e08d5508b6008c31390e909a6137c2708f4101a61244022805d026621e4068803705e203b40eb853b0bd63c1414d81631e6205ac5e4861d06ae07c406041638086136401184df0bd6134c0b1844d003203e449941638c1e0abc7bd8a0b0cd903b670f83750df60d1c51d4067a1d23d04313845b077e123c0698d548047116c31380230116019c165843d074a4c341928081852e0cc2033c18d0101008e270806701da063426c84df00460a1c88f82268047019c07684df0046134c1f8823902c6083c08580270c4e327c1b2827f04de3c1424291768473019c01180ed02c6083c313804308b6124411c833b247645f48dc88e08473116c0338627092203b40b18023175a09bc1b8838f05be343a107c01f22ba0dd20c6c297035a4322011c06701da058c26f84d3031a0fc43138043041e008c38b917c841f058c0c68043004e0d9413f902903df0e3c2cc418d803e01241ba41638c4e116c91740ed80ce189c22d897f010206340b1862708b607bc6aa80ed0da907be04e862715ca012404f86eb1cc90636313845b2619058e313845b04e209bc7a580a701da355429e82c71e0a4aec15440ed88b603a43138f4b01da0472040c62708b64c34040827104de3d2c0b180ed01d2) (ReplayFast.packedGroup 6 0x3e0c25a404f8096189c071404b8036137c294801b09c6189c0fa804b012e290415a862b09b6119c93080270a8201042cc84470356120450d81ad0271012e294862717ea182200dc627061200441e9801b0a5200b4520401b818213640608cb101820f4c19481b305e2483c18488cd0022189c3158527077e13740ac91d907ae02bc05481a10662007400d804b009e0aa416586092076491c24080fb07390f5e8b080c083430f4c06083bf01523b641948309002206cc28084dd23b2189c0ac852705e2483c4668fb703ea035429f8567034203ec923839d8e2602cc00c839d133a247a06ac52701aa303c2a04329826a0306184832907a6004473f8fb3226e23340eb83d7161a0302194c0110c4e2fbc22d8f4b065249e423d43d7a41e00f431582e1149d030600881d7007a03021e9c627002229441e980e5012e14a4315830b246e10f41848fb308ea0b2c09282ad064e028405780eb031205ec2cc8cbb08fa06aa1e9c01114a2189c1858659246e10f4184862b04be3db47b98607054e139493c82cb1f662eb205fc62b017d0f3e2c28cb70b0d0f061c9807d0c7a03021cfc2cb073d0efe280844b036614621ddc18d087a18ac16543b786163cd21d5c29704de028c8b0430986120a843a7850315221354008904f0ae2295a05fc0bf01650e3e7dc8cf286ff118c28182a106122c9c1bf85290bb90dfe313837e8717189c29d837f9176123a0a2c28d07ea05121bbc01f1f6640a46178ea486e329140f8898486d714a495a823b013622fc6c3435da432370c824432f8c3e287c197837a869b140419dc6751db10cbe0518ad48653012c90b432583124162188ca4d00210c0e14a90f90a8d0bf60f2916900210b8613a85e90be64052037cf7f06160c24072815723ce01ba16dc4a317250b567ba8f71055101d62b98a890826423a006c00d00e90936006824c805f003401742d3801a4252164c00d1fe90b0e0068e08857f003482b4293801a199a138c00d0525098e686828484bb405c7c281470e92301212dc9c70482091212ac50b1c5108e63118465092108ce5ec8b42845b0f64111414d8c3e44ea084c04513962b140a68b3105861d640848bae829b08b45c68bb914ce2b1430f90e90bd616145d789cb0c3a07c42128a2304662c1411c895701be0534338423980fa137424b8baa8467379c38987150e0e1c6c39982fc845b2b145dc8a670c3e36b459890e90bd6272c2c28baf03e21094116422f97122cc2116c023144501f65dc807d176e19dc00c41fb85821c120c3c077232501f603e8019030e0c2c09a822d0022075c5628a67175607ec0f692ae845b136c26f8bab03f712645c6418794ce061c562836714fe07ec26d8baa83f71264957828f1719061e582801116e6299c0eb862111ca1c3c2de87bf1762272c1c6899f175d01f603e81fb14ce2c145988019030e08b45b98b050b82136426e8b8d12ae037c39e8ac4830f2dcc5828a67045a17040088a2303ae061c310870f0f7e18b40f68b271d7d08b647281d70021083e24c80df11e907ee03e8a67160a00648ce8367175e29fc30a862d0f6e1c1c31081d701de022a03ec07d03f608ac045407d83f60064271919d175e18541b38a7f0c5a1edc533860b12ae01f49168a0b0db901f61b38a7f01de075c03e84df171907ee0fd80190022075c5338a23158a2dcc14e92af0b8207b453f8b8d069e126453480df175613744ab41fb8022078c0eb808b04b629fc53392af1589061e30b81870b2615ec045418f8a521acc65b908e830f1854561412781be0d5a084c203013101f606f84990562085475c40659b4a33ca016c46907d900262d79298800b027468980a9014e02947798ec303f6083c0878065031e049c0848e3b1b92143c689800502be061c169802d095a3bbc20e83fb00121d747a240098e8e3eec1f0800900f900160bf837f076e0014858418f841e01940fd80a51c76029c054809d1a2636040c78c3d0d6e1a247fb822d21c23722116cd131b021adc34586cf1de60eac0c184851de9083e0fd80a71d8602746898069052a007400f8e6f0722152c0dc81fd000107ee77580a91de606ee1cd8018831f3b0c6898109848e095475590591cdd040e1cb801881ab18a486140cd8a860b242cc40c195ce2a7c95780d4817f225c0fd4091a2d60042038c49f003101be0ac81570036040a035c34f174d019e69d887b0ad900c627785cb1705003601887f7001a0364018c03110da0034033806b0f6e208c30b862d0b1a01c44cf88630a5e01bc3eb8731235a05142e18c410b6a0244401403180e2019c006806b0f6e267c431806f1b1e00544058031104501be417881700de003403388231e3a0cbc38e4093893a0062047c22f060501c60068067062e022a033c00d00e200440338859102e138c3f9809314be2142038c00d00e2064c4cf88630a4e023c0338f890c5a00f42c68a7f00320d9c1b082ad012349c453d408f832601c4006885f0946267c00c8b0d10c501b61b4801880cf003441e8071032602fc41186170c5a267c431800d00da01bc01e858d132a29fc00c81d706ce45bc084884d1016025c2e0806710d901c63db806b8e0e1afc40b8823001a01b403591d703ae004427184df0fe632244284067801a18e4305806b00de098a006c22d107a019c006880a80cf019c11680c080cf))))) (q (q (q (ReplayFast.packedGroup 6 0x1b45db801501b213642f58ac5171a04245338957016e2ebc06f81f1002d03b65db806d81262cc40768a6700da00a45dc8ac5171209b2076c0150126022c533806d00522ee431c8507042a182c1238b8d02d22b144ab80df02361cf458240d981262cc2036c4d9002b024c00a8bab1662299c4ab8b05033201b45db8499171a0a3c14f8a010e1101b65338b05053e024c59889570332183c50781090f420bd407687310e121c6c0eb8f330442094470f8a22802b2eac00a8109158a00544ab80930c362cc4533819303320be414e84b303e217ac5d74015958a03644ab8bb7175600540b9849914fe16340368b8c81b32b1406c8bb6812700dc5db8a67006e1a540048bb90c72184c04981698022075c56282f7255e19b40b481930b1a162400c8b27175d024e5338ac512ae05cc53f836f06ce024c5c64173853a032c1078b8c82d30ef45114149a1c21ae48814137874e0062089c471228503b617a8f5e81970a3c9574081804600a203ec1cf11d100a604a802900fa032c05c81d70101032e065823d0c4e026c917802900fa49dc29480b9079e03b2065c5290c4e032c04d8113031209ea089c62b00fa16642c280290a520244076c1d701a602ca065c0290a52189c06580ed031207442a040ed8a5202440eb862b0b0a0e14069d2af1d51032e03e823b018f14a431580b90b320c9203ec0290c4e149c04a85d9253e33cc1c680b3253a0d0c03e823d124a0c440c481d70b0a034a03ec0950bb2189c94f929d00fa002411f925b061a197a03ec0950bb22c0c29382fd146e189c1c6800900fa02cc94f82210c5600a40fa8cf304620b1c4b887b1004e161406380cb01a6075c0088547112a10541398287015604dc08940d38c564abc4de40bb854a32f203ec4e309ae00a403e80bb0c5600440eb80950c4e034c4a385850c8a05cc1e0859881a714a43599135031239b45b49059099a2c7a05dc7b3012901f626b8029012a01f42718011017607f40eb8173010318ac75f88c90c5a1edc383820909322bf4310838480fb00a404a852900fa1614069862d0102075c048840681a70254014862b0c2e23241c689bc810318ac3db870704121264040407d805201d404a85290c4e1acc89a8ae51cfe44dc65b801880eb127416d402989ba136c05980d30022025431381d709a21404014807d00ea16145b4407d89a21914004849d00fa189c28084a1164200a431580ed01e60b3444180df118a35fc2588d7a81db127410b801881c7075c06dc6210ea60ac2069c0db01a602ca06dc0db001202542fd80b903ae4abc05940db812a189c29481f5001218ac16385fb017213442c283cf14fe31641b58a3f02b209a44f9851506f5034e00480950bf602e40eb80d30e1e1efc568862b133e05a2069c62105620aac447829b018308ac0474097953e0b8204ac009011502061c28075a55e2aea031d0c914a2006c031802300dd018e1858c0d09ca0c2c0559226803700dc0d6800911e2006c31285d90cb20c2c17880ab036600240d48385021e064403182a10509018e087819103f22b6c5e189691622211c27d897880c310046ee403f870a2c443d18968803700dc0d9801b0b3206b401f80ed029100fe2948189226a39b452b8124803706cc00480a5035a06a4055809f003648a454c8061059600fc031929b1cfd00fe13980ed007d01867c6832307fd006e056809f015606a40d681b3003603d413782730f5a01841d28dbd059501860c8800906460ffc01f84d306d2098a01fc37f09c9006e04f80ab035206b405285290012006c18582030646195432983ff007e018c52080610715018e59980da80c3181c2608ab4807f14a47368b690c1213040c7401b8a52006c2cb91530c3e39b45f98b68803706b41cf4009803606cc004801b00c6078c26d8309007e07f40b980090036018c03a8fdd075500fe03a803f0036136426d83090c5616640308cb11a4e14a43598d87147e0b541c7407580120c2c04a403f803606cc00d817701020022016c6cb0d25006e04b807503ae00b400d80090c56008c14b80a5013a0cb4198826f05e200fc1108a4f0faa2bb203ac0b900ea090204bc02d00122254016801b0012078c1228087813a029c137404f8f6e1c1c05f402d809e006c004802d002209ac139841904b500b600483090c56025c0168087018213944d98417088e104459186b2818303b40044087805a00240f1801b06120914137808701da1392016c00903c6006c0168245163900b600484e30c56025c19882cb03ca078c313801b061214a404180b1089a22f401680c1004e404413f40c1954a38347294097835200240e58309012e161453f803d0afa14f42c383cf03da139204bc1d7001218ac01181ad07524abc25340618c56034c027c2970011012e019817f06a5006e1dd80098036136c26f84070036012c26d8309001223348ce84df007a2b9c030849924a9012e004801b09c6189c184830b246e3dfc12f86588013025c00d84e30c4e0c24315804b061648dc32c825f1eda0bac30380091cda289482d853f0b32111c20d404b8096025c05c404b812e012c30b861515a1012e313804b0cb60bc400d804f09b614a404b83cf016618ac0b48f571d663e44754404b8036012c18486270a52025c1e78f4b089e29041ec862b0c8a139c060807d0726166420985408183) (ReplayFast.packedGroup 6 0x24c38384df13160ac2049c639032601e40ee80050c16024c95782f7027e0922049c00512b62a7c8ad4079800a024c00881d703d201e2049c03d000a064c05c8a2d121a137c0eb899f01aa37a2048ca9f1df22b8a043c28d152501d62c481f12096267a027c60902020d24080823b0999007e0568138800b024400c800900ea024401e81770a5e0014027853f003e029c26d84d1147202bc074401f807a05dc297809100120014027853f003e06c4014809309b613441968a39012a09bc0438108812b08ec18a4093807a05dc297809301220024002804f09ba2fbc7d9854f01a6416c82c804109b605dc29f801f09ba0064004802902d60254679416b836214bc2b38565065a0704178899d1e4a25aa069c03d02ee3ecc04d84db012b13441f6404f807a00243598189009e0ddc878404f807a002400f81b1009e00a426d836b0afd013e26d8d871d3e2da2002c193012200642c6803d012618ac163804f000a22ac64680af0351013e0488009003200f40c9858d093a06843de86e70f6e1c1c31582c702ee075c29f8095009e48a42b388d5190a087c04e80d31591013e29f80090032064c2c6849d03421edc383862b058e075c0e2905b01a641643cd8ac90082013c4f440d3807a2b5405f40958a7e006414c8267012a246404d4095814e321201ec03d0012010c04a80d3249600f426f801103ae483c0fe40d3807a002426f8b0d002100f6315838503a205ac0bb81d7007a034a0bbc97d02ed02462938b0d012105ae04a924b007a06b4271801103ae07f40b592af1e6106b601e809503a20d543db870703de02cc24c81ac83fb00f422182e114e907be01e809506aa1ef43c3819307ce2aec5ce89391731078624c8b0683a3136c268801103ae074404a862b15b22e1c1c281d1012a0ae401e827483a3137401e90330f6e1c1c26d801103ae13640f081d122b5078601e897322b50746315834b067e0e120e7c0430011046e53f83670235071e51e8a06835b27944af41ab8c72339c2cf83d481db03b45b7921282a711a475740ed84b2464436086c51ef61cd41588257063d032e30787c4808f037c4fd402d9db2032c00c90e9008a449407680370532054c08780471e82134430f85070a021374395848d06f60cec590812f02520b3c051819306c6084415983a316ee017c01686e28197054c06590e91e82187c1e385010e5645820a9c0cb21d208d40f040cb9e8200dc162887d019503564f080df1431032e1a690e901da032c76c856702a5032e1a680af0a02006406a804721d2475489280cb0325055e0999020808f19dc1a6804701da43a433b8019006e0a6429f85eb1f662fbc26880a907220ec426c851709ba055c2a78fb7133a107c0c9814d829a0a3449a414d9212240a023d0e901da14fc33b85eb1f662fbc023809d004e071c0a68109814603a2076c50101da02bc01b85eb065d03b62808519006e06bc72a40e98bfe0f4400c40d5814a02a48b040cb883e0d8c532888d072e0f0a047c30104e1022e268801480bb0b1c5808280809f007c28b8140803f1164004c177003e0a540bb801f0082017404e80a7009e079c56a80190212117c05280090c5600142cc853f09be13842698a8b14723982004c62b058e00242bf405d809e13640bb801f0082022c04a84d30a0a117c2048133025e0174545404f82ee075c00c81e30212013c269809515b2137c90782e1148e110a027c177038a14b40129229009e137c156404f803e05dc0e3862b08ba03542b08598803f136400f8019021212a425188a5019622ca00fc4df09c205dc00c801f01d20d9429f84d9089a03b4027803d011e128c3ca91c3038606ac1da8ca908b611e40d68139013e0c8c60f894907f62aaa0d6c10b09123ea20d5c53f007a32b47898ea314d600f429f836503ae134c23c80151b3206ac1058ed3113e02841908327249a34ac72b8b0702ce2cf447241ab936e0f7c4e7408f82ee03a429f84d9009e00f422681aa809f05dc07484d9089a14fc00c89fd003204240bb801f01d213640768009011e075c0d68611009e18b20d6c45b09a646e42b888048357006464681a9876a3bca047c53f06ca14f491d808f20b22da485184c5055903b626c844d02ee03a429f83650a7a007c31580190f2a3d6422d82c701d903a626c80e90c56113400c894f03de17fa074c44d003e05dc315801908b63554074894f16d6079c2cc81c70a61007e00e801f06e60dd20d0c0292066160c316418fa432064a0bbc01102ee16ac44c854882ef006400884db00e905ce26a801482d3134c00a413d85a613ac092c4d70029035600c811b01aa01d452f8295024a025422d8005025e04cc2698d550a0a0172092c01901aa01d452f80a5014e010426f8529205205a400484d3024a16842bf40d581aa04f40b4c11b0c560b1c002413d8d6614a40c483030236002426c800509b613440978d27181e15d44df40d58032046c24e862b012a0014165812f195613642a180a900823edc26d85df01aa150479e83e71e320e6c788411b803204262c6819281db18247a5923b055215c409e409387122b0200ac01509c2024c19980ed092e2e32076cbab09ba005206cc8dd032502de0ee828d0c1e2e2c79c4093976e005426e8525175501b61638a82802b00540768093045e2cc40848a67158a288c10c8192802b)) (q (ReplayFast.packedGroup 6 0x7bc226802902d6023c19b80f2806300c4593820880631ecc040854b03a213741c2860f0052138c018816b01c60f7c113809723f103ce1ef82511e1502560b583df06be1d547c280e301e245fc0474081812a04943138081246d033622680f2812b025404180cd04e503ce0f7827f1dd9033604a81250102387c11b87b3070a00a4018828701e6045c17882e90cb605442fe86250199045e31d827d034103ce11b8095024a020430282a705be0e0c0664095870a1ecc014803103ae18ec6ba80108103138427383850c1e1ecc014805b1c7e023a02dc4e302d50146126844b0116093426d809509b2014414b826b0442016c2f08081048233cc1b08ccc8103022c26d84dd0502020410480290a3a18f42f081d101e616940cb87891b6503ce014825103a20f7c6cb8877003a008407b4051812a136c10492b3011600a404082510a3a0edc2f081d1052e3cd4139826b05e2072c04e822102d601442d283df0f123a8463287db0702045a04ac4dd0502016c2f0809509b203cc08d82bd03a20b2c6c1411b812a016c0d982cb0655025602d838509b60a040d883dd09b2022c04a801103ae0a741578159138a0c5474a832c812b139c04584db0bc2082415e8203005209440e8816b0ef60f7c2288ea1012a07c408d415983a200a4104870b0f12094c0b5405b8c4e093426e84db00b614040ac424d84121664131824c851f2dac06641598502022c26c8627089605641ee82cb01e634fc6bf84b104f235ea126c4db09ba0a04126808b0c4e0a3c150923702b20a548d28ccc85431404126428f8a02137426c862703ea14a42ee8656849b09342f0828e852b36546ce84b11a910a3e04586b309b633cc19e8ccc849b136c26e828103a2176c26c808b1b3e00a448a824d1e2a0f7c0b542858352093a140c4d909ba00dc105427f9de212c47004109a0320422131c263032509ee1098e5a84f311a4666401986fa006213ac379003109c61a8801884df0e6400c426d87660062133c3a10031098e2c5801884bf0eb400c425b8772006212cc4ad09c9095e256850484a312b41f8424d895a0fca0acc4ad02b10576256815c82b712b40ad4015899e0052125c3eb002909262618014848b12f400a423f88c6005211ace79169901be528806e845f18747c842258c520892029c0530499089e28e86190c72094c1ef84510f3e275c8c6879c843f1764312913c80db164c22681ef03d201b2076c927122224c40768bea825b04c409680c28433140c00a417788720062067c0cf1ebe05da076c71b0e0e188472882ba80bb06640764005800a017210bc00506e100fe002803e842b00144784201800a0802067c005019d07de00281f6832b00140ca420f800a089a105c005114508260028bca83fb00148b141f9800a25820f7c0050e0507b60028a7c83d3001458041e1800a07e20e8c00514c5073e002858e835b00141ad41a9800a48aa0d1c00510d106860028b40832f00145b84177800a2c920b5c0051709058e0028b7c827f00144b4411b800a2af208bc00513b904260028a2a81e300145e140ef800a2b32071c00517a9036e0028b1081a7001457f40c7800a27c205fc005125502e60028992816700144904095800a270a048c00512a5023e0028ba28103136c03cc005223d01d67c28f2114621e6201ecfdd220100c600281a2805300145e74011800a2b6a004ca33000b02cc00281cf0101001600480050052025403c84e30022075c63f8afc800b00a40028f36801301e4271801103ae002404a8b130c421c3c3df802900f200240028193133e13845cd402988da01e40028029062e137475f8095010202cc0028009249601e4271801103ae091c0c983551eae1edc383862116162c4c4168b07150a00c40f8914b00ea09e40474029832600f42c48009000a01e4271801106aa1edc3838028807b00f4040800500f2138c0088fb50c560b1c0008009132e09a41338095061e064c4f181171d76342c1068edd0b3214fc1e683c51daa3b6c19a8ed6810318ac01e8009000a14a404083cf06aa1edc38380b903ae02540c983850c42225c91089f8810302040048005249602540c980bf018e024407840c7801202548ad8a17088502fe004800516fe2f340b1915a810301e426e80050b0e07b475f402983ae025405f40098052025401e84df0012134c12540098052137c0048081007a14a40778fb320b2134c156409580f202542708028812b01e427180c7007a025407780790f6614a40028fb307da154a063c4d700f1025e2758b92812b01e4002803d0f66031c4e2407980f200240148079007a14a400280950c5616646c385e119e501e601e8079012e13640148095000a271411082bd0166034c382870f202e1efc1aa843112b60b5c7b040d381c6004204bc0790086025400881d7016600f403c800500520af404b80d306aa1edc383862103c1034e0028ebe812f00f403c800500520af404a801103ae02cc79b802906aa1edc7e48afc812b00f404b80ef00f2137c0148529045632dc2c281d70166001404a4097800a18ac2cc81930032163401e80b300f2001489a819703ae00a415e809586aa1edc38380da81270f6459740798166064c03c81dd012600a426f800903da4abc04b4093800a492c04a811b012610c204ac0052496064c03c81dd255e0d5448f8add0f6e) (q (ReplayFast.packedGroup 6 0x12467c409f808a138409f400b808a010c86c804509c2137c22d9009013e02840118e1f070a0cb4110860f062a0b7c95991b9001502ce0228043011a138426c84df03de1134059813f118e011404684d90086137c22681ef09c202cc6aa8539017202f405f82090c522ca42c0813a817f011402181c8817b011416340b9811a011426c804309be07bc22682c71a2238040b28d7c81670b340da81951c71002e03c800a811b010c2708479011a151c0a585fd0a5a149c375816e811b02342708981017a11e426f816909b2010c02286a9089a03a49438827090a0332046c045008632ac23c85410a8e116c2cc8629044a26d203fc021250e3dca021c0451abe03440218169070a183c03f82b11fc6031c0ee80b880ff18f4022804309be07b47a64045808a17ac22d84e109be05e4311803709b205a40958f49089a18f409680b306e60d9429c84790186042c0979287017e0234013922f01a601fc1c88cb9258a478a03fd20f019e2474539890b00fe23f2069cc13075e27b2067c935019e243c48188f30452245a067c193121a01fc48940bf92fe009a059c1790c4604ac0b484d908b63554094848f092232ac1c885471f66008c12b409b8c7a022a031c1ed02d6183c004806303260a640f481dd11ca036c036813f1ab601dc5ef826480c7064c00481dd03da05ac307809b01b601b4008813f24321c2c38786f713120a1c03191dd01c5026e00481dd03da2392005c209001600a2035c05b04160e1401f806b012b00a431d8091849e0042041c5731a6a363c1ec84e7048a020c11180d280d706841c2806b00b6026c07780b300b602446ad8529017e18f40b48094817f0664048860f007e190c39b81e9063d026e02d806b0122183c01f813f013605a431e8d7503ae0904599834f03de02fc17880cf03321f343c540cf8212058a05fc05b239e0424067409b80b602446ad8529012b189c0fa809a812300fc02d80910c7e0a7c58b8e1f04422f1c09f8d3b011e051c0b4409180d614a402d802304b2024495a92b30202092c5b5409180b601ac01182590c4e14a405f8b07012a066411f8219236a195c32d801505360bc42d78a2f1c3d01ae1c2809109b2189c045803f01ba18f458a805b0c861c3c035804f017e037c069404f8a52013c20592b280d72c5431e866d0ed6190c38785291f260ac414d81d7009e090403580d281bb0e14294805b09b2189c0fa8d5b013705ac09f81fd18460022048c3850116136402d80c8807f016c0f68079070a00fc110823b01b6024404d808b019304fc091808e8137189c1c2825901360bc410c865a8137082c18240959152092432d88890c11024601181ec807f07b470f802300f214a402d8627253e026c1c281a103da075c0f2803f01b6013c5c8836b053648ec17886f30b32092c38482590322112c28c403f83ae189c03c809b07b20e1402d82cf007e09141bd403f8c421c147c282cf0c4e020c273865b05e200fa041c2230972051c048405b824a138c03680c900b6189c03c808304f2026a041c0c909c607b403c822100da036c1c284e1012a1374092816b011e03c424d8215034a020c0eb82690c4245bc38281431f0a05ec11180d107fa2a9a041c1a500da0494120834f154e034404182731502029c09c405b8192016c2de80290a52025403684e109c604941c281ed01c6023c0d080db132e0bd414f82210576193c38f85c30efa08b42d940c989c2023c26e84e1024a016c1c280dd162a025403680f10192050c31e878b0322036c8a1811301a2379420640dd80b6049431e84e1162a1f147c28095011e088c1fc838501d6037410a40eb824a18f42708b150db21bdc3e28f85012a016c047822307b20fec569802901d60fe4336876b174e03440648143034a045e041817a81d707a400482610135025626e812501d6025407140eb89ce03aa079c49b042903ae394806d89c601b2072c1ed0073004401c819280db064c01881ed024a18f40028011007301fc1c2400b83a225ea002c0310011000609280310002138c0f640018c7a138458a84dd0016001401c86430e1e01b401880e507b218142dc82050c4e181c4d082a5053608241638e6d0002166410b81bd243502ee144808e807300c426e80e507b218142dc84e300c600c426e80e5003610f417282a700da02ea002c0eb000a138c031400580621374072800b07b2138431e8b150c861c3c07982e905e233cc60584e3002203c400284ed0012068c0d0808f070a05ac7f191d704fa00e406b81db05160f6a079c03109c22c5426e809701e6189c072823d1bb218f4374877d02861f4c25b40f380160f6401884dd01360392075c0310532189c018830b227a48dc7b680ab247205d4053847f027205f205dce6d059602842cc817b01d6045a005c0f30062138404b863d00da137458a80e50b36190c374870f0efa12ec0a180bb05da07fc14d86050016138c6668385067a486a08bc23d2022428c12040f389c22c5404b8ce709ce189c8bb84e10062025c31e8b150dd21df425d814305d20bc467384e70c4e48dc31e800903422c5436e873114aa064a036c03109ba039410f84e300da25c204bc451011d025627580f081030f7c307863b19921f147bd87850b46169c2fb82210556075c70f4031824a138427184dd006207bc04087b30052025c1a78094812f) (ReplayFast.packedGroup 6 0x3400080e30c72006c00284dd01b603c4008864d0249006e1c2800d00950026006800101c618e401c8008802b0e1400a805b001a07f48a1920b01b6011400084db041e0804143807315aa025200ac38500b607f40069143009d003600681ed002a022c078808f0512003401f80e30022186c00a808b01e201e42cd819300360db402480db05fe00c44be8209070a07c41ab8125041500c617f82a30c36091c0eb838505561c147908711202e1bbc325822f03d5006e03c803f04823fec0eb8209057a0e1406d829f0556372c5c74015870a003400a801b01b605ac01f80e3011e01e414f80c909ba03c4275849b042a069c0188aa701a200f431081d7226a090400882ff0cd60a2407d83cb027100f6006803f01c603c427587051e421bbc0084031869e0ff4120822303ae2e0200dc08f08a200340b58079007e00c41b582bd027e00442c9834107090056006803f008a036c006803f01c6023c00a80f1070a003403c84dd019100560d085ef00b604fa006c385001a138c09f808f03fa05cc228801501b6051c1ac804709ce0bc463b81f6802b023c0b98451002a138c0fe86410456136c01480f100223f8c3828289233a33a4104401589c6010c0d480db019205ca006c4e3027e023c1c2820b001a010c00481a901b60a7c0b98451028e097435e8705020a05b2006c38509c604fc047800d0c4e05cc001818d0672036a006c38509c604fc047800d0456005406d400d89b6006c8ce800c803700a407184db01e2138c1058385027e023c2ed81cf041200440c9820323fe07c404c87051ade0b2c790813104aa47ca00ac12302e5003605d80f08007000c26d800180ce00040288385001a006c14b832d05e200548808ae116390056028800b011e0e14000806f027d0036005808f001a03cc0288001059e019c14b85ed05e2005401e8b1c802b002c04783850c4e00342838001059e04fc12c8047047e08640a18153002901461c280010c7e002c01f8b150cda3dec028800880cf0e14000803f0c7e183c32187370f8a405c0d08067001200041c2829f007e18fc7ff81d723960042033c001070a0a7c01f863f1ffe332c008400d801601ac078813505e205ac045838500020a0400684dd001204fc4d48c4f1bbd014663c8192801b05ac078808b070a068c000828109ba014409f8067001a00a2041c337174d019e140808b059e18942ec83e90a5e0bc4182822104f216ea000c001009f010c06d40018002036c0058029007e00c41c2863b00950006027863d01b6002c01f8001070a03d430786430e6e04fc0d08067011d013e06d8529010500fe03c81ed0a5200fc02780db010703040808d8f256a0a94125828e809f00fc0f68385024a05a409f806f011d00fe03c852903da002c0478451009e1c343b6808300621374078849b042a00fc06880e708e60d3c2a3823116d500fe04181ed009e002c0478385007e01e400d803101b60a7c7bd80c50286045a041c04f0e0a002c047845103da01e41c2813f04ba036c07a803e809f002c047862703da01e41c2808309ba04fc027812301b5020e041800b04b1020e1c2806d01b60a7c15581d703da440402d40498a520304024810080df057c14f863f08da451c69d86270e0a01e419c8f85010614a4167823f236a0864245848f05b215c43a64063870a00c40b992b3035a01e40b4804b8022082c1274049849648ea022c045006211b4024813f00960a6c300860503ea0e1416383c88093038c1c28063005208ec15e92a51c3e06842e181d70091018e23683850062166c03c813f03fa068400891ed09b603c2025c0c1035a00c41c2813f01be0242024ca1100210116005808e808701b41c2800b03fa023c004813f0022010c0d08fe30e1a1b1402280f100ba061c31e817302d50116004809b049e136c0fc40438012010c04d84db01c9010e07880110016023c1c281fd1fc61c143868f7b1f0a1db40248063009601141858043012e2e9c2f380bb00060d3c1ec84470bda028420d4045870a018c008800b03fa3f8c3828f8501e2023c071804522fe024c144404b8c1e093c66486390086038a024c01100160e140fe806f035a0a12022c17303d9010e10c885280470a7430d84b28017010c046800b009235541b980230a861c5c64f40238166027c04680491aaa0dcc0b484e10016011402184d909be07bc22680b9048e008c0f1804b02164a1c12b8f971c223c5c2588f128097043c09d8ddb058e070c7518b09062e34ac05e804b1cad02f60528327064632b476990f31e0d02e6059809f011a35541b9816909c2002c022804309b2137c0f7844d201234ac5f781e700fe056c09f81651c2102ce059800b0086011413182091cda3782059c08d009235541b2816909b2010c022845b00462dac131810b041218a412b848e813f02346aa80450016010c26c84df03de11346cc807780ee099c6c8873b1ada029c6bb820d0325012602282cb009101de61b825b1b31012602282150086023426c84df03de11346be80490242322a024c0a5008602740228215011a136426f81ef089a35f471c81111b8e44840bd81e080170234005853f1aa9002e02280430092002c86c4049808a137c0b5400b8a72027c059800b008a010c0b484df09b2004407883850092002401180e30b320e1c3148b2901b501260f7844d00ee)))) (q (q (ReplayFast.packedGroup 6 0x1fe2878452807706ec6c2403183763452007c03d011a003a00dc01b1dfe040c77d400f800600740348011025e00f40598021001600ec048809d0152021c012839116b2136c26e8f710382003c063801b00323bfc49e8efa803704dc0dd8ef68027055c01b400f99c206ec4f640038016000a006c00f01550016010801d060e08f42da40038042007464f800d0a8e006c0068025072203a40018013000202fc012801d000a0714010910505dd004e002801b001a00941c880e90006113403f8172801b006c006803d0a7e03c4010801d000a3dc4009844909c603dc01e853f069e0034012801b0722021c0a08139016648bc101844f08fe13f407280cf0bc2064c159836304260a2428583e7195d004e01e853f001a009400d8391040600c2006c03d000a009400d8391015e0284074853f23fa01da004c025003a48ec01080bd019a4a1c11e8242800b00f4048801b010e008400e8005013600040218c771a1e002405780a3089a004c09c84df001900b65838a6b154e2e4a009c01d0042327c23f8afb04e6151c2078cb880130014048801b0136343c63b8037003a008464f80250722021c07480090026002c23f8f711d6a104c2dc4009804a006c1c880e9000a008400e800906de003627180f6801303a404d800b1ed50016012801b072200240748005003a008464f80910b0a021c0058f7109c6055407b841302e610642a982570162034c1438077018e00b47218bc512ba23e404c819d1235002604f8005089a009400d8391010e0084008800902aa105c00640098042009400d8391013e00145ac810d002204a422680a3010e05ec0ae8172800b002c012801b072202b4048802500360e44057844901c63dc400280db0182030c064833701560a340738008819303ac0648ab281db148c53c40ad89b63dc4074400f8206003c63e40ab98f6084c763400d817e2d640748005021a028c06381290019021e01e8025010e00f4079808d01da02b405280e90a7e027c0558b58806300c40c940ab80420294055820305a20a42079c08d015a0294074853f015606bc078c20302e103b605d808d01d9013e012801d110e0374829923b046900c6018804e81db02b40528025072203a41a780bb0a7e00dc00080ab0042080c02182d1034a04c40058ca1089e0394144804881cb29ac5c980e505ba257a072c98d1236037c10840c581d214fc01e404f86c6084c17d404d8022013c0258157009a136c26e803d09b2245444080e9010f02341c8407580960a22026c00b009600440278157009a03a400d80c5016610ec03a812901ca0b640af801102ae0b3c0ba808701da38140078c5081db003c6214087810e374a072ccab03e9021e167815f1c0a05d4703404d809e012c0088075025200f4059853903ea138c0268c0f01ca4502004c009010d00b600480ec800300b400040ef80120532075c009038d039e004823281cb08e400040138012004a071c8c1000103760048abf0001036e00488ce819f287c00040cd80120b9a064c0091479031e00487a8818b00241f240c38012232a060c009144d02fe0048312817b002441240bba1d2000205cc0091bd502ce3178000813f188c000409b8c3e000204cc009125d025e0048b2a812b002449a409380120c3a048c0090619023e0048b3e811b1644000407980122a4a03bc009053101d600482c480e718d4000406f801227fa036c009151d01ae0048b3480cf002454b406380122d0a02bc00915d101561018e5e80a3165c000404f800236f400cc011009e366402a8d91042630dc0288b53025e34e40528d5702fe027400380a71aee015c02d8d6d04ee14fc6b08207037200643ab405b80021644101405580a2013c6cc80010b221c8a028c0010022013c6cc8d8d020636440078c3703e635b40288d7704ee027400380550c5e016c03480a5025e355c69c817f00c615141a383450686364c4d180671b36159c2ee8101242e0902033cbf908521a14352866f048e44546b040638002013c6cc8d8d020636442c8839080b701446bb804f1b3236340078c37020636440f98d6d00823584103819280a3363400780a7186d013e027825f1b19013e2c28076809736f4000404980522542023c96503bd010e0048042808b00240878043858a004201fc009039900f67a480008073002452540379e820002018c1bb06c500a60048001032636f43118b2b157629840148ba5005a2e4c0cc835d143200c417882f30cb6196457e84e719ba2e7401b81d723ae1c2c38687870f1a144413685eb116e2e6201bc00124e61772018c00900022cac14e831d0e121ccc0eb871524e608bc5cc402980122aec14e8b2b05f200a45089203040e175a014c00915762cac14e82f911ba286432285c300362e641f381f117a648a415e8023002e1c4c1108afd02c21f0a00dc5eb000100560ee89ee802304ac000400d935a33841378c12801300dc0004005800a040c0078c90800b323c1098ef6800713740df400180160054000800501c6000c0c68042800b18e4047860d000a003407887c51f0a000402180110c360024275845122fe2de403a83d902860a6c59c81ab00510026322800100860044047860d001a18e4321870f00da018c0eb8385041646c2000c38501b6023c000813f0c7e00343c8400189c60002002c4db00030024123808f0c1a) (ReplayFast.packedGroup 6 0x2c00a8001143201d45144015802a064c0068add003300f42c2854b001100560c9801d0032006c0068019002a000c006801d029e00644f786390ec6138c5578a9f0fbe02dc7bd9224803b01e400cc00d000607c430c803d0096161400c81dd24321c2c37387870436084c2ae4019801a000c14e81f1235e01ba006c00d0325004600181f105f20072006c00d000202ec00c8a6a801b29e400889e1007a023401c8a43001a29ba008c011007900768d685d70fb217dc213401194f2290c0468585007229bc0ce8a73057a004200cc00b00a22eca008ca7901da29bc52180f91492000c15185d68013018c5e689eb146900160048004801b000c03d40098ec62e7a002c0e700f1000e00480510022003402c8009000a17142a586450b8601e456b8193128e000c13d80bf00ee02bc8cb8bbd023900462e1854b0b8a00140088008801b002400285c50a96170c006801180a2019456b400d832600340028011013a075c52181dd014e09cc4f74011801a075c00480050b8a191403c8ad7128e290c0ee89ef2566024c54282f500390036004801100a2170c2a585c5000a0024001c00300f2064c56b853b0a7e48a4110803f038a006400681e500370a344f740038c8a0104001853b00f22b5c4768221003100460228009000a17142e585cd1172014456b8947003602a405280110062007c6ae8e191b6202d40bf82c8803f152c2ab81bb00a90076648855718d5006e62e855718c5002600480050b8a170c56b92290a5244d411081d3031200660eb8a4303ce3514210400980f2001600480050071002600285c50a96170c17c8019048e29cc0258009032603e403b82630636051439981d70dca2a64679821d1b4a09ea00cc0050b8a170c0c982f914e648a429489e10442310452485cf1e060b5a002c01b0032091c2e2854b0b86023c9148cf3044208140c7870b0e0a1b9c80b82d700ae001400e858500a2064c02180771b4a03f40f881dd043603ec02c827b0f36007c062401d8036171404785c3003248a4110818f0e0a405c16b8057000a14a412387932269006e17c8019053a036200cc29d0b8a172c2e6854b0b86064c0f88043021e006417c80ff17a6008c389871503061c1c38d873323ae0c6c0eb81d9005e0a1c07f82f90046060c00b84e70086043c00d800b1012035409e890c8037006c16792b3040621941358273057e3f7c349801d05c6027402f401d813a31aa00dc6450126006c4328b0f0aa20b5a00dc043153244d41208c6b00a23cf4018848c8033152c322808f00de48a415e822101ce015c15d8f03045d00460998010802702cc008400f8052241a004c28d0325001e5e282891749000e01e800b0006029c0548087036e001c00d8009001e393471a81031c923dc429f805b07ee387401a8e26801f006c00180a90016003c00980070032059c0048033003a00f4034810f006e029c010807f02fe02d4870819b0d4e0a24042402182ce009400e923b00423dc429f805b193e02341fb84e309fa07540a485dd046e01846dd8dc501de23ea00dc0030152002c0078013000e0064043809d006e0084012801d2476011c167803d19ea335c87086a71fbe1a4c672801b07223d44027802b0231006e00180a9000e02740438cf5001e0b3c005801300320084012801d2476011c01b8cd721c21a9c7ef869319ca00f469081031a3a14fc02d8c9f03aa00ec05c8d18800f000c04e800f0016004c01b8021004a007491d80470012006c00380530376143c08f8cd314d62e4c0bf92ad21c100260078021004a007491d8047007a0e4444382351ea2414c11f80bf256e002201bc021021a00c604f812f00e5004e0108003004a007491d804701ee004c015c0bf006d006e01080870006003c012801d2476011c005801b00a6143c5c98071037604dc01e809d00da3dc429f8c9f011a0fdc02d81d509c600ac69b8db702ce49d2015c17f0056052401880b91a8501b66e78d8902fe066a029c03d0016000c04e80a7010e014a01ac2070069014e0db8137037639147188cf11ee214fc1fb8e1900b600d41038e22803700840438003001e009400e923b008e00f400580a7036e0bc401b80f7003606ec6d58d53022a016c04c401b8042002c00e8003001e009491d8047007a027405381370376143c00d40478002070405e401b85e2008400e8a6b172601c401b80f700b6006a01bc025003a011a00dcb93030201b2007c03d0016000c04e80a7010e06dc012801d0122003c000803700260374443912500d2043c097801b00a602640c081370376143c5358b9300db026c0508d731ad20c6415b806c814306040cd80df221a341482283948137373c6698d371ee20fdc2294099826e06ec7228e311b56388c083853f040e3862029c003003a01a4087809d0152021c0db8019007636bc7138cf51c9a304405a828300660b0c13a80528077000c04e80a7015200ec67f8d0919ae0adc18c8097051201b201dc0030152006400e8069021e00cc0b381810006029c05481b700760fdc7b8807f221a02d40298ff704e21b341ca8eca80ff37540818dd2807706040a484531b8a0a2418c80968037000c0078037003a00f4034812f021e009406e888700260244005809d0152021c010801b1ee20fdc0b9815d030a00c400c8e411b9a052468c4031806200ec03f81bb1c79)) (q (ReplayFast.packedGroup 4 0x4c2c28177009a034414480050a521ecc16c8231034a062c0448026800b002c4b980051739005e00584e3009613742e38b7a802b002c0c980030022012c55d8add00020052008c03d0b0a012c008801700162aec26e8014802f00f42c28011123d001628e82c10195000e00681930012152c0258019002e2b740018005057a2b5c00f801d1595001656e8003000a01f4542401f8016057c1448028803b136c0458aaf19da020200bc00b003200f4009858502be00a406f854b0c3a07c48ff801706ae1c1400282bd17a23c3c28e82c0803300f42c2804b001e012c005800102be00a400ac2891595003e005815f0052037c30e81f123fe0d5c38582f10f0e10cc2e185590aba17d408182dc8013064c00a800f012a002401e8585001a27ac0078015123d003e005800d002a00240ee802901be0ac438586f70dce00f42c2804b001e0a3478d8989003a2b7431c805d155e136c565400f8016003400a80090052003c00c800100370a2403540198032019a007c1dd01be0ac43858787007a161430c800300f20a740f892a121be15742fa826f05b90026037800b002a003c0258009051228a2004c00113de003401e85850a96004400440158016064c006803d0b0a0054000801b003a07c4212806b00ea025a00ec00b00022aec03a8aca8037) (q (ReplayFast.packedGroup 3 0x152c00782bd0016025c04a808f23fe14740fd400f801607c430e8097012a039c0934007800a000403140058006064c01e858500960004006800f0129000e03c8001800a064c001801112d600040058003000a012c024828912bd001600581930006004402584dd000e002c0048015024a13740028b9308a2005c006829d0c1e00643d98cc7177d006600580170326012c021801503e213740028b93066e0494228800d000618f442e861d053a043c3078b07005a0bcc3e08de701c2035c2598fa30e26067c3d786cd0a3e148414940058016005c00680090326010c271854b002a012c0f884dd024a18f422680e3007a) (ReplayFast.packedGroup 2 0x960034000803d011a00140018ad109ba258c06f91ff0e1a1db426d808b01062dfa002c03d011a000400182891775000e0058b988003002c0018001012e012c26e801a8007064c0048003001a000400280070c7200f4009858503e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34212 : (runProg 6 (evenMask 217) (s34212,get4 s34212 0) p34212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h72 h84 h90 h91 h107 h108 h110 h114 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s34212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4195 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5246,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1934,(R Z6495 u28 28),Z1934,Z1934⟩,⟨(R u121 Z2957 121),(R Z7357 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4747,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u7 Z1145 7),(R Z5424 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2230 107),Z6834,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z514,(R Z4919 u84 84),Z514,Z514⟩,⟨Z1572,Z5550,Z1572,Z1572⟩,⟨(R u107 Z2433 107),(R Z6972 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,Z7782,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5084 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),(R (R Z5747 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2664,(R Z7135 u28 28),Z2664,Z2664⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4343 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5288,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6731,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7413 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4789 u90 90),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R u57 Z1245 57),(R Z5450 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2258 44),Z6864,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩,⟨⟨(R u44 Z561 44),(R Z4964 u91 91),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1637,Z5604,Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z7017,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩,⟨⟨(R Z782 u8 8),(R Z5120 u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u44 Z1826 44),Z5785,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2735,Z7173,Z2735,Z2735⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5322 u90 90) u91 91),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6758,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u62 Z3181 62),Z7456,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4814,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5481 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u110 Z2326 110),Z6892,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3454,(R Z7694 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z598 u108 108),Z5001,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1695 65),(R (R Z5650 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z7060,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3641⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5848,Z1850,Z1850⟩,⟨(R u62 Z2792 62),Z7241,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4671,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1100 u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2119 121),Z6798,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z460,Z4866,Z460,Z460⟩,⟨Z1485,Z5509,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6925,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3505,(R Z7741 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,Z5040,Z653,Z653⟩,⟨(R u114 Z1741 114),(R (R Z5699 u56 56) u120 120),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2640,Z7090,Z2640,Z2640⟩,Z3692⟩,⟨⟨(R Z887 u50 50),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1893,(R Z6063 u28 28),Z1893,Z1893⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z7294,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4241 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R (R Z5255 u56 56) u120 120),Z973,Z973⟩,⟨(R Z1948 u46 46),Z6577,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7377,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z290,(R Z4755 u84 84),Z290,Z290⟩,⟨Z1183,(R Z5431 u91 91),Z1183,Z1183⟩,⟨(R u107 Z2235 107),(R Z6842 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z519 u43 43),Z4932,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1579,Z5571,Z1579,Z1579⟩,⟨(R u44 Z2459 44),Z6987,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3566,Z7798,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5089 u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1791 u43 43),Z5761,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2675,Z7145,Z2675,Z2675⟩,Z3757⟩⟩,⟨⟨⟨Z35,(R Z4367 u91 91),Z35,Z35⟩,⟨Z1032,(R (R Z5295 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6735,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7422,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4799 u91 91),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5454 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2262 44),Z6872,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3425,(R Z7646 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z575,(R (R Z4976 u56 56) u120 120),Z575,Z575⟩,⟨(R (R Z1654 u94 94) u128 128),Z5613,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7026,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3610⟩,⟨⟨(R u72 Z798 72),(R Z5127 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1830,Z5819,Z1830,Z1830⟩,⟨Z2744,Z7193,Z2744,Z2744⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4503 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1077,Z1077⟩,⟨(R u72 Z2071 72),Z6765,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3232 u64 64),Z7463,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4836,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5490 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,⟨Z3469,Z7706,Z3469,Z3469⟩⟩,⟨⟨Z620,(R (R Z5009 u56 56) u120 120),Z620,Z620⟩,⟨(R u65 Z1703 65),Z5659,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7066,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3647⟩,⟨⟨(R u65 Z847 65),(R Z5168 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,(R (R Z5863 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2840,(R Z7255 u28 28),Z2840,Z2840⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4721 u56 56) u120 120),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1108,(R Z5395 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7516,Z3322,Z3322⟩⟩,⟨⟨Z470,Z4887,Z470,Z470⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5518 u56 56) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2403,Z6933,Z2403,Z2403⟩,⟨Z3517,(R Z7749 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5054 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u114 Z1752 114),Z5707,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z7100,Z2646,Z2646⟩,Z3708⟩,⟨⟨Z917,(R Z5211 u91 91),Z917,Z917⟩,⟨Z1905,Z6269,Z1905,Z1905⟩,⟨(R u57 Z2938 57),Z7300,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z5266,Z982,Z982⟩,⟨(R u110 Z1952 110),Z6713,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3018,Z7390,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4764 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5438 u91 91),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6849,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4947 u90 90),Z547,Z547⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5584 u56 56) u120 120),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6996 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3572,Z7832,Z3572,Z3572⟩⟩,⟨⟨Z758,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z758,Z758⟩,⟨(R (R Z1814 u67 67) u103 103),Z5770,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u114 Z2694 114),Z7153,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4419,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z5308,Z1046,Z1046⟩,⟨Z2030,Z6740,Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7437,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4803 u91 91),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5462 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3441,Z7667,Z3441,Z3441⟩⟩,⟨⟨Z584,Z4986,Z584,Z584⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5629 u56 56) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z7042,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3615⟩,⟨⟨Z803,(R Z5136 u84 84),Z803,Z803⟩,⟨Z1834,(R (R Z5832 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2764,Z7208,Z2764,Z2764⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,(R Z5356 u90 90),Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z6774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3254,Z7476,Z3254,Z3254⟩⟩,⟨⟨Z440,(R (R Z4846 u56 56) u120 120),Z440,Z440⟩,⟨Z1459,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1459,Z1459⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6906,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3473,Z7721,Z3473,Z3473⟩⟩,⟨⟨Z631,(R (R Z5018 u56 56) u120 120),Z631,Z631⟩,⟨Z1713,Z5670,Z1713,Z1713⟩,⟨Z2620,Z7074,Z2620,Z2620⟩,Z3663⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u108 108),(R (R Z5870 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2848 u56 56),Z7266,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4734,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5411 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2151 44),Z6812,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩,⟨⟨Z488,(R (R Z4901 u56 56) u120 120),Z488,Z488⟩,⟨Z1553,(R (R Z5529 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2411,Z6939,Z2411,Z2411⟩,⟨Z3524,(R Z7760 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z679,(R Z5063 u84 84),Z679,Z679⟩,⟨(R u114 Z1757 114),Z5715,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2655,Z7112,Z2655,Z2655⟩,Z3727⟩,⟨⟨Z926,(R Z5220 u91 91),Z926,Z926⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6363 u28 28),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u57 Z2943 57),Z7309,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4311 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z992 u28 28),(R (R Z5274 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u110 Z1968 110),Z6718,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z3029 57),Z7404,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4774,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5443 u91 91),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u44 Z2254 44),Z6856,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z553 44),(R Z4953 u91 91),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1614,(R (R Z5595 u56 56) u120 120),Z1614,Z1614⟩,⟨(R (R Z2505 u108 108) u128 128),Z7004,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3589,Z7848,Z3589,Z3589⟩⟩,⟨⟨Z774,(R Z5111 u84 84),Z774,Z774⟩,⟨Z1822,(R (R Z5780 u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z7165,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4441,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R (R Z5314 u90 90) u91 91),Z1056,Z1056⟩,⟨Z2041,Z6749,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R Z5469 u91 91),Z1359,Z1359⟩,⟨(R Z2319 u46 46),Z6888,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3447,Z7677,Z3447,Z3447⟩⟩,⟨⟨(R Z594 u108 108),Z4990,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u1 Z1672 1),Z5637,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2589 114),Z7048,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1838 44),(R (R Z5836 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7221,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z4639 u56 56) u120 120),Z141,Z141⟩,⟨Z1092,(R Z5366 u90 90),Z1092,Z1092⟩,⟨(R Z2105 u43 43),(R Z6783 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7491 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z452,(R (R Z4856 u56 56) u120 120),Z452,Z452⟩,⟨(R Z1470 u30 30),(R Z5504 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z6918,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3498,(R Z7735 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5034,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1725,Z5689,Z1725,Z1725⟩,⟨Z2635,Z7082,Z2635,Z2635⟩,Z3677⟩,⟨⟨Z866,(R (R (R Z5190 u56 56) u84 84) u120 120),Z866,Z866⟩,⟨Z1871,Z6029,Z1871,Z1871⟩,⟨Z2862,Z7281,Z2862,Z2862⟩,Z3883⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4740,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1137 7),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z2180 110),(R Z6829 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩,⟨⟨(R Z492 u90 90),(R Z4914 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1560,Z5541,Z1560,Z1560⟩,⟨Z2425,Z6954,Z2425,Z2425⟩,⟨Z3533,Z7770,Z3533,Z3533⟩⟩,⟨⟨(R u110 Z696 110),(R Z5071 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1766,Z5734,Z1766,Z1766⟩,⟨Z2659,(R Z7128 u28 28),Z2659,Z2659⟩,Z3737⟩,⟨⟨Z942,(R (R Z5232 u56 56) u120 120),Z942,Z942⟩,⟨Z1925,Z6425,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z7337,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4147 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4207,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z5247,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1937,Z6509,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7360 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4748 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u7 Z1146 7),(R Z5426 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2232 107),(R Z6839 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z515 u43 43),(R Z4922 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1574,Z5562,Z1574,Z1574⟩,⟨(R u107 Z2439 107),Z6976,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3551,Z7785,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨Z2665,(R Z7136 u28 28),Z2665,Z2665⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5289 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7416,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4792 u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R u57 Z1248 57),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2259 44),Z6867,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3417,Z7625,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z564 44),(R Z4965 u91 91),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1638,(R (R Z5605 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u57 Z2524 57),Z7022,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3606⟩,⟨⟨(R Z783 u8 8),(R Z5123 u84 84),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u44 Z1827 44),(R (R Z5786 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2740,Z7179,Z2740,Z2740⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4485,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6759,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7458,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4823 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1439,(R Z5483 u91 91),Z1439,Z1439⟩,⟨(R u110 Z2328 110),Z6893,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3455,(R Z7695 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z599,Z5002,Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5651 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7061,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3642⟩,⟨⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R (R Z5850 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2825,Z7242,Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4699 u56 56) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1101 u30 30),(R Z5380 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6799,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,Z7506,Z3318,Z3318⟩⟩,⟨⟨Z461,Z4881,Z461,Z461⟩,⟨Z1487,Z5510,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6926,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3506,(R Z7742 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z654,(R (R Z5048 u56 56) u120 120),Z654,Z654⟩,⟨(R u114 Z1744 114),(R (R Z5702 u56 56) u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2642,Z7096,Z2642,Z2642⟩,Z3694⟩,⟨⟨(R u114 Z897 114),(R Z5208 u91 91),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1894,Z6077,Z1894,Z1894⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7297 u28 28),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4243 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z976,Z5258,Z976,Z976⟩,⟨(R Z1949 u46 46),Z6579,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7383,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z292,(R Z4756 u84 84),Z292,Z292⟩,⟨Z1184,(R Z5432 u91 91),Z1184,Z1184⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6843 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u107 Z523 107),Z4933,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1583,(R (R Z5578 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u44 Z2461 44),(R Z6992 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3568,Z7803,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5090 u84 84) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),Z5764,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2676,Z7146,Z2676,Z2676⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4391,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5296,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6737,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,Z7428,Z3071,Z3071⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4800 u91 91),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5457 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z6873,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨Z3427,(R Z7650 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z577,Z4977,Z577,Z577⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5614 u56 56) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7029,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3611⟩,⟨⟨Z800,(R Z5131 u84 84),Z800,Z800⟩,⟨Z1831,(R (R Z5820 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2757,Z7195,Z2757,Z2757⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4515,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨(R u72 Z2074 72),Z6766,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3233 u64 64),Z7468,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨(R u65 Z1704 65),(R (R Z5660 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z7068,Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R (R Z5866 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2842,Z7259,Z2842,Z2842⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4723 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2128 121),Z6809,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z477,(R (R Z4895 u56 56) u120 120),Z477,Z477⟩,⟨(R (R Z1497 u94 94) u125 125),Z5519,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2404,Z6935,Z2404,Z2404⟩,⟨Z3519,(R Z7752 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5055 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1753,Z5710,Z1753,Z1753⟩,⟨Z2647,Z7101,Z2647,Z2647⟩,Z3710⟩,⟨⟨Z919,(R Z5212 u91 91),Z919,Z919⟩,⟨Z1914,Z6271,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4283 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z5269,Z983,Z983⟩,⟨(R u110 Z1955 110),Z6715,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3019 57),Z7398,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R (R Z5440 u56 56) u91 91) u120 120),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6850,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R (R Z4949 u56 56) u90 90) u120 120),Z548,Z548⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R Z5585 u56 56) u120 120),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R u110 Z2482 110),(R Z6999 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3574,Z7835,Z3574,Z3574⟩⟩,⟨⟨Z761,(R (R Z5100 u84 84) u91 91),Z761,Z761⟩,⟨Z1818,(R (R Z5771 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u114 Z2695 114),Z7158,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4421,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1047,(R (R Z5310 u56 56) u120 120),Z1047,Z1047⟩,⟨Z2031,Z6741,Z2031,Z2031⟩,⟨(R (R Z3119 u122 122) u128 128),Z7438,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z387,(R Z4806 u91 91),Z387,Z387⟩,⟨Z1352,(R Z5463 u91 91),Z1352,Z1352⟩,⟨Z2313,Z6885,Z2313,Z2313⟩,⟨Z3443,Z7673,Z3443,Z3443⟩⟩,⟨⟨Z586,Z4987,Z586,Z586⟩,⟨Z1659,Z5634,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3616⟩,⟨⟨(R u72 Z804 72),(R Z5137 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R u44 Z1835 44),Z5833,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7209,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1086,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1086,Z1086⟩,⟨(R u57 Z2091 57),Z6779,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3255,Z7477,Z3255,Z3255⟩⟩,⟨⟨Z441,Z4847,Z441,Z441⟩,⟨Z1461,(R Z5501 u91 91),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6910,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3475,Z7725,Z3475,Z3475⟩⟩,⟨⟨Z644,Z5019,Z644,Z644⟩,⟨Z1714,Z5671,Z1714,Z1714⟩,⟨Z2623,Z7075,Z2623,Z2623⟩,Z3670⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u108 108),Z5871,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2849 u56 56),Z7267,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨Z247,(R Z4736 u91 91),Z247,Z247⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2161 u46 46),Z6813,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3333,Z7539,Z3333,Z3333⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4906 u84 84) u91 91),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1554,Z5531,Z1554,Z1554⟩,⟨Z2415,Z6940,Z2415,Z2415⟩,⟨Z3525,(R Z7761 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u110 Z682 110),(R Z5066 u84 84),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u114 Z1758 114),(R (R Z5729 u56 56) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2656,Z7121,Z2656,Z2656⟩,Z3729⟩,⟨⟨Z935,(R Z5221 u91 91),Z935,Z935⟩,⟨(R Z1922 u69 69),Z6377,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2944 57),Z7314,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4327 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u28 28),Z5275,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1973 u118 118),Z6720,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),Z7405,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4781 u56 56) u120 120),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1235,(R Z5444 u91 91),Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z6858,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨(R u44 Z555 44),(R Z4959 u91 91),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5597,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7010,Z2507,Z2507⟩,Z3591⟩,⟨⟨Z777,(R (R (R Z5112 u56 56) u84 84) u120 120),Z777,Z777⟩,⟨(R u44 Z1823 44),Z5782,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2719,Z7166,Z2719,Z2719⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4443,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R (R Z5315 u90 90) u91 91),Z1058,Z1058⟩,⟨(R Z2052 u8 8),Z6753,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7451 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4811 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1361,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1361,Z1361⟩,⟨(R Z2320 u46 46),Z6889,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3449,(R Z7688 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z595 u108 108),Z4991,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1689 65),(R (R Z5644 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2590 114),Z7054,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3632⟩,⟨⟨(R u1 Z817 1),(R Z5146 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,(R (R Z5844 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2771 u125 125),Z7222,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3861⟩⟩,⟨⟨⟨Z155,Z4647,Z155,Z155⟩,⟨Z1095,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6787,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7494,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z453,Z4857,Z453,Z453⟩,⟨(R Z1471 u30 30),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z6919,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3500,(R Z7736 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u69 69),Z5037,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1730,(R (R Z5690 u56 56) u120 120),Z1730,Z1730⟩,⟨Z2637,Z7084,Z2637,Z2637⟩,Z3689⟩,⟨⟨Z869,(R (R (R Z5191 u56 56) u84 84) u120 120),Z869,Z869⟩,⟨Z1873,Z6031,Z1873,Z1873⟩,⟨(R (R Z2872 u103 103) u120 120),Z7285,(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4741,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1139 7),(R Z5419 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6831,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3352,(R Z7578 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4916 u84 84),Z493,Z493⟩,⟨Z1564,Z5544,Z1564,Z1564⟩,⟨(R Z2426 u43 43),(R Z6961 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3545,Z7771,Z3545,Z3545⟩⟩,⟨⟨(R Z699 u94 94),(R Z5072 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1768,(R (R Z5735 u56 56) u120 120),Z1768,Z1768⟩,⟨Z2660,(R Z7131 u28 28),Z2660,Z2660⟩,Z3738⟩,⟨⟨Z943,Z5234,Z943,Z943⟩,⟨Z1928,Z6427,Z1928,Z1928⟩,⟨(R u57 Z2948 57),Z7347,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4213,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5251,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1940,Z6511,Z1940,Z1940⟩,⟨(R u121 Z2962 121),Z7364,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u72 Z288 72),Z4749,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u7 Z1148 7),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),(R Z6840 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,(R Z7590 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z517 u43 43),Z4925,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1577,(R (R Z5563 u56 56) u120 120),Z1577,Z1577⟩,⟨(R (R Z2451 u79 79) u103 103),Z6985,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3563,Z7788,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5086 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1789 u43 43),(R (R Z5750 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,Z7138,Z2666,Z2666⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4361 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1028,Z5293,Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z6733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7417,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R u121 Z1279 121),(R Z5452 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2260 44),Z6869,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3422,(R Z7633 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z573,Z4966,Z573,Z573⟩,⟨Z1640,Z5606,Z1640,Z1640⟩,⟨(R u57 Z2525 57),Z7024,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3608⟩,⟨⟨(R u72 Z795 72),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1828,(R (R Z5787 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2741,Z7182,Z2741,Z2741⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4487,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5325 u90 90) u91 91),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2067,Z6762,Z2067,Z2067⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),Z4825,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5485 u56 56) u91 91) u120 120),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u110 Z2330 110),Z6894,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3456,Z7699,Z3456,Z3456⟩⟩,⟨⟨Z602,Z5005,Z602,Z602⟩,⟨(R u65 Z1700 65),Z5652,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7062,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3644⟩,⟨⟨(R u65 Z843 65),(R Z5156 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,(R (R Z5851 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2836,Z7243,Z2836,Z2836⟩,Z3873⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4709 u56 56) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1102 u30 30),(R Z5393 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6800,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,(R Z7512 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z462,Z4884,Z462,Z462⟩,⟨Z1490,Z5511,Z1490,Z1490⟩,⟨(R u110 Z2396 110),Z6927,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3510,(R Z7743 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z657,(R (R Z5051 u56 56) u120 120),Z657,Z657⟩,⟨(R u114 Z1746 114),(R (R Z5705 u56 56) u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2644,(R Z7097 u28 28),Z2644,Z2644⟩,Z3696⟩,⟨⟨(R u114 Z909 114),(R Z5209 u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1897,Z6079,Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z7298,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4263 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,Z5261,Z977,Z977⟩,⟨(R Z1950 u46 46),Z6653,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7386,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4757 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,(R Z5433 u91 91),Z1193,Z1193⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6846 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3378,(R Z7595 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R (R Z4934 u56 56) u120 120),(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),Z5580,(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2463,(R Z6993 u28 28),Z2463,Z2463⟩,⟨Z3569,Z7810,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5095 u84 84) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),(R (R Z5765 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2686,Z7147,Z2686,Z2686⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4409 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R (R Z5304 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z6738 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7434 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R Z4801 u91 91),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5459 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z6876,Z2295,Z2295⟩,⟨Z3428,Z7654,Z3428,Z3428⟩⟩,⟨⟨Z578,Z4978,Z578,Z578⟩,⟨(R (R Z1656 u94 94) u128 128),Z5616,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7038,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3613⟩,⟨⟨(R u72 Z801 72),(R Z5133 u84 84),(R u72 Z801 72),(R u72 Z801 72)⟩,⟨(R u44 Z1832 44),Z5821,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2758,Z7196,Z2758,Z2758⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4543 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1080,(R Z5352 u90 90),Z1080,Z1080⟩,⟨(R (R Z2077 u103 103) u120 120),Z6768,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3234 u64 64),Z7469,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4839,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5492 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2339,Z6899,Z2339,Z2339⟩,⟨Z3471,Z7712,Z3471,Z3471⟩⟩,⟨⟨Z623,Z5014,Z623,Z623⟩,⟨Z1706,Z5665,Z1706,Z1706⟩,⟨Z2617,Z7069,Z2617,Z2617⟩,Z3651⟩,⟨⟨(R u65 Z851 65),(R Z5173 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,(R (R Z5867 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2843,Z7260,Z2843,Z2843⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4727 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5401 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,⟨Z3325,(R Z7525 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z481,(R (R Z4898 u56 56) u120 120),Z481,Z481⟩,⟨(R (R Z1498 u94 94) u125 125),Z5522,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2405,(R Z6936 u28 28),Z2405,Z2405⟩,⟨Z3521,(R Z7754 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5057 u84 84) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u114 Z1754 114),Z5713,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2649,Z7102,Z2649,Z2649⟩,Z3713⟩,⟨⟨Z922,(R Z5215 u91 91),Z922,Z922⟩,⟨(R (R Z1919 u69 69) u103 103),Z6325,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),Z7302,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z5272,Z986,Z986⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4768 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5441 u91 91),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u107 Z2241 107),Z6851,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3385,Z7606,Z3385,Z3385⟩⟩,⟨⟨(R u44 Z550 44),(R Z4950 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z5586,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u110 Z2484 110),Z7002,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3575,Z7842,Z3575,Z3575⟩⟩,⟨⟨Z770,(R (R Z5101 u84 84) u91 91),Z770,Z770⟩,⟨Z1819,Z5772,Z1819,Z1819⟩,⟨Z2700,Z7161,Z2700,Z2700⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4431,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5311 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2032,Z6742,Z2032,Z2032⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7439,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4808 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5466 u91 91),Z1355,Z1355⟩,⟨(R Z2316 u46 46),Z6886,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3445,Z7675,Z3445,Z3445⟩⟩,⟨⟨Z589,(R (R Z4988 u56 56) u120 120),Z589,Z589⟩,⟨(R u1 Z1663 1),(R (R Z5635 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z7044,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩,⟨⟨(R Z807 u79 79),(R Z5138 u84 84),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u44 Z1836 44),Z5834,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7217 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5361 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2100 57),Z6780,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3257,Z7478,Z3257,Z3257⟩⟩,⟨⟨Z446,Z4852,Z446,Z446⟩,⟨Z1464,(R Z5502 u91 91),Z1464,Z1464⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6911,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3491,(R Z7733 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5020,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1717,Z5680,Z1717,Z1717⟩,⟨Z2626,Z7076,Z2626,Z2626⟩,Z3671⟩,⟨⟨Z859,(R (R (R Z5187 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨(R Z1869 u108 108),(R (R Z5872 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2850 u56 56),Z7273,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨Z265,Z4738,Z265,Z265⟩,⟨(R u7 Z1132 7),(R Z5414 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z2167 110),Z6816,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R Z490 u90 90),(R Z4908 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1557,(R (R Z5539 u56 56) u120 120),Z1557,Z1557⟩,⟨(R Z2423 u43 43),Z6941,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3527,(R Z7766 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u110 Z685 110),(R Z5069 u84 84),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1760,Z5730,Z1760,Z1760⟩,⟨Z2657,Z7122,Z2657,Z2657⟩,Z3733⟩,⟨⟨Z938,Z5222,Z938,Z938⟩,⟨(R (R Z1923 u69 69) u103 103),Z6379,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z2945 57),(R Z7322 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4331 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u28 28),Z5276,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7406,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4786 u90 90),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨(R u57 Z1239 57),(R Z5446 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2256 44),Z6861,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3412,Z7618,Z3412,Z3412⟩⟩,⟨⟨Z557,(R Z4962 u91 91),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z7011,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R Z779 u8 8),(R Z5114 u84 84),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1824,(R (R Z5783 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2725,Z7170,Z2725,Z2725⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4459 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R (R Z5316 u90 90) u91 91),Z1067,Z1067⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6754 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7454,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4812 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5471 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u110 Z2323 110),Z6890,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3451,(R Z7691 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z596 u108 108),Z4992,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1692 65),Z5646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2596 114),Z7055,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R Z5147 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z5845,Z1847,Z1847⟩,⟨(R u62 Z2780 62),Z7232,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4661 u56 56) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1097 u30 30),(R Z5371 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2115 121),Z6793,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7495,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z456,Z4861,Z456,Z456⟩,⟨(R Z1472 u30 30),(R (R (R Z5507 u56 56) u91 91) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z6922 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3501,(R Z7739 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5038,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨Z2638,Z7088,Z2638,Z2638⟩,Z3690⟩,⟨⟨Z875,(R Z5192 u84 84),Z875,Z875⟩,⟨Z1876,Z6051,Z1876,Z1876⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z7286,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4744,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1141 7),(R Z5420 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),Z6832,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,Z7581,Z3353,Z3353⟩⟩,⟨⟨Z496,(R Z4917 u84 84),Z496,Z496⟩,⟨Z1565,(R (R Z5548 u56 56) u120 120),Z1565,Z1565⟩,⟨(R Z2427 u43 43),Z6965,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3546,Z7776,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5076 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨Z2661,(R Z7132 u28 28),Z2661,Z2661⟩,Z3739⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z5243,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1930,Z6469,Z1930,Z1930⟩,⟨(R u121 Z2955 121),(R Z7353 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4215,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5254,Z971,Z971⟩,⟨(R Z1945 u46 46),(R Z6545 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2963 121),Z7372,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4751 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1182,(R Z5429 u91 91),Z1182,Z1182⟩,⟨(R u107 Z2234 107),(R Z6841 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z518 u43 43),Z4927,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1578,(R (R Z5569 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,⟨Z3564,Z7789,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5088 u84 84) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1790 u43 43),(R (R Z5751 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2674,Z7139,Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4363 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1030,Z5294,Z1030,Z1030⟩,⟨(R u7 Z1992 7),Z6734,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7418,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4797 u90 90),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u121 Z1280 121),(R Z5453 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2261 44),Z6871,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3424,Z7637,Z3424,Z3424⟩⟩,⟨⟨Z574,Z4974,Z574,Z574⟩,⟨Z1649,Z5607,Z1649,Z1649⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7025,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3609⟩,⟨⟨Z796,(R Z5126 u84 84),Z796,Z796⟩,⟨(R u44 Z1829 44),Z5788,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2743,(R Z7192 u28 28),Z2743,Z2743⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4501 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5326 u90 90) u91 91),Z1076,Z1076⟩,⟨(R u72 Z2069 72),Z6764,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3231,Z7462,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),Z4827,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5489 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,⟨Z3458,Z7705,Z3458,Z3458⟩⟩,⟨⟨Z609,Z5008,Z609,Z609⟩,⟨(R u65 Z1701 65),Z5656,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7063,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3645⟩,⟨⟨(R u65 Z845 65),(R Z5165 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨Z2839,(R Z7252 u28 28),Z2839,Z2839⟩,Z3874⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4711 u56 56) u120 120),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1103,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6801,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨Z467,(R (R Z4886 u56 56) u120 120),Z467,Z467⟩,⟨(R (R Z1495 u94 94) u125 125),Z5516,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,⟨Z3512,(R Z7748 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R u114 Z1750 114),(R (R Z5706 u56 56) u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2645,Z7099,Z2645,Z2645⟩,Z3703⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5210 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1903,(R Z6131 u28 28),Z1903,Z1903⟩,⟨(R u57 Z2936 57),Z7299,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4271 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,(R (R Z5265 u56 56) u120 120),Z980,Z980⟩,⟨Z1951,Z6655,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7387,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4761 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u8 8),(R Z5436 u91 91),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6848,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z546,(R (R Z4937 u90 90) u91 91),Z546,Z546⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5581 u56 56) u120 120),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u44 Z2472 44),(R Z6995 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3570,Z7825,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5097 u84 84) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5766,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2689 u50 50) u56 56),Z7152,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4411 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R (R Z5307 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z7436,Z3106,Z3106⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4802 u91 91),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R Z1312 u28 28),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2308,Z6882,Z2308,Z2308⟩,⟨Z3430,Z7661,Z3430,Z3430⟩⟩,⟨⟨Z580,Z4984,Z580,Z580⟩,⟨(R Z1657 u128 128),Z5628,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2544 121),Z7039,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3614⟩,⟨⟨(R u72 Z802 72),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R u44 Z1833 44),(R (R Z5829 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2761,Z7197,Z2761,Z2761⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4551,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5353 u90 90),Z1082,Z1082⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,⟨(R Z3235 u64 64),Z7474,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z436,Z4842,Z436,Z436⟩,⟨Z1447,(R Z5493 u91 91),Z1447,Z1447⟩,⟨(R Z2347 u125 125),Z6900,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,Z7718,Z3472,Z3472⟩⟩,⟨⟨Z625,Z5017,Z625,Z625⟩,⟨Z1712,(R (R Z5669 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩,Z3661⟩,⟨⟨(R u65 Z853 65),(R Z5174 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),(R (R Z5869 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2847 u56 56),Z7265,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4733 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2140 44),Z6811,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3326,(R Z7529 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z487 u90 90),Z4899,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1499 u125 125),Z5525,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2409,Z6938,Z2409,Z2409⟩,⟨Z3522,(R Z7757 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5062 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u114 Z1755 114),(R (R Z5714 u56 56) u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2651,Z7106,Z2651,Z2651⟩,Z3715⟩,⟨⟨Z924,(R (R (R Z5219 u56 56) u91 91) u120 120),Z924,Z924⟩,⟨(R (R Z1920 u69 69) u103 103),Z6327,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z2941 57),Z7307,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,Z5273,Z989,Z989⟩,⟨(R u110 Z1961 110),Z6717,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z3022 57),(R Z7401 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4773,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u72 Z1222 72),(R Z5442 u91 91),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u44 Z2253 44),Z6854,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3386,Z7607,Z3386,Z3386⟩⟩,⟨⟨Z551,(R Z4952 u91 91),Z551,Z551⟩,⟨Z1606,Z5594,Z1606,Z1606⟩,⟨(R u110 Z2495 110),Z7003,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩,⟨⟨Z771,(R Z5102 u84 84),Z771,Z771⟩,⟨(R u44 Z1820 44),Z5773,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u114 Z2706 114),Z7162,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4439,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5313 u90 90) u91 91),Z1054,Z1054⟩,⟨Z2035,Z6743,Z2035,Z2035⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7447 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4809 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5468 u91 91),Z1358,Z1358⟩,⟨(R Z2318 u46 46),Z6887,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3446,Z7676,Z3446,Z3446⟩⟩,⟨⟨Z593,Z4989,Z593,Z593⟩,⟨(R u1 Z1666 1),Z5636,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7046,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩,⟨⟨Z811,(R Z5141 u84 84),Z811,Z811⟩,⟨Z1837,(R (R Z5835 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2769 u118 118) u125 125),Z7220,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4587,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1089,(R Z5363 u90 90),Z1089,Z1089⟩,⟨(R u57 Z2102 57),Z6782,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7481,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z450,Z4854,Z450,Z450⟩,⟨(R Z1469 u30 30),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6912,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3495,(R Z7734 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5033 u56 56) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1723,(R (R Z5684 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2632,Z7077,Z2632,Z2632⟩,Z3675⟩,⟨⟨Z864,(R Z5188 u84 84),Z864,Z864⟩,⟨(R Z1870 u108 108),(R Z5991 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2851,Z7278,Z2851,Z2851⟩,Z3882⟩⟩,⟨⟨⟨Z267,Z4739,Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6823,Z2171,Z2171⟩,⟨Z3341,(R Z7568 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),(R Z4909 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1558,Z5540,Z1558,Z1558⟩,⟨(R Z2424 u43 43),Z6953,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩,⟨⟨(R u110 Z691 110),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨Z2658,Z7123,Z2658,Z2658⟩,Z3735⟩,⟨⟨Z940,Z5231,Z940,Z940⟩,⟨Z1924,(R Z6411 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7326,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4339 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u28 28),Z5285,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1984 7),Z6729,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z7412,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R Z4788 u90 90),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R u57 Z1242 57),(R Z5447 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2257 44),Z6863,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3413,Z7621,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5603,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z7016,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3595⟩,⟨⟨(R Z780 u8 8),(R Z5115 u84 84),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1825,Z5784,Z1825,Z1825⟩,⟨Z2731,Z7172,Z2731,Z2731⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5320 u90 90) u91 91),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z2054 u8 8) u56 56),Z6755,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7455,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4813,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5472 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2325 110),(R Z6891 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3452,(R Z7692 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4999 u56 56) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1694 65),(R (R Z5647 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2602 114),(R Z7058 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3635⟩,⟨⟨(R u1 Z825 1),(R Z5153 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R (R Z5847 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u62 Z2781 62),Z7240,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4663 u56 56) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1098 u30 30),(R Z5375 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6796 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3263 u125 125),Z7496,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z459,(R (R Z4865 u56 56) u120 120),Z459,Z459⟩,⟨Z1484,(R Z5508 u91 91),Z1484,Z1484⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6924,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3503,(R Z7740 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z652,(R (R Z5039 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1735 u50 50),Z5692,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2639,Z7089,Z2639,Z2639⟩,Z3691⟩,⟨⟨Z881,(R (R Z5193 u90 90) u91 91),Z881,Z881⟩,⟨Z1879,Z6059,Z1879,Z1879⟩,⟨(R (R (R Z2875 u87 87) u103 103) u120 120),Z7293,(R (R (R Z2875 u87 87) u103 103) u120 120),(R (R (R Z2875 u87 87) u103 103) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R Z271 u8 8),Z4746,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u7 Z1143 7),(R Z5421 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2228 107),Z6833,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨Z499,(R (R (R Z4918 u56 56) u84 84) u120 120),Z499,Z499⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z6966,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5077 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1777,(R (R Z5744 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2663,(R Z7134 u28 28),Z2663,Z2663⟩,Z3741⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5244 u56 56) u120 120),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1931,Z6471,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7356 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4191 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34212 ok34212)
