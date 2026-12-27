import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40511 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 59926672416805) (lf 1867876) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 8855491114249139077204) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 8559964867118130970636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 16577454263) (lf 8634103141776224976940) (lf 16577454263) (lf 16577454263)) (node (lf 14564384919) (lf 1130494775062216712) (lf 14564384919) (lf 14564384919)) (node (lf 131407411994799) (lf 8560172040397571784730) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 102815008792731) (lf 8855355975473992138780) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231053472) (lf 9150539925943575281722) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510321755) (lf 1130531060557086752) (lf 6510321755) (lf 6510321755)) (node (lf 1693419988264583272) (lf 1044926379995037734) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 123705863938193) (lf 123157785346106) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852041) (lf 119860189937736) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772459235) (lf 5682272789415183171592) (lf 15772459235) (lf 15772459235)) (node (lf 3326223) (lf 8560289168072744091736) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 7822257251347178405932) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 128657222615126) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 109412288176133265261609002) (lf 7453340366678639755276) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 6862963500321660567580) (lf 9731940489) (lf 9731940489)) (node (lf 94905178115550791936065562) (lf 8855274924974350483510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901719) (lf 137998104821772) (lf 8120901719) (lf 8120901719)) (node (lf 132507192107241) (lf 8191210140623480274976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537319477275) (lf 8634058096983858167836) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505183301) (lf 128655343566906) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 1130525563401519142) (lf 15101304989) (lf 15101304989)) (node (lf 2056411) (lf 8781695107665167712298) (lf 2056411) (lf 2056411))) (node (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 116561923440716) (lf 58829979623499) (lf 58829979623499)) (node (lf 107598678076771388835266596) (lf 720650712538939400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522845))) (node (node (node (lf 13422895236) (lf 3359083) (lf 13422895236) (lf 13422895236)) (node (lf 16040583343) (lf 7822320301741961707564) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 136354072559706) (lf 14698569875) (lf 14698569875)) (node (lf 7315742797) (lf 6493974572352735019030) (lf 7315742797) (lf 7315742797))) (node (node (lf 14295474323) (lf 100066027552796) (lf 14295474323) (lf 14295474323)) (node (lf 11732417495893935505438) (lf 117659958689846) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136903762043081) (lf 1130507970141470742) (lf 136903762043081) (lf 136903762043081)) (node (lf 974899) (lf 8781695102167609573408) (lf 974899) (lf 974899))) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 117660629778496) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025162959) (lf 1130525564072607792) (lf 123710025162959) (lf 123710025162959)) (node (lf 17249018081) (lf 7969876249829001691198) (lf 17249018081) (lf 17249018081))) (node (node (lf 126455515504802) (lf 131955086458956) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053962173398221003) (lf 8855464088253328293964) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638257891) (lf 765686708812726280) (lf 15638257891) (lf 15638257891)) (lf 3260715))) (node (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 8855392013067104190508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990910679573217476) (lf 9150666053121420951658) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 15906676909) (lf 8191210135125922136086) (lf 15906676909) (lf 15906676909))) (node (node (lf 117659959279767) (lf 8043645193033766928412) (lf 117659959279767) (lf 117659959279767)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 50033349713947) (lf 1130525562596212762) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023543) (lf 1044942872669356068) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (node (lf 15503843523) (lf 7822338331533634011208) (lf 15503843523) (lf 15503843523)) (node (lf 12986944727638820388896) (lf 118755510911056) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3482023) (lf 1071964470836330564) (lf 3482023) (lf 3482023))) (node (node (lf 129205167055019) (lf 136353804124246) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114897932) (lf 117661971955796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273498697) (lf 972852292208951304) (lf 57731273498697) (lf 57731273498697)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 1884262) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695947) (lf 131955623329876) (lf 1695947) (lf 1695947)) (node (lf 1117020816129425608) (lf 909804095509135372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113261375897744) (lf 105563585773596) (lf 113261375897744) (lf 113261375897744)) (node (lf 105015642742935) (lf 126455380754476) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 1130511267736879112) (lf 14967038103) (lf 14967038103)) (node (lf 1080995317645164718) (lf 999887084515000352) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120409073885339) (lf 8043735265026314502172) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 117660227125306) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 138000520839204) (lf 6510321749) (lf 6510321749)) (node (lf 17249018103) (lf 7010555475006696325162) (lf 17249018103) (lf 17249018103))) (node (node (lf 1008894837821505680) (lf 131953878499386) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012101) (lf 126457259802696) (lf 15638012101) (lf 15638012101)) (node (lf 15504007363) (lf 675614716265152520) (lf 15504007363) (lf 15504007363)) (lf 3424537))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 8633913990591875072044) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 131407411962059) (lf 882782498147827724) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456905) (lf 8043555121041219354652) (lf 11879456905) (lf 11879456905)) (node (lf 137451504222362) (lf 105565330604086) (lf 137451504222362) (lf 137451504222362)) (node (lf 66526426865737) (lf 1130507969470382092) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303419363505) (lf 7969876233336327274528) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10478164998020239958028) (lf 8412724189696705167388) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342723) (lf 8265060184905422045248) (lf 112713432342723) (lf 112713432342723)) (node (lf 8265136760400524181660) (lf 1130507971483648042) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 893021) (lf 8560145030894435418160) (lf 893021) (lf 893021))) (node (node (lf 10773348923200854310916) (lf 126457259802696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094859710530) (lf 117661435084876) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 130307766132933) (lf 8781370829800298774536) (lf 130307766132933) (lf 130307766132933)) (lf 3293473))) (node (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215908654132681342992) (lf 8043699245025388494892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308438262711230546) (lf 128657893703776) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 7584194605) (lf 8781370837496880168982) (lf 7584194605) (lf 7584194605))) (node (node (lf 1745053) (lf 7896044218846057807900) (lf 1745053) (lf 1745053)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008925627905638600) (lf 1130525562327777302) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 679987) (lf 1044928579017981988) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 116559775957036) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 8412724209487914467392) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926708973726) (lf 138001460625470) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 17248821441) (lf 909831583702794302) (lf 17248821441) (lf 17248821441))) (node (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 8855473095452583051340) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777063) (lf 7231916385199915925512) (lf 131407277777063) (lf 131407277777063)) (lf 3522861))) (node (node (node (lf 774704907479523460) (lf 3473785) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1080969475564863632) (lf 9150548925446248644652) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65427317907479) (lf 137997837049864) (lf 65427317907479) (lf 65427317907479)) (node (lf 62129856929895) (lf 7969876227838769135638) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972959241) (lf 9150449837458353291292) (lf 5972959241) (lf 5972959241)) (node (lf 1441187619047702576) (lf 8486367067296275890234) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610379350171) (lf 1130494776672829472) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 1044953867785797668) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (node (lf 126457663258818) (lf 8486421118188385828936) (lf 126457663258818) (lf 126457663258818)) (node (lf 141302345441441) (lf 1130525566756962392) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 8560289157077627813956) (lf 3293449) (lf 3293449))) (node (node (lf 1053944579064430763) (lf 131956025983066) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 121509793849485) (lf 9150566961834990714964) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642341) (lf 8781623031379431981064) (lf 66528037642341) (lf 66528037642341)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 129754184655018) (lf 136355548954736) (lf 129754184655018) (lf 129754184655018)) (node (lf 1958095) (lf 8412724221582542372950) (lf 1958095) (lf 1958095)) (node (lf 61030211084363) (lf 7969759128750899150860) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288473613) (lf 119857237147676) (lf 3288473613) (lf 3288473613)) (node (lf 2040001) (lf 131952938975276) (lf 2040001) (lf 2040001)) (node (lf 48934106603593) (lf 1130525561388253192) (lf 48934106603593) (lf 48934106603593)) (node (lf 62129856913489) (lf 7010555469509138186272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120409073868947) (lf 8634031075386093895708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1728707) (lf 9150566947541339553850) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 138003608223780) (lf 6241820701) (lf 6241820701)) (node (lf 17249018073) (lf 7231979454286396899370) (lf 17249018073) (lf 17249018073))) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 15638012041) (lf 136352864600136) (lf 15638012041) (lf 15638012041)) (node (lf 8634112179769926238370) (lf 5903651732698609958920) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 7527136367765052981292) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 123159932829786) (lf 14430150867) (lf 14430150867)) (node (lf 9224444023324234498250) (lf 8781559983183671934988) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1812127763) (lf 8633850931400998748188) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 112162400469046) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 1130534357749841932) (lf 6510288969) (lf 6510288969)) (node (lf 9445818464107210014896) (lf 7969903254934091546656) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10537361549) (lf 123155772080156) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 8265096213702441074752) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034719) (lf 1130525563669954602) (lf 53332690034719) (lf 53332690034719)) (node (lf 2105595) (lf 7969903263730184568880) (lf 2105595) (lf 2105595))) (node (node (lf 1324114368627269666) (lf 1638472) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 120410416455883) (lf 8855419052257054507084) (lf 120410416455883) (lf 120410416455883)) (node (lf 129757741859012) (lf 882780298319003656) (lf 129757741859012) (lf 129757741859012)) (lf 3309861))) (node (node (node (lf 9887797121270329483268) (lf 3457393) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 106114751783085) (lf 8855355984270085161004) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 9150639028225121796196) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177963) (lf 972859988789985302) (lf 16175177963) (lf 16175177963))) (node (node (lf 5838921751) (lf 8486340029205837201436) (lf 5838921751) (lf 5838921751)) (node (lf 105015911309487) (lf 8634112154473037873206) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117015867454554312) (lf 137999044345882) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2023635) (lf 972874282441244708) (lf 2023635) (lf 2023635))) (node (node (lf 6375858207) (lf 125355869110316) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 123158187999296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 1130531062570352702) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 8191327250706466537534) (lf 3219847) (lf 3219847))) (node (node (lf 10994736881380318601250) (lf 128657088397396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551710789) (lf 128656551526476) (lf 59928551710789) (lf 59928551710789)) (node (lf 15504007335) (lf 7969849198544423469064) (lf 15504007335) (lf 15504007335)) (lf 3309873))) (node (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638307680279) (lf 8855419034664868462636) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856315822102) (lf 138000521404464) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 13503521126143666798638) (lf 1044917583902015510) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50029859676187) (lf 109961632350236) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953575601) (lf 105565599039546) (lf 12953575601) (lf 12953575601)) (node (lf 122610245001371) (lf 1130500274231050272) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130775) (lf 7453250308979743342630) (lf 16712130775) (lf 16712130775))) (node (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646665) (lf 8265096218100487585864) (lf 1646665) (lf 1646665)) (node (lf 1153045214564941984) (lf 630578717038575624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260685) (lf 8560262138778398425162) (lf 3260685) (lf 3260685))) (node (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 8634085149367948017748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132506789404901) (lf 675616912335618060) (lf 132506789404901) (lf 132506789404901)) (lf 3522881)))) (node (node (node (node (lf 106663500726404) (lf 3391835) (lf 106663500726404) (lf 106663500726404)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 125358687682646) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076801067) (lf 792710505600253964) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957257) (lf 128653330300956) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115739) (lf 7527109351664846848054) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769431) (lf 1130488178260787212) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129454063665) (lf 8560081971703559094304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983818403986) (lf 9150548916650155622428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1613893) (lf 125356808634426) (lf 1613893) (lf 1613893)) (node (lf 14832853197) (lf 1130507971215212582) (lf 14832853197) (lf 14832853197)) (node (lf 1007723) (lf 8781559999676346351658) (lf 1007723) (lf 1007723))) (node (node (lf 3422871587) (lf 128655746220096) (lf 3422871587) (lf 3422871587)) (node (lf 128107668906121) (lf 8486457149184428113996) (lf 128107668906121) (lf 128107668906121)) (node (lf 57731139018789) (lf 6493974564656153624584) (lf 57731139018789) (lf 57731139018789)) (lf 3375389))) (node (node (node (lf 110510650499205) (lf 3539301) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226795) (lf 8486367059599694495788) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 8855491117547673960538) (lf 14698602707) (lf 14698602707)) (node (lf 9224444022773874507946) (lf 8560262104693537964044) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403111059) (lf 6863008536317934354460) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 8412679167994082541622) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 1130494776001740822) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153054011597586608) (lf 8191327234213792120864) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14832345229) (lf 128653330300956) (lf 14832345229) (lf 14832345229)) (node (lf 112713432342661) (lf 8855392024062220468288) (lf 112713432342661) (lf 112713432342661)) (node (lf 12913148743045081579550) (lf 1130514568956166192) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 2105565) (lf 8781623053369664536624) (lf 2105565) (lf 2105565))) (node (node (lf 127005338427555) (lf 123158993305676) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314784459) (lf 8634085144969901506636) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029808365607) (lf 747672310303211528) (lf 61029808365607) (lf 61029808365607)) (lf 3260711))) (node (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607917) (lf 8043735273822407524396) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 8855491124144743727206) (lf 14295916741) (lf 14295916741)) (node (lf 16175177957) (lf 7010555464011580047382) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782210711) (lf 102265050841116) (lf 118209782210711) (lf 118209782210711)) (node (lf 864796144299327646) (lf 131953610063926) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 51133398212635) (lf 1130507970409906202) (lf 51133398212635) (lf 51133398212635)) (node (lf 137455464104146) (lf 972881979022753828) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 14966595743) (lf 136350985551916) (lf 14966595743) (lf 14966595743)) (node (lf 15503794371) (lf 9150639008433912496192) (lf 15503794371) (lf 15503794371)) (node (lf 53332287299617) (lf 1130522267282505802) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293443) (lf 8560199085085080240196) (lf 3293443) (lf 3293443))) (node (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 8412679184486756958292) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266394278) (lf 7969876220142187741192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491))) (node (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 65425170161687) (lf 8634085127377715462188) (lf 65425170161687) (lf 65425170161687)) (node (lf 14967054551) (lf 1130485978969063432) (lf 14967054551) (lf 14967054551)) (node (lf 132507192090799) (lf 8781695096670051434518) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10404224882845128286226) (lf 8265060165114212745244) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953460897) (lf 7896161328929044070458) (lf 12953460897) (lf 12953460897)) (node (lf 9224371956933029609626) (lf 137999447359520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 882796791798988838) (lf 16577650871) (lf 16577650871))) (node (node (lf 106113677910173) (lf 112162668904506) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745221) (lf 9150548940839411433544) (lf 57730333745221) (lf 57730333745221)) (node (lf 6913040483) (lf 7453115184498247565320) (lf 6913040483) (lf 6913040483)) (node (lf 3211535) (lf 1071975465952673872) (lf 3211535) (lf 3211535))) (node (node (lf 33538124898341) (lf 1835104) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062970472097415308) (lf 9150611997831264501844) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132506789404873) (lf 7231799293808627335180) (lf 132506789404873) (lf 132506789404873)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 128658296356966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6375989323) (lf 9150639019429028773972) (lf 6375989323) (lf 6375989323)) (node (lf 136905372803273) (lf 6125039685380314759180) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 12282290327) (lf 8855464070661142249516) (lf 12282290327) (lf 12282290327)) (node (lf 14967038163) (lf 1130496974085505032) (lf 14967038163) (lf 14967038163)) (node (lf 1080995317913796814) (lf 909811792493494298) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 6241869909) (lf 1130534359092019232) (lf 6241869909) (lf 6241869909)) (node (lf 1693419988264583256) (lf 8560262118987189125158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123708011454621) (lf 125356808634426) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874249) (lf 9150593976835685220424) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635)) (node (lf 3211543) (lf 8781695132953935151192) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3293535) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8043618180232095678508) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 9150666042126304673878) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 109412288167125515646877738) (lf 855760900383555596) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10805715085) (lf 7084324429206577840156) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192107185) (lf 8560145022098342395936) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51129237069837) (lf 8855419025868775440412) (lf 51129237069837) (lf 51129237069837)) (node (lf 55531042054213) (lf 131953878499386) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 2056379) (lf 7231979457584931782704) (lf 2056379) (lf 2056379))) (node (node (lf 124256223805603) (lf 117661166649416) (lf 124256223805603) (lf 124256223805603)) (node (lf 58829979639883) (lf 8043744298613848326220) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307766132963) (lf 7969714090555602108424) (lf 130307766132963) (lf 130307766132963)) (lf 3178785))) (node (node (node (lf 13422952585) (lf 3391851) (lf 13422952585) (lf 13422952585)) (node (lf 8781505959783715651750) (lf 8633977040986658373676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 8855464099248444571744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7315742765) (lf 7010483406417541988374) (lf 7315742765) (lf 7315742765))) (node (node (lf 1745043) (lf 7084387479601361141788) (lf 1745043) (lf 1745043)) (node (lf 11732417495893667069982) (lf 8412697182392592056374) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622493385) (lf 1130514567211335702) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007715) (lf 855777391849848868) (lf 1007715) (lf 1007715))) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 8265123235300205346880) (lf 117111747289221) (lf 117111747289221)) (node (lf 122610245099727) (lf 1130534360165761072) (lf 122610245099727) (lf 122610245099727)) (node (lf 17249018049) (lf 8191237178713918963774) (lf 17249018049) (lf 17249018049))) (node (node (lf 126456052375714) (lf 136353133035596) (lf 126456052375714) (lf 126456052375714)) (node (lf 1053962173263995074) (lf 9150611993433217990732) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 128108608643239) (lf 7969759126551875895304) (lf 128108608643239) (lf 128108608643239)) (lf 3309867))) (node (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 9150539918246993887276) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 131957099724906) (lf 1761367) (lf 1761367)) (node (lf 15906480301) (lf 8560145016600784257046) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214780937) (lf 8412580074508629049372) (lf 2214780937) (lf 2214780937)) (node (lf 35738356260913) (lf 7896071256936496496698) (lf 35738356260913) (lf 35738356260913)) (node (lf 104576584825608357357961290) (lf 1130531060154433562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 118753162035236) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 15503909059) (lf 7896125307828606435400) (lf 15503909059) (lf 15503909059)) (node (lf 123710025179297) (lf 138003205521488) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 8191327254005001420868) (lf 3514795) (lf 3514795))) (node (node (lf 129205167022243) (lf 1753174) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 8265123246295321624660) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 1044909887320621064) (lf 66528037642343) (lf 66528037642343)) (lf 3309887)))) (node (node (node (node (lf 1161964990027153412) (lf 3490133) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 130303739125901) (lf 131957099724906) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 136353669906516) (lf 14966972619) (lf 14966972619)) (node (lf 1117024664621465800) (lf 972854491231846412) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1187857) (lf 112160655638556) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 8855491092258906521644) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 1130514566271811592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1076488969238724782) (lf 1044923081459793952) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 102815008776339) (lf 8265096193911231774748) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 8265123232001670463546) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 138001460477988) (lf 6510321741) (lf 6510321741)) (node (lf 16712130793) (lf 7231916403891613597738) (lf 16712130793) (lf 16712130793))) (node (node (lf 1008911880453079196) (lf 136351925076026) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490495625) (lf 9150639012831959007304) (lf 13490495625) (lf 13490495625)) (node (lf 15504007331) (lf 7969669054559328321544) (lf 15504007331) (lf 15504007331)) (lf 3490073))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 8855274919476792344620) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 8634085152666482901082) (lf 5704933395) (lf 5704933395)) (node (lf 131407411962027) (lf 7969876222341210996748) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879587985) (lf 8264916049926136627228) (lf 11879587985) (lf 11879587985)) (node (lf 4362575931) (lf 109963377180726) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 1130514566540247052) (lf 5973385289) (lf 5973385289)) (node (lf 132507057856689) (lf 8191237162221244547104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805813403) (lf 8634085118581622439964) (lf 10805813403) (lf 10805813403)) (node (lf 117111478853827) (lf 112163071557696) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 1130514568553513002) (lf 1826911) (lf 1826911)) (node (lf 892989) (lf 882802289357127728) (lf 892989) (lf 892989))) (node (node (lf 1315106069256880132) (lf 128656283091016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328519692063703115) (lf 8265123241897275113548) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1062977070778040516) (lf 765686706262540296) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178789))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 8265060173910305767468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308436063486623812) (lf 131956428636256) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7315693645) (lf 765694402843934742) (lf 7315693645) (lf 7315693645))) (node (node (lf 1745029) (lf 8043618171436002656284) (lf 1745029) (lf 1745029)) (node (lf 106115691405471) (lf 9150593966940080570422) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454570708) (lf 1130531059885998102) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 111830139851395718072385586) (lf 855780690384781348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375596059) (lf 117659287601196) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 8634085138372831739968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1008928926708908190) (lf 1130522266477199422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1157561459784024256) (lf 972881979022901310) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 59928820162635) (lf 126457528238156) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 792708306576998408) (lf 16577798375) (lf 16577798375)) (lf 3178801))) (node (node (node (lf 918820095555379332) (lf 3506553) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959873587) (lf 117659287601196) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856315822162) (lf 137998776573974) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 62129856929871) (lf 8560172038198548529174) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 153937533730838) (lf 105563585773596) (lf 153937533730838) (lf 153937533730838)) (node (lf 1441187619047702560) (lf 8633941019886220738618) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 121510733439131) (lf 1130496975696117792) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798647) (lf 1071975465952673828) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830175) (lf 125356540198966) (lf 6509830175) (lf 6509830175)) (node (lf 126458200129730) (lf 9150503904843137646664) (lf 126458200129730) (lf 126458200129730)) (node (lf 1153045214564942040) (lf 1130531064717836382) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 8781695121958818873412) (lf 3178765) (lf 3178765))) (node (node (lf 1053944578930204834) (lf 136354072559706) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886871693) (lf 119860995244116) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454227529) (lf 8560289124092278980616) (lf 62129454227529) (lf 62129454227529)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907596) (lf 1966192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 8855446079352376918102) (lf 16040845519) (lf 16040845519)) (node (lf 61030211084331) (lf 8560054939110678544396) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (node (lf 16644571318) (lf 136350985551916) (lf 16644571318) (lf 16644571318)) (node (lf 66526426882133) (lf 1130531058946473992) (lf 66526426882133) (lf 66526426882133)) (node (lf 62129856913457) (lf 792721500716531744) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402579759250) (lf 8855392004271011168284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1859779) (lf 119859250413626) (lf 1859779) (lf 1859779)) (node (lf 6241755165) (lf 138004682096676) (lf 6241755165) (lf 6241755165)) (node (lf 16712016089) (lf 7453340383171314171946) (lf 16712016089) (lf 16712016089))) (node (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906181) (lf 8043735291414593568844) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 693629114774667272) (lf 1876069) (lf 1876069)) (lf 3244315))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 7822284272944942678060) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 9150612001129799385178) (lf 14698586323) (lf 14698586323)) (node (lf 9224444023324234498218) (lf 972854491232206860) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1237139) (lf 8855211860285916020764) (lf 1237139) (lf 1237139)) (node (lf 4362575901) (lf 8412670160794827784246) (lf 4362575901) (lf 4362575901)) (node (lf 8120967257) (lf 1130488178931875862) (lf 8120967257) (lf 8120967257)) (node (lf 1085498367919587504) (lf 972865486348484640) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14832345243) (lf 125354795368476) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182403) (lf 8412670166292385923136) (lf 125908377182403) (lf 125908377182403)) (node (lf 105784551419033653416149022) (lf 1130531061228175402) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056429) (lf 972874282441506864) (lf 2056429) (lf 2056429))) (node (node (lf 1324114369164197927) (lf 116561923440716) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 129757943210180) (lf 972852292208590856) (lf 129757943210180) (lf 129757943210180)) (lf 3162407))) (node (node (node (lf 9887797121271134789636) (lf 3482023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 132503030849709) (lf 9150503889449974857772) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368595) (lf 128658162139236) (lf 14564368595) (lf 14564368595)) (node (lf 15906726117) (lf 1044917583901655062) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256777044239291965458) (lf 8633913981795782049820) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015911309471) (lf 9150620988537844842550) (lf 105015911309471) (lf 105015911309471)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 1044931877552914468) (lf 2056419) (lf 2056419))) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 8855464081656258527296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018385) (lf 1130534361105285182) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 8560262132181328658494) (lf 3227907) (lf 3227907))) (node (node (lf 96218878664867) (lf 131955623329876) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 131955086458956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 8560145008904202862600) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (node (lf 30239992635415) (lf 9150566939844758159404) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110882003) (lf 138002266234954) (lf 122610110882003) (lf 122610110882003)) (node (lf 13503521126143398363182) (lf 8191327228716233981974) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50029725442067) (lf 7822338307344378200092) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575585) (lf 109963645616186) (lf 12953575585) (lf 12953575585)) (node (lf 120410684874907) (lf 855771897982861344) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130743) (lf 7231979452087373643814) (lf 16712130743) (lf 16712130743))) (node (node (lf 4362346513) (lf 136351656640566) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852101) (lf 9150539933640156676168) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153045214564909216) (lf 6272523563778688778248) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 8781650089261079969866) (lf 3293453) (lf 3293453))) (node (node (lf 33538393350187) (lf 128657893703776) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062962225558880396) (lf 8855446078252865290324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835916005) (lf 6272568601973985820684) (lf 136904835916005) (lf 136904835916005)) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 9150621006130030886998) (lf 62128917192777) (lf 62128917192777)) (node (lf 61030076604459) (lf 7969786150348663422988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 8043618185729653817398) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 720652914045222924) (lf 6510288983) (lf 6510288983)) (node (lf 13577312605488510992464) (lf 8781442900588476366880) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55530505150531) (lf 126456320278586) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (node (lf 1007707) (lf 1044928579018293290) (lf 1007707) (lf 1007707))) (node (node (lf 6644097059) (lf 136352327729216) (lf 6644097059) (lf 6644097059)) (node (lf 1044953874296242312) (lf 8634031101774372962380) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 59930162274341) (lf 7010483398720960593928) (lf 59930162274341) (lf 59930162274341)) (lf 3391773))) (node (node (node (lf 9664798852) (lf 3359079) (lf 9664798852) (lf 9664798852)) (node (lf 16040452267) (lf 8633941012189639344172) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 9150639022727563657306) (lf 14430134467) (lf 14430134467)) (node (lf 1941613) (lf 5903651740395191353366) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 7084369465202851627036) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 8486466144289054965814) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043093) (lf 1130496975025029142) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007735) (lf 8560262115688654241824) (lf 1007735) (lf 1007735))) (node (node (lf 990879889489084556) (lf 131951865233436) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377215173) (lf 9150539929242110165056) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025195735) (lf 96765278289968) (lf 123710025195735) (lf 123710025195735)) (node (lf 1941725) (lf 8781650074967428808752) (lf 1941725) (lf 1941725))) (node (node (lf 127005875298467) (lf 125358016593996) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 8855446073854818779212) (lf 129207314768067) (lf 129207314768067)) (node (lf 65428391780391) (lf 7969741112153366380552) (lf 65428391780391) (lf 65428391780391)) (lf 3309863))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 8265096202707324796972) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832836821) (lf 128658296356966) (lf 14832836821) (lf 14832836821)) (node (lf 16175177933) (lf 7969786155846221561878) (lf 16175177933) (lf 16175177933))) (node (node (lf 100066162565266) (lf 7527136358968959959068) (lf 100066162565266) (lf 100066162565266)) (node (lf 864796144299262110) (lf 136351656640566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909905995) (lf 1130514567479771162) (lf 52232909905995) (lf 52232909905995)) (node (lf 991349) (lf 999903577189629988) (lf 991349) (lf 991349))) (node (node (lf 10671579287) (lf 1409068) (lf 10671579287) (lf 10671579287)) (node (lf 14430101705) (lf 128655746220096) (lf 14430101705) (lf 14430101705)) (node (lf 12986944728738600517712) (lf 1130525565817438282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 972885277557784644) (lf 3318163) (lf 3318163))) (node (node (lf 129204227498147) (lf 123159664394326) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388872717) (lf 8486466160781729382484) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 1216014783430770704) (lf 3473789) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11437512784544503578646) (lf 8855446056262632734764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653084887) (lf 1130488177992351752) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192058063) (lf 7010483408616565243930) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10404368998033204142098) (lf 8412634117704157593628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 17248559281) (lf 8043735281518988918842) (lf 17248559281) (lf 17248559281)) (node (lf 9224362949183415074970) (lf 972865488697360416) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1117028512710705334) (lf 7969876236634862157862) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 123705863954589) (lf 116560715481146) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166948361) (lf 117661166649416) (lf 48933166948361) (lf 48933166948361)) (node (lf 7181475939) (lf 630578719991365640) (lf 7181475939) (lf 7181475939)) (node (lf 3244303) (lf 1044957166320730192) (lf 3244303) (lf 3244303))) (node (node (lf 24741897609229) (lf 126459138850916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 7453160222693544607756) (lf 136904835915977) (lf 136904835915977)) (lf 3457357))))) (node (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 131956831289446) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731147) (lf 128657088397396) (lf 7449731147) (lf 7449731147)) (node (lf 1117024664621465828) (lf 7969714092754625363980) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 16577388711) (lf 9150611975841031946284) (lf 16577388711) (lf 16577388711)) (node (lf 14430134423) (lf 1130500272620437512) (lf 14430134423) (lf 14430134423)) (node (lf 1080995317913796782) (lf 8560262112390119358490) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 102814874558611) (lf 112160655638556) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 8043744288718243676218) (lf 5033730115) (lf 5033730115)) (node (lf 6241869901) (lf 137999849668644) (lf 6241869901) (lf 6241869901)) (node (lf 1693419988130267224) (lf 8781623047872106397734) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 123708011454609) (lf 126456320278586) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745161) (lf 123158724870216) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 8412553061706957799468) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 130307900334251) (lf 7969849200743446724620) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 11879456909) (lf 7527046286976412385308) (lf 11879456909) (lf 11879456909)) (node (lf 137451705688234) (lf 7379562420672666271798) (lf 137451705688234) (lf 137451705688234)) (node (lf 66526963769429) (lf 1130496974353940492) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303419363561) (lf 8781505950983259668512) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10478020867438799962124) (lf 9150566931048665137180) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 55531042086981) (lf 136351925076026) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 1130534359494672422) (lf 14832803997) (lf 14832803997)) (node (lf 1007725) (lf 855780691592855600) (lf 1007725) (lf 1007725))) (node (node (lf 55528357404677) (lf 123158724870216) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979607107) (lf 8265105227498765598796) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108474425541) (lf 8191075019440519381000) (lf 128108474425541) (lf 128108474425541)) (lf 3211553))) (node (node (node (lf 109960827576452) (lf 3441003) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 109962706092076) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 125359358771296) (lf 1744981) (lf 1744981)) (node (lf 7584194661) (lf 7231844335302459260950) (lf 7584194661) (lf 7584194661))) (node (node (lf 1286277) (lf 7527109337371195686940) (lf 1286277) (lf 1286277)) (node (lf 11732412989545260630046) (lf 8486484158687564480566) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762026697) (lf 137998776270870) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007699) (lf 909820588183601188) (lf 1007699) (lf 1007699))) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 9150566950839874437184) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099679) (lf 1130511271360757822) (lf 122610245099679) (lf 122610245099679)) (node (lf 17248952545) (lf 8560172060188781084734) (lf 17248952545) (lf 17248952545))) (node (node (lf 126456052433063) (lf 1671244) (lf 126456052433063) (lf 126456052433063)) (node (lf 1053962173398212802) (lf 125358016593996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 135805726957799) (lf 8560054936911655288840) (lf 135805726957799) (lf 135805726957799)) (lf 3375405))) (node (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 8855301943827497320592) (lf 116559775957036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 136355146301546) (lf 52232775720983) (lf 52232775720983)) (node (lf 8855504637150434525356) (lf 7453367393773962166294) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972959255) (lf 8633941003393546321948) (lf 5972959255) (lf 5972959255)) (node (lf 35738356260897) (lf 8043645209526441345082) (lf 35738356260897) (lf 35738356260897)) (node (lf 104576584825608357357961242) (lf 1130534358689366042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147479) (lf 127550328799268) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 15503909071) (lf 8043699260418551283784) (lf 15503909071) (lf 15503909071)) (node (lf 141302345490593) (lf 138003608223824) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178761) (lf 8560262135479863541828) (lf 3178761) (lf 3178761))) (node (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886871749) (lf 8634058127770183745620) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243913) (lf 8191327221019652587528) (lf 62129454243913) (lf 62129454243913)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 136355146301546) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 9150566962934502342742) (lf 16040714443) (lf 16040714443)) (node (lf 1117024664621449416) (lf 1044912086343516172) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140957193) (lf 116558702215196) (lf 1140957193) (lf 1140957193)) (node (lf 1581239) (lf 9150638997438796218412) (lf 1581239) (lf 1581239)) (node (lf 1777753) (lf 137997836746760) (lf 1777753) (lf 1777753)) (node (lf 1974385) (lf 7969741125347505913888) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820755) (lf 8412670146501176623132) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 8412697184591615311930) (lf 15235326147) (lf 15235326147)) (node (lf 6510321693) (lf 138002265882660) (lf 6510321693) (lf 6510321693)) (node (lf 16712130777) (lf 7969786166841337839658) (lf 16712130777) (lf 16712130777))) (node (node (lf 1008911880453079184) (lf 1523770) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638143177) (lf 128656283091016) (lf 15638143177) (lf 15638143177)) (node (lf 15772442819) (lf 8559964864919107715080) (lf 15772442819) (lf 15772442819)) (lf 3522841))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 7449600047) (lf 9150422824656682041388) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 131407411765419) (lf 8560172032700990390284) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 792721505079361672) (lf 8412490002516081475612) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4094124077) (lf 8043699250522946633782) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 137998105182220) (lf 8120901717) (lf 8120901717)) (node (lf 141303419314353) (lf 8560172043696106668064) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 88521223397517) (lf 8855446047466539712540) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 7896161332227578953792) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034775) (lf 138000118448170) (lf 53332690034775) (lf 53332690034775)) (node (lf 761917) (lf 7969876242132420296752) (lf 761917) (lf 761917))) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (node (lf 12175328519692063694914) (lf 8412697194487219961932) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 129757943210210) (lf 792708304429416456) (lf 129757943210210) (lf 129757943210210)) (lf 3195173))) (node (node (node (lf 9887652997286160605188) (lf 3375473) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 91882494649641645491191824) (lf 8412634126500250615852) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308438262509879364) (lf 136354475212896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7315693613) (lf 792716001010810902) (lf 7315693613) (lf 7315693613))) (node (node (lf 116558702723204) (lf 8264979100320919928860) (lf 116558702723204) (lf 116558702723204)) (node (lf 106115691372719) (lf 123157516910646) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117012018962530504) (lf 1130534358420930582) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2056439) (lf 882802288551657508) (lf 2056439) (lf 2056439))) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 8855446067257749012544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1008928926440472734) (lf 999903578733396030) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3187075) (lf 999903577189777470) (lf 3187075) (lf 3187075))) (node (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 44535388921869) (lf 8855491109851092566092) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 7969786148149640167432) (lf 15638257831) (lf 15638257831)) (lf 3211569))) (node (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 137999045009434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856929839) (lf 909809593470238742) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 153937533730824) (lf 7527172387765978988572) (lf 153937533730824) (lf 153937533730824)) (node (lf 1441187619047604256) (lf 8855301948771138011194) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066955) (lf 792721503199559712) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986667575) (lf 1071978764487606308) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346525) (lf 126456051843126) (lf 4362346525) (lf 4362346525)) (node (lf 126458200178888) (lf 112163608428616) (lf 126458200178888) (lf 126458200178888)) (node (lf 1013431976714764448) (lf 1130534363252768862) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 999910174259544138) (lf 3195149) (lf 3195149))) (node (node (lf 1053944579064422562) (lf 1785946) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793800333) (lf 8412724220483030745172) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 8781695088973470040072) (lf 66527500738633) (lf 66527500738633)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 2031736) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750395977) (lf 9150593984532266614870) (lf 53331750395977) (lf 53331750395977)) (node (lf 59930564976683) (lf 7010555458514021908492) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 1130534357481406472) (lf 5973401685) (lf 5973401685)) (node (lf 62129856716849) (lf 7969786161343779700768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 981871590655615122) (lf 9150539909450900865052) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 15101305051) (lf 1130496976098770982) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315186392) (lf 7969876238833885413418) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (node (lf 119310502109321) (lf 8265096220299510841420) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731139264581) (lf 7969687068957837836296) (lf 57731139264581) (lf 57731139264581)) (lf 3277083))) (node (node (node (lf 4899086345) (lf 3457381) (lf 4899086345) (lf 4899086345)) (node (lf 16040468655) (lf 8265006130714777223212) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 125358956118106) (lf 14295916739) (lf 14295916739)) (node (lf 9224444023324234301610) (lf 1044912086343876620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269907) (lf 9150359765465805717532) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 116560447045686) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1130491477466808342) (lf 8120901705) (lf 8120901705)) (node (lf 1153054011731837104) (lf 1044923081460154400) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805813389) (lf 126454307012636) (lf 10805813389) (lf 10805813389)) (node (lf 117111747322053) (lf 8486457142587358347328) (lf 117111747322053) (lf 117111747322053)) (node (lf 12913153249393756454942) (lf 1130534359763107882) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 2056413) (lf 1044931877553176624) (lf 2056413) (lf 2056413))) (node (node (lf 10847144912193109418018) (lf 117661435084876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410282221763) (lf 119860458373196) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 1044909887320260616) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 81000834017453136398098436) (lf 3506545) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132504104607919) (lf 112161729380396) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 131956697071716) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906726093) (lf 6494019608349008805910) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615985488019) (lf 8855274910680699322396) (lf 100615985488019) (lf 100615985488019)) (node (lf 7084410014100092207262) (lf 126456051843126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52233044189259) (lf 1130496975293464602) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056403) (lf 882809985133166628) (lf 2056403) (lf 2056403))) (node (node (lf 10805829783) (lf 128654404042796) (lf 10805829783) (lf 10805829783)) (node (lf 13893181635) (lf 125357211287616) (lf 13893181635) (lf 13893181635)) (node (lf 53332690018337) (lf 1130514570298343492) (lf 53332690018337) (lf 53332690018337)) (node (lf 3252619) (lf 8560289153779092930622) (lf 3252619) (lf 3252619))) (node (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132458688525) (lf 136353133035596) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911015) (lf 7453367386077380771848) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 647185) (lf 3391869) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 138003608412254) (lf 14564384979) (lf 14564384979)) (node (lf 132507192090855) (lf 8560262110191096102934) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 50031738724379) (lf 7896125283639350624284) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248559295) (lf 8043699252721969889338) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956933029675210) (lf 1130507970812559392) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 7969849215037097885734) (lf 16577781975) (lf 16577781975))) (node (node (lf 6510092321) (lf 1490998) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214430691488) (lf 6493884492663606050824) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326221) (lf 8781695125257353756746) (lf 3326221) (lf 3326221))) (node (node (lf 26941055131661) (lf 131956428636256) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 9150593983432754987092) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 128108608659657) (lf 6493929530858903093260) (lf 128108608659657) (lf 128108608659657)) (lf 3227973)))) (node (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7084387488397454164012) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 126458199326806) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 58830516477995) (lf 8560081960708442816524) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665770) (lf 8486340043499488362550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 720652914447876108) (lf 66526426882121) (lf 66526426882121)) (node (lf 13577312605488510992432) (lf 855771895499833376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 55531042021443) (lf 8855491099955487916090) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305045) (lf 137999850012710) (lf 15101305045) (lf 15101305045)) (node (lf 1007675) (lf 8560262121186212380714) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 1572928) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8855392030659290234956) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 7231844327605877866504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440925))) (node (node (node (lf 109960827576452) (lf 3408231) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 8855301941074556616748) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 128657491050586) (lf 14430134419) (lf 14430134419)) (node (lf 7584194667) (lf 7010456384819777716246) (lf 7584194667) (lf 7584194667))) (node (node (lf 14161240211) (lf 7527091322972686172188) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 8855401025763917086774) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509769) (lf 792716006044074006) (lf 123709622509769) (lf 123709622509769)) (node (lf 974947) (lf 8781623044573571514400) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 116561118134336) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025195727) (lf 138000521101360) (lf 123710025195727) (lf 123710025195727)) (node (lf 140754267504860) (lf 8781695110963702595632) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 127005875364007) (lf 126457528238156) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982156300482) (lf 123158993305676) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13208400242012188368994) (lf 8560036922513145774088) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 8412670155297269645356) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368581) (lf 131956831289446) (lf 14564368581) (lf 14564368581)) (node (lf 16175177901) (lf 8560081966206000955414) (lf 16175177901) (lf 16175177901))) (node (node (lf 117658348609682) (lf 7822284264148849655836) (lf 117658348609682) (lf 117658348609682)) (node (lf 864796144030826654) (lf 7379562422871689527354) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909905947) (lf 137999044706330) (lf 52232909905947) (lf 52232909905947)) (node (lf 958565) (lf 1044939574134423588) (lf 958565) (lf 958565))) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (node (lf 15503843529) (lf 131954281152576) (lf 15503843529) (lf 15503843529)) (node (lf 12986944728738600517664) (lf 1130531063375659082) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 999906875724660804) (lf 3350935) (lf 3350935))) (node (node (lf 129205167038635) (lf 126458199326806) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 8855401042256591503444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454243941) (lf 909801896888844296) (lf 62129454243941) (lf 62129454243941)) (lf 3178813))) (node (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (node (lf 12819292327) (lf 9150593961442522431532) (lf 12819292327) (lf 12819292327)) (node (lf 122610110881943) (lf 1130491476527284232) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192058031) (lf 8560009910810986151962) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404369013426501156891) (lf 8486421093999130017820) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 17248559265) (lf 8634031091878768312378) (lf 17248559265) (lf 17248559265)) (node (lf 9224371956382669815962) (lf 1130522264463933472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2039929) (lf 8560172046994641551398) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 117660227125306) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 8265123239698251857992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181492323) (lf 7969624018563054534664) (lf 7181492323) (lf 7181492323)) (node (lf 3260687) (lf 1071978764487606352) (lf 3260687) (lf 3260687))) (node (node (lf 33538393350181) (lf 131956697071716) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803301) (lf 675616915288408076) (lf 136905372803301) (lf 136905372803301)) (lf 3490125))))) (node (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 136354877866086) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 9150666041026793046100) (lf 7449862223) (lf 7449862223)) (node (lf 1080992019110461640) (lf 855760899175383052) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (node (lf 16577388695) (lf 125355869110316) (lf 16577388695) (lf 16577388695)) (node (lf 16577716439) (lf 1130507969201946632) (lf 16577716439) (lf 16577716439)) (node (lf 1080995317913600174) (lf 972865486348124192) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 120407060603027) (lf 7896161312436369653788) (lf 120407060603027) (lf 120407060603027)) (node (lf 1614019) (lf 9150548933142830039098) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 138000118136868) (lf 6241869853) (lf 6241869853)) (node (lf 141303956300009) (lf 8781695105466144456742) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 864779649745649808) (lf 128655343566906) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270277) (lf 9150611991234194735176) (lf 14564270277) (lf 14564270277)) (node (lf 15772475619) (lf 7010438362724686807048) (lf 15772475619) (lf 15772475619)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 8486340038001930223660) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 130307900137643) (lf 8560145011103226118156) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10805715081) (lf 7822194192156302082076) (lf 10805715081) (lf 10805715081)) (node (lf 137451705688218) (lf 8412580088802280210486) (lf 137451705688218) (lf 137451705688218)) (node (lf 6510288981) (lf 1130500272888872972) (lf 6510288981) (lf 6510288981)) (node (lf 132507192074417) (lf 882793493264105504) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478164998020239958042) (lf 119857237147676) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 97926090784102505085681668) (lf 109964048269376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 1130500274902138922) (lf 14832738461) (lf 14832738461)) (node (lf 1007709) (lf 7969849220534656024624) (lf 1007709) (lf 1007709))) (node (node (lf 1315075282931302404) (lf 125357748158536) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12175256455500821782594) (lf 8412679180088710447180) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 130307497681093) (lf 8560009900915381501960) (lf 130307497681093) (lf 130307497681093)) (lf 3277089))) (node (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 7822338316140471222316) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 126458870415456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194637) (lf 8560009908611962896406) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295474309) (lf 7822257242551085383708) (lf 14295474309) (lf 14295474309)) (node (lf 106115691405495) (lf 119858981978166) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930377) (lf 1130522263792844822) (lf 136904298930377) (lf 136904298930377)) (node (lf 811091) (lf 972870983906312228) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 119859653066816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1008928926708973774) (lf 1130514569895690302) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 17248952513) (lf 8781532989073698357310) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8634112166567665778764) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 8781415865796572561416) (lf 16040927463) (lf 16040927463)) (lf 3457325))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880016) (lf 8265105209906579554348) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641470487) (lf 136355548954736) (lf 52232641470487) (lf 52232641470487)) (node (lf 1957999) (lf 882787995705966614) (lf 1957999) (lf 1957999))) (node (node (lf 5972877321) (lf 8855301932278463594524) (lf 5972877321) (lf 5972877321)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 104576584816600607743361050) (lf 137999446999072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147447) (lf 999917870841004068) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104918) (lf 117659958689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570236610) (lf 8265060189303468556360) (lf 117661570236610) (lf 117661570236610)) (node (lf 123709890961569) (lf 138004682096720) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 8781623064364780814404) (lf 3227913) (lf 3227913))) (node (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 112713566560397) (lf 8855419056655101018196) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755017) (lf 8560262102494514708488) (lf 66527500755017) (lf 66527500755017)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 96768634470540) (lf 1917034) (lf 96768634470540) (lf 96768634470540)) (node (lf 1827023) (lf 119861129461846) (lf 1827023) (lf 1827023)) (node (lf 1925227) (lf 8560036924712169029644) (lf 1925227) (lf 1925227))) (node (node (lf 2214731789) (lf 117658213859356) (lf 2214731789) (lf 2214731789)) (node (lf 2039991) (lf 128654404042796) (lf 2039991) (lf 2039991)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129856946225) (lf 8560036935707285307424) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 120409073901723) (lf 8486457122796149047324) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 8634058113476532584506) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 16844980260) (lf 6241820749) (lf 6241820749)) (node (lf 17249018089) (lf 8560081977201117233194) (lf 17249018089) (lf 17249018089))) (node (node (lf 1008911880453062800) (lf 109964048269376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564270217) (lf 131954818023496) (lf 14564270217) (lf 14564270217)) (node (lf 15772442787) (lf 8781325793804024987656) (lf 15772442787) (lf 15772442787)) (lf 3162395))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 102266124582956) (lf 11879702699) (lf 11879702699)) (node (lf 6107586579) (lf 9150593986731289870426) (lf 6107586579) (lf 6107586579)) (node (lf 129207851638955) (lf 909804095912099852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 8486276978811053899804) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 8486421108292781178934) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769417) (lf 1130525561656688652) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153054011731837160) (lf 909815091028377632) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 121506840682651) (lf 9150593952646429409308) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289283) (lf 8043735284817523802176) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034767) (lf 1130522265135022122) (lf 53332690034767) (lf 53332690034767)) (node (lf 14020074998952721350716) (lf 8560172052492199690288) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1324087980348203042) (lf 136352864600136) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 113813212455107) (lf 8634058123372137234508) (lf 113813212455107) (lf 113813212455107)) (node (lf 127558718603460) (lf 855758700152127496) (lf 127558718603460) (lf 127558718603460)) (lf 3227941))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11216124835161333678096) (lf 8633995055385167888428) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308438262711230532) (lf 8855491123045232099428) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7315497005) (lf 855766396733521942) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 8412553052910864777244) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 125356540198966) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454570696) (lf 1130491477735243802) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2023651) (lf 909823886718533668) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 9150593972437638709312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1004422578034032798) (lf 1130525565012131902) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195139) (lf 1044939574134571070) (lf 3195139) (lf 3195139))) (node (node (lf 10994736881380318609451) (lf 126458065109076) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132458688581) (lf 9150639015030982262860) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911075) (lf 8560081958509419560968) (lf 16040911075) (lf 16040911075)) (lf 3244337))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307680295) (lf 8634058105779951190060) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419557713788950) (lf 138000118751274) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 61030076833871) (lf 972859988790345750) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 1441187618913386528) (lf 9150449853951027707962) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066907) (lf 792721503602212896) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130791) (lf 1071984262045827108) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830173) (lf 128655075131446) (lf 6509830173) (lf 6509830173)) (node (lf 126458200178882) (lf 7896161336625625464904) (lf 126458200178882) (lf 126458200178882)) (node (lf 9445746397716005191840) (lf 1130534363923857512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 1071967769371213898) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 8486511196778003169364) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528037642313) (lf 5903633720499123699724) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)))) (node (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 129754184654988) (lf 8412535047308448284716) (lf 129754184654988) (lf 129754184654988)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076801099) (lf 7231916387398939181068) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (node (lf 34638710399003) (lf 7379535399074901999670) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287348809) (lf 1130485979237498892) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129722695761) (lf 8191147090228696973344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 981886983952629915) (lf 116558702215196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15235375299) (lf 123157785346106) (lf 15235375299) (lf 15235375299)) (node (lf 14832853205) (lf 1130500274633703462) (lf 14832853205) (lf 14832853205)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315))) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (node (lf 128106595131529) (lf 8412670172889455689804) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930430971973) (lf 8559982879317617229832) (lf 59930430971973) (lf 59930430971973)) (lf 3293467))) (node (node (node (lf 1188989885118226436) (lf 3506533) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691)) (node (lf 9224435015574619766954) (lf 1071933684510752780) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1728659) (lf 94568469331996) (lf 1728659) (lf 1728659)) (node (lf 11658630518499585654812) (lf 8265105215404137693238) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 123709622509781) (lf 137998775910422) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153054011731804336) (lf 1071944679627030560) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14832378013) (lf 8855491083462813499420) (lf 14832378013) (lf 14832378013)) (node (lf 125907840344261) (lf 8634031095177303195712) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913153249393488019486) (lf 1130507971886301232) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 2105581) (lf 8560262124484747264048) (lf 2105581) (lf 2105581))) (node (node (lf 100617059360931) (lf 119860458373196) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 8412724216084984234060) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029942616103) (lf 7231871349203642138632) (lf 61029942616103) (lf 61029942616103)) (lf 3227943))) (node (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 7896161321232462676012) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 136354743648356) (lf 14832804051) (lf 14832804051)) (node (lf 15906726061) (lf 7453250300183650320406) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782145171) (lf 9150422815860589019164) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144299327662) (lf 128655075131446) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 52233044189211) (lf 1130500273828397082) (lf 52233044189211) (lf 52233044189211)) (node (lf 1859795) (lf 104458973855780) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 131952938975276) (lf 12819112095) (lf 12819112095)) (node (lf 14430052547) (lf 126456722931776) (lf 14430052547) (lf 14430052547)) (node (lf 53332689952801) (lf 138002265931850) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260675) (lf 7969903274725300846660) (lf 3260675) (lf 3260675))) (node (node (lf 129204361732267) (lf 1736788) (lf 129204361732267) (lf 129204361732267)) (node (lf 59928551710733) (lf 8265105231896812109908) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 882780299124572168) (lf 16577781927) (lf 16577781927)) (lf 3440955))) (node (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 65425170161703) (lf 8412724198492798189612) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 1130480481410842632) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192090831) (lf 8781623039076013375510) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 112162668904506) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956933029675162) (lf 1130514567882424352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 8560145025396877279270) (lf 16577781943) (lf 16577781943))) (node (node (lf 87046201075363972919820304) (lf 109963645616186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 8265105225299742343240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859683) (lf 7231754255613330292744) (lf 1859683) (lf 1859683)) (node (lf 3162383) (lf 1044953867785797712) (lf 3162383) (lf 3162383))) (node (node (lf 59926672416811) (lf 136354475212896) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803303) (lf 7010438364923710062604) (lf 136905372803303) (lf 136905372803303)) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3162463) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 7527109346167288709164) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 9150639020528540401750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 109412288176133265261609034) (lf 7231979437793722482700) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5436219409) (lf 1277980) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 8633913996089433210934) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 1130491476795719692) (lf 5973401673) (lf 5973401673)) (node (lf 13577312604388730732592) (lf 7969849211738563002400) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143888236557) (lf 8412697168098940895260) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 9150639005135377612858) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 1130522264866586662) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 8781650071668893925418) (lf 2056427) (lf 2056427))) (node (node (lf 15235080355) (lf 112163608428616) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 9150539935839179931724) (lf 50032947060803) (lf 50032947060803)) (node (lf 107598678076773038304280612) (lf 7453205256490795139080) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490077))) (node (node (node (lf 109960827576452) (lf 3457383) (lf 109960827576452) (lf 109960827576452)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 131956025983066) (lf 14698569923) (lf 14698569923)) (node (lf 7315742821) (lf 8191048005539336503318) (lf 7315742821) (lf 7315742821))) (node (node (lf 1286291) (lf 8412535038512355262492) (lf 1286291) (lf 1286291)) (node (lf 96111964126363120197550110) (lf 9150548930943806783542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930391) (lf 1130500273559961622) (lf 136904298930391) (lf 136904298930391)) (node (lf 974931) (lf 8560289137286418513952) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 100067101294636) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 9150548936441364922432) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195679) (lf 1130522265537675312) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018097) (lf 882809985938522174) (lf 17249018097) (lf 17249018097))) (node (node (lf 100067236438178) (lf 128656551526476) (lf 100067236438178) (lf 100067236438178)) (node (lf 1053955576194228418) (lf 8634103159368411021388) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407277777123) (lf 6494019600652427411464) (lf 131407277777123) (lf 131407277777123)) (lf 3244331))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 8634031084182186917932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804037) (lf 136354877866086) (lf 14832804037) (lf 14832804037)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941))) (node (node (lf 117659959222418) (lf 7896071240443822080028) (lf 117659959222418) (lf 117659959222418)) (node (lf 860289795624386718) (lf 7527136375461634375738) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 1130522264061280282) (lf 52232909840411) (lf 52232909840411)) (node (lf 958549) (lf 972885277557686308) (lf 958549) (lf 958549))) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (node (lf 15503909065) (lf 136352327729216) (lf 15503909065) (lf 15503909065)) (node (lf 12986944728738600452128) (lf 1130534361910591562) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3449251) (lf 1044942872669454404) (lf 3449251) (lf 3449251))) (node (node (lf 102816082649251) (lf 131955757547606) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939107644646129676) (lf 9150548947436481200212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 7969903241739952013320) (lf 66527500755045) (lf 66527500755045)) (lf 3244351))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (node (lf 12819292311) (lf 123156845821996) (lf 12819292311) (lf 12819292311)) (node (lf 16577667287) (lf 137997836386312) (lf 16577667287) (lf 16577667287)) (node (lf 131407411994831) (lf 8191210137324945391642) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10404369013426501148690) (lf 8633995046589074866204) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 141300197630113) (lf 8855392020763685584954) (lf 141300197630113) (lf 141300197630113)) (node (lf 1810525) (lf 1130525562998865952) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466164312) (lf 972868784883367974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 106113677893777) (lf 119859250413626) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333810761) (lf 8855419050058031251528) (lf 57730333810761) (lf 57730333810761)) (node (lf 15504023779) (lf 8559919828922833928200) (lf 15504023779) (lf 15504023779)) (node (lf 3293455) (lf 1071984262045827152) (lf 3293455) (lf 3293455))) (node (node (lf 26941055082509) (lf 136354743648356) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 126458065109076) (lf 6376005711) (lf 6376005711)) (node (lf 132506789388489) (lf 7969669056758351577100) (lf 132506789388489) (lf 132506789388489)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p40511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32323b6c04d04921db484fc8710f994226014803aa10f41cc82c823d0e6a1c8c390871f04fa418c16b82df037e0b84042813d02ca057400b819102760f148438cf119ae329c6848d271a8234e408f84df03f622a2843d09f2112421c0f881f51941427e39a813b0e4232946838cd519d634ac69881ff023e137c454509d8f0a426e42f877aa13308848488c8d212f01ec34a87d18efe09343adc75b0fa142560a3814b1991424e30d8cc2a123027c04b8c8ca11f335c0a38cbea11b33540a38cbaa11704d481e506da0da08f413e81be8f2b21243ca5087844e1c8438f84050c3629bc0e687bd0ea21de403d809b199e137c67f506da0b609f4836507f8e4607244c6506d8026418400b800f0e6608f483f82110e461c8438f82d7206e0b7c1708069010a04f40b2816102ae04741e2906d197e32ec65a8cc9196e0884843506da0da4214844c2271a72343467b8d5b210f07c404d8407208d421638f90838c36283a836cceb1a4e33546988d2b01360884058840709be41b283fc7230e3e420a82dc7330e461c7c82d874d047a41fc1089083833a07b283fc74d20f31c8c178904b84fa0b5a3a6cd131a4a064c82d81ef0e661c8c3a6807300ee04f48258d0320d2350c108823905be0b6c838c26d05c241e23a6cd131a4a064c3a6907120b61c8c83f8d430466081c69a82232106421416f826d035e1edc42f877b01120fec03d5085a0b61d341038d3504461c8c0b28d6d207601ec3bd87550f6e41341369080a1071d3483f8d4320d2340c838809520ae3252840c2f105ad41fe6898d250326416c0f78733048a084411c907f20fa026c8318d02a0ff08e483883fb207602240b28d6ca0fb0874391807b208e1dec170875505ae1edc13681aea0bb41743d9507b825a419a83cc2491fae06ba83bc86f0f651d3682d87330e9a085283ac8710f211d36658905b20e641a4681808f209608cc0f787230e421c7c0f68d130026005c010906119ca047c026876b0e9a1e3c83a82db010a05940b083c51ada33346af80b109be03ea83ad05b05e241ce3998216a0e3416c399872300fa01fc16d8257042e416c391807d00fe0b6c12b8d4305c240dc0f780a31ace340c825827d1a4a0874820506f90e21de2836c0fb0f221d44835c77900f541a60ab872304660bdc16d50678e461c8408b506580fa097a831c72302ae0bcc16d506182ba40b282fc0b301b51ee63c388490f7141764378764a0b7417c82e828d12b6416469a872305b601f412f905aa0bf256c82c8d350466416a82ec95b20b234d439182d705e2416e6a181f11a254166391871f20a1415e013803a908721dc421505584fe036a829c7bb00f61d6c3bf50498e461c848245051847207a2827c2f305ad0e561ca8040a09704f43918721027e0504825504d832e06ba825cccd19ca412605c811aa08f0924822c07b20871f2c4378776a0831c8438f809f04921f2c3a6877700f60ff481c503f823a047c658903d805a01a281dc7210e3e100c81ccfdf1abd40de391903580fa40ce03f82de90a31a743b0c76110a140c618382d8a05f1cd436a833b08c140b63918721023540ae207854e85b31b54366836906d6103c24542d785b2020c16b50298e461c7c120868b204f021416d5025866a408e2918460833f067c36c4ff58a4e3fd2810c5fb0e291c0e224880b0e061d8e3b1886aa03f14340b7855c8fcf1f9c175501d80ba0fe280dc6e30bce1bfa80cc0f5024d402680487d48ebf21943af87eb05d140560b2901505b5401e39f9006a02f1f9c3e9c8810fa54056043854ca027156c4028877104d404636d8702a01f146439e427b81a209ea806c79d100f219c403478b8ec61e2a3ecc81d105a1f62805c803102f220440b500991022182803c5f70e2940163018714a007060c2ba500188d63ffe401880f9102203a153c723054d3ff67fc86d89ff7097412a80889ff3004c00a85909fef149c02e818102753fd60bf805d02753fce376849b01a211b27f8c23903c93fbe11b81e69fdb148c32f834107dd3fae32a851907720fba7f4c86510ce20a27f3c5ab0e7611827f2c00d002a0d2a7f1ce2b03fe3cb27f0c0a900753e9e1878fa69fbf102418783c49fbb170436c4fdb8e821d143064fd984963f5e3d9886f0f950aa639182a89fab01f4040854a9fa7020404281889fa30da437a83669f9f0da47e6c5c11f97172c36c4fc98e5e20cc43388789f8f1bd420483689f8b10241b34fc38e3e32447e0c40b07893efe0538155030d3ef635786b9046a3eee20980889f7302dc2214fb78a3e0fd27dac6cf0dae122a210c3fd08413ece053803a9f63029c1ca803c903f0ffc21085370ffe21bc40f418f8a3e0fe20c5c18f00fa062a7d7c6630e793eb638f872316413eae054803e9f530e5c01f4fa788120ef22a4cc8b09be32422a3c549010a151a712c72f05d221d443b87e89bef37dc0728e249f4b149c39e4fa38a0a1c6c1d086411f43138c39788171f3f22044394f9d847607a27cdc6db0e02167c7ccc863106321dc41847c78e5e1f1c429887a9f2f198c7cac51f0e793e4e38d85050742139a7c8c6db0dca12843814f8f817a04527c6c6db0dce1c0a7c5c435086e0062336c66b0cda01ea7c4c649048e1a7a7c3c71d04d60aec155829c9f0b140438d852d085a138a101c2470c92080a37fc6db0dfd) (ReplayFast.packedGroup 6 0x33a40ac8d210106418c68c822d21e606b4669813d010a1c8438f872303da07a400b81ef078a346c26f8b4705f2345c04b9046a33b0a6c15f511581061c7c3918191032e44528cbc30706cd465600e811f009906b60a981ad232a467c04280830e3e468c8ce9139232a054c8cb919502a6057409e87210e4646940718cf5234e089400e80b500f604643bb811d10de1dac02681fb19cd46a6112821b1a6d469e87d8c9ea34b054c8be51a3a32a054c0af91a181c633fa8c7c08501061c7c202918f1ad9467e0718ce8a1e71c8438f90f2a33b101c8c7903aa33708b469a519981c633da8cbc0e319d546560d687e7209232e489c8cbb219e330c30d8ccd2327021404191918e3e463e2ea868aa31b155c211518b810a020c38f85c90d1542d6041871f0e4641340d790b519754626041871f0e4641340d79187a16a33aa8c2d0b51a6145ce203903a835b45cc824815d0d9a06b48c1c28b12e9426e84d81b29a0334043538d02a3031c84563517f8efa21243f0517d812a45ee04c8cf8a2e745cc824815f199245d40ae8cc10452054c65a8095027a0214390871f0e4601ec3bb886f0ed643ec64b801d016a046408e804f078e0f0466183cd198945e60f7825ea2ef458464b51758e421c7c2018fdf198545ce0a9815d04ea45c60718cf4a2df100c03d516d9a6e09d465f516ba21a2baa8b4c6a70d09459e13f9080a2cb08d4345516399ca0a6c69a47f590be1fd28b0c71f0e46081c0f4515f8d4e1a1a8aed0bd00f5456e11a86aea2b304f48339082a2af349c14d8d36a0971c8c8255155a2620bba892c0a504bd331e8928cc68ecf1d9c3b751538536072a8a8c501085a14b4272514f8a5a31128a6c723229705748a4c23305b5451e0ae828aa28b449c03d51438e621ccc35751418462097c03e9136a27f1ccc38f8723227b085c10a913b845e07b289cc71f0e4644ba89bc0b5205944d610a825e8eeb20043f287748f871f0c4128772a26741a466b513190ca1faa3aec75d100144be0ce823703d91d664128758a25b08c40df512b8e0244a6397886310ee21d2893c8490ef944968928cb501d231e2892c0e701ca31f2663ccc719fa038c647512380fa4222381c6db085212b428187028ec71d8c40551219fd21572840c7232101447e2e681c4903321dc40c47e78e3e283a3eac7d511021f9a432c86710c944763bf807aa23733648248cc0a23341a4839480590ee201288bc0a9211144560f68d28a21b0b848868faca2231c7c3919110a2271a5458e5111a21a2baa887c71f0e4641340d790b519a9443638f90c905762d6a885c1830601442639887330d69441e3468684a20b433c6a351039a8e10146a950ff8e3e1c8c87f510182ba0b7a87fc1eb03d2004c041902ca1fb054c83d504982b6412287dc7210e4602d40988118a117028c84550f999aa186c66d45498a9231ea87bc7310e661c7c20986b90d0d43d610d821d1a2943ce20190d8a1e31c8c0b0827f05bd43be05090baa1bf02d483050cb80fa40f282ac16120a9428683f8ceaa107432c659813f19691d461228750a0df073403d906f0f791d463a89083004e41cc82c895b1943438c6508ca4a1071d44391803b00fa01fc81b828d05b51d463a8905b2106436c86f90a120b6420c86d875121be026c853907d1905437e04d87230e3e437c11c81ed002e429c390871f07f6100420283c51aad437e86f90ed880a433c875c0e319854396390871f1fbe34aa86fc09b20fa41fe0718cbaa0fb1c7c0cb907d20fe283a3a8d08320b61c8438f90df0ea2433487290e99fbe33da872c405210a33ac853c2390e461c7c0f481ed03de064483e4751a1be055c83182f300fe061c3a88401080a433c6ab47518e421c7c7ef872305e60b5c1369063047208843a88c8b1a56025c03d909b20991d5642f87b68ea3047439182f305ae09b48318239010e055c86d82210ea241ec84890e48ea304740ab822121ce01ec3bd87550f6e43a465d90a702561d42874c2212099439e04b809118ed439603d877b0eaa1edc8268cbb214e1d4469550e383fe07d468350dfa1be43860539088a1bf08843918029007601f403f80a105b641cc64f8cf905c2416484b81f519d51d9e42f8766a1bb1c8438f8fdf1915420e84190db82c209fc82f50d7814200ea841d06d1972416c86b82210e461c7c8418d15047207a483181ef19d2026c0a090450d2a347286ccfdf1a35420e836908320b5435e2008d1ca13b01ec84e80d2a1071c8438f8fdf2106346a86ac09f00f5434e44087d4a1a3021416f50cf8e421c7c7ef50cd8136025c63e508d8e3e2d6a3a8c721211a335403d87790ef61d443aa87910f0a03ec06984df08c6153c69850cb8282051c6674ca183e23282864c71f15ad4116822824aa18f09b482650c5890215aa7cfc09f1a392166365872f1f3e2162861d0ab1ac943068558caea137426c3db50ab881e42aa85fc13f023e01ec02790bd8eee21bc3b550bb804e01a285cc02900791d7603d875d0f0142de3bd807aa16b06440f650b3832e06c2858c135030d42ae39090aaa15f08e40f6504f8e4609b482750ada0f633c2855c4890a9d421e390871f080a3f7c69c506da0da421c82d50a9880234b2853c0af0162418466a50a59fbe336a851ca0b0392262284bc09f0802425a3e8c7d100f5426684c90a18802)) (q (ReplayFast.packedGroup 6 0x1df442488210ef6217c3db873102c20554180915f035e09b48e391c5211a33dc26f9180a38f16d4203813d010a020c38f87231a8e34a426f81ed002e0dbc2318538a38b423417391c5230142362038721168e42348e2c4df1a71470e3988ccb02c205541808407035a04f4041871f0e46334c66c8ccf19ae335417381ed032242328dfc731199605840aa91890602101c0d6813d237e334c66c8ccf19ae065c173908ca313101c88781ad0e421c7c8c487e719a6470c7ef90f8a38706b409e808501061c7c39181ed22c2005c0c88c99003a46ce03d9195a2be1ddc2da886f0eca46ca8c4c407221e332c0aa813d01061c7c391807b0ef61df442f88490f6e20848df91c1232a33a467b8ceb09be07b429c80132312118c13680dea32b101c887813d00f646fc8e0877d109220843bb886f0ed6020c38f87232386137c69581e922c207bc8ca8caaa387332c0aa813d0a6a155c69681ad01061cd43909161027605bc49351c1810a020c390871f0e460e741e2801703da43928dfc407221e04f403d877d10921f84665815502c21c8438f8fdf027a1c8438f90d922ee42d46a351778e421c5c38f872305360b0458982c516420b9426f84dd09ae18643098d1b18e645d613b826f10b14366390871f0e46436467a510f999605548be50d999ee0a6c30d84df161d332e3368003027a020c38f8723197233243b9917521b232ec0f68017221e33341158ccb22be025c0469177197d332e04286cd0daa16d42db8ccb06de0da48dec38d0915443e00181ad196619b466480850e421c7c391808321b232ec0f68017078a330c26f8cb922ea1dcc09e87350e621a2c2da910f22be08a46609063196a33148c1c57113cb155c4f2515fa0a606c286cc0030cda33248ba8cb90ee604f404280830e3e088c86c8ccd0d1616d40d887bb104a1dfc03d910f8132331286cc0030cda33240d68cb30e421c7c8678cc3216b137c683c61b187919be04280830e3e457a336c00302c632e40b28cc102b232d4366828b0cda44348c087730452025409e866f0f7620943bf807b074634168678cc28cdf08a439181af05762632336c00302c632e43b981ad19660594660822902b232d404a86cd051604f404280830e421c7c33681b10b6a19bc3458cbf199a3f7c661840500f61ddc3bc886f10e21dac3de8d0719760a6c30d81d08cdf1dcc65a8095198204f43988245060244448db8ccd0cde42323b9c0830e3e1c8c0c8819703da32ea336c00302c6059466081ad196632e40ac8cb5012a341411486cd051604f404280830e621c7c3dd87b3104a21bc3bf87cb0ee645b4180824f22221a34336868719991dce0b18003035a32cc65c8165198208a409e87bb104a1edc42f87df0ee6341c65d829b0581341e0d681631966056465a809501061c7c39181e922c207bc8ca8c969a0b08a409e808501061c8438f8723216a1eec3db882510be1dfc3ef807b057e0a6c65d81ed002e0f1466183fd1989000e36680cf1a0a000c8c182b904ea0a2c88782750452020c38f872321b20a6c8d781af0322064c0f68d06a35f04f48d751b98e421c7c20290e8a2ff45fc03d510f845206b409e8083221e46be3db885f0fbe0b0a8d5c29b1545460e0d6918319b2038c67a8d05019e1b341458083236246ac00191af23721c8438f8fdf1a8e46ee26f8992a11b08ac04b807b0eee1dec437885f0f961edc12781b10cd242328dcd115027a020c38f872305f245b404b821d236e354c203904703de07a469481f11a1546de10e808501061c7c34586870b6a1a348cfc1b1230f3f5c12751838106038c8d891ab000634140d680850e3e418c667919f23060874111822b19e233ac681905904b21a1a8c1c13d010a020c38f872305e233c404b91831a061a2c34385b50d1a093c3e7885f0f6e06c48599186a36b07b4675518399e2101c853907d19d5000e07181ad0106460c8d8800319b2418c66751b182b2059467a40038106033c071918323560b8468280850e6a1c8436687330e3e1c8c8cf828b235e000c10e822322da34a40f69161002e32a41e28d4907ea351c1e684df136d000e88a80b1027a0214390871f1a9202641ff807b0eee1de43bd886f10e2217c3b2874f0f221fdc3db81b10b6a3f7c6a384df01f604748d88303000646ce1b48371006d46c603e800b074e006c00e83c700d632a242dc87710b61b2a8d7c7210e3e3f7c6a384df158d467e68280e301061cd439087330e46418c16b826d219e33dc26f919f043a088c6788ceb22c2327c67c83f5235b0f344db519fa19e33dc201813d233d46ae6a791a7a0c633fa8c1cd05019e1b3415c8275230546960f781caa33f33e404c807b0ef6217c3db9188a1b31c8c5514d0581c6033c0d680830e421b3438f8cd319d2418c0ac828b1a32348468290d923031c84391918105762c4a682c0e319d2056469090f30106418c68c81ad19a604f404287210e3e1c8c8cf8d250d0e1a346828d1503da07a400b81ef078a346c26f91a304b2345c04b821f0fa1468e3908b469a0b038c674808320c634640d68cd30e460a6c578808301c633a48318d19044a021438f919f1a4a1a1c34681591a4243cc68282f91a2d341609e80970fa207c4682519f81c633a40ac8d210106418c68c81ad19a61c8438f8723233e345414d8b1321b3137c86c519f81c6) (q (ReplayFast.packedGroup 6 0x1bc64f50eb81ea04740b180032272047c0719104a1b3000c89c90a0a14b429486c91a11991436685287210e3e137c7ef90eb19ed4296001918f2272471409e8161238e0a6c112807b21b21de443887910f7a03e400281cb03de04f403d877d10921f84234807d01064294160518f810a020c390871f232245cc8c791b2a1b304740019139238a05848e38225053604f4390871f00f61de43be887110921ef43f0919321b235b467f8fdf023e356c657861b219607bc0e750d9a38e089414d87210e3e137c81c82c102da3f7c86c50398e421c7c81c5193a326000a8e3c7210e3e353c7ef84df1a8d471687284df1a6146a60588cbaa34b34a41138d52a337021403e87350e421ccc38f806900de004401783c507dd462e22e84d0a31300bc03451059976325c65b90cb032a4692879c557162d42d618483c4a153071412f826d05c20afa852c2e104bd42360019139035a41fe3f390f919c90eb630d83ac8fa3000c89c87d0a0771c8426f892699cf08948cd47d182c641fa335c0e321e511a623487d11a6e055c0b0866b19e11f46001913908d2349c0d68cd70536021404187210e3e1c8c7ef8d392322350c336c61b16410026112829b000e002407f83a503a119ae0718cbe88d3000c04280830e621ccc38f84690fa21a1a234c66b035a000c89c87210e3e41b48468469000644e4836866d0cd606b4398872319ce341481d8ccf19d60c04851c29b15e134162028d04a077000c89c906d0cda04f403d84690eee21bc3e58733042209248458ca099cf000c89c813d1a0634d40ac8d6d207601ec3bb886f0f96344c0f8824888d3000c89c906d0cda19ac0d6813d0e421c7c851846919ca340c8b1815502b233346b680b1207601ec3bc88710f22462407f4469835a000c335906d227219b485182e30e421c7c3f384690c26186c30c8d0519ce4292682c7210e3e46e420390b499cf0a6c3918721162619ac001813d0e2e1c7c03d87790efa21c442487910fc20b148548ce702aa056468280b101f2141c13884dd2365339e89c87330e46339c108827983e228ba138c27904e22162854c0850e421b4c399871f0e461b746398b1907820f14308c3310b6111a609e871719d6335463790a902aa056403d8cbb1a621de43be887110921e4441090e508cf02c426f86170c2203fc07d85350a720a64286846908ce216285ac1592365428e89c87210e3e42368d88cd91aa634a46a790b5220919ae0019139010a020c39087310e661c7c0b4908d0d0e41b418090a3230a19ac1738d531a52462c00b83c50422351c30d8954a317000c04181bf0506038c660466ba11a000c042871f01061a1c836873102d20c048519185227219b40d687330e46462c3358ce51a6a0844573466b827a19aa8c5c13d1aa619ae823871f0cd62d6a8c2c2471339428e39881690006021438f8083211a1a1c8368301230a2d7489c871f0e460b9c8518d28a30b000c89c80850e3e020c846868720da19b4398816906022d741738d53230a10148825185827a4112846c7310e66423435a50f39a9e058c66050e983e234a2846c0030e621ccc3e84ccb8eee01ea573c2e7053628723e8d18b0d7119b68d4821f1a51000e0d6813d010a020c39a87310e3e1c8c3368ccb02c2055484686870d1a000c8748cd319d2346469090f3012a46141808d1705ce1f440f781e91a2a15c468e829b0aae2b9a8c2cccb02aa43a46748095000604f43368d2121e601ec3bb886f0ffe021438f8083211a1a1c346866f1a4634742ab8383084543a6001808501061c7c846868b0b6a332c0aa866d21d233fc04a918523871c7c3908d6523833f7c1fe8d5aa30b04f403d877b10be1edc041871f0e46457c8599184a1d3000c04280830e3e423434585b5199605540d6813d0e4643a4667809522f646ec0f6819122bd46ee66a91b5832e457a8bdc7210e3e100c85250e980060214041871f211a1a2c2da8ccb02aa04f439091bb236a45ec8af840321d146d6041871f0e4606440cb91b4a377000c04280830e3e423434585b5027a1c8439180951fbe46ec0c88005032e07b4872840309be01ec3bc877d10e221243c8882101f646fe0b78534a377457c1ff84031aad446e03d82e72087410c12740038106332c0aa81610cda000c0d687350e6246fc114821d0446446c67a8d4f1a5234dc8b0813b195215c48dd8d48a37f020c665815502c219b40d687350e62334c6748d191a42089410f8d151a2e458409d8ca30ae234748ddc11f0aae224a846cccb02c24234887d10f045608b468c510f9a4a08a46a9508da21e332c0aa81610cda04f4041871f0e4642346928d031aa635b481d807b0eee21bc3d591bb1a6a07b40f4819103de344c00f81a6a37706b4672813d207601ec3bc88710f7a1e4403e87210e3e0a6c0cb81cb03de40fc07e918989be40e2846d10f1996058433681ad0e421c7c8468d211a9e33848c48d31053646ec20291b2a37746246988197027a1c8438f807b0ef221c43de81d10c3646ce7ef8d5aa31304f404280830e421c7c39181ed002e06441e28d111ab6007c20291b2a11b443c665815502c21c843989189060246fc8e191c1211a33a468c8d1b2376345a88ac2e7168d4236846873102c2055418080830e421c7c3918191032644540f68d0919d634ac8ddc2e723754236203813d00f6) (ReplayFast.packedGroup 6 0xa6c0fb823115cd07de26f81f71abd0a268b9814b1aae026410c807b0efe20944258d5f18e61c5c39887330e4608e489c822f1a8e346c35a8d390d2a19c45918673208a0a6414b85bb0b72190c42c40f189be355c04c80091abe135c26e91730296000c39180f1075634ac113807b0ef21dec3be887110be21243de87b70fc218646378d4705be41b41449069233240e2637cd571abe1cc43998723053602243fb80ab15cf1ad469c869516451fde6ab87350e621c8c2b890f319ed186611380030e46346c30c8d470fa3431c16f46199a36065c1138c7302961c5c14d81cb03a20b041628643056218648ba43ab8e3e1c8c89c81ed1a36005c0c8822b1a1a01ec00f919481e3137c6ab80990012357c8b9814b00061c8c04080f11a56089c03d877b0efa217c42487b70fc20eac8e382df04da413413e8d1a8757137c6af82271aae052c398873305360b0416282e104da07dc1d5911f0d5d0eae3918b230d2a099c69c41f78536052c11382c504da0b0417084df0e6a1cc468d917704ea33dc81c80e101fb43140c640f18012137c6af91730296000c38f8723227207b468d8013032208ac03d877b10be1edc0d7826d01b60b7c81c82751a8d0026390871f1fbe00246ad84d909c231d407e87170e3e359404c83fd01e2021c10c8235047e090411d8d411a42353c69881970292457c03d85b50ef21dec341887110be1a343de87b7208a074482681f703e618748ba40f18012356c6b283fd0132000c38f872308221a1c34680f11a620eac03b8149212a04fc6a78cff05be0b6c834826d05120b846a08d210cd7093c7eb904c87571c7c34585b50012356c1fe80992322348411191b481e31c7c343868d0012359404c80fd00061ccc391913903d234840f7808904b6350410b821d208a016c0788886835b025c0468ca68013002412091c7001208fc11a8219010e135c26e84df029603f4390871f035a3f7c1d546138ffe107a1d5c7170e3e31cc6ab8d391a3602641ff819700f6457c3bb87790ef616d4437887110be1a0c3e587bd0f6e1a3412581d1035e190c0f9857d22e906b6004823b09be4392004c7210e3e3f7c00484df1a8e06b41d5903888cf07d457340098e421c7c00482251fbe137c0a5871f1aae02641ff807b0ef6217c3db84110d1616d48c890b31a3503fe23180dc8013137c0a5800900de4392004c71f0e4634ac89c81ed0322002207ec0f701fe03f4309824108ce353a309ccc908ce353c07191a681fb1c7c07e87211fbd11a60f8895a81fb03f426f80ff2072351c12083ab81c6418c67b40ff81ee0eac23380ff1a9d119e38f8723053634c489c823b00de07b46908d5b032208a46b2871f01320ff48af83ad8b6a104434543ab81fa03fc8e341ad9a8e03fe12090f081fb137c07b871f0e460a6c8e29139047607b40c8800900df1c8c38f823b03da005c390840d0789002638f8d571a36104404c83ff04521a2c003c5b522bd001611d81ec800706b4002809919ba002439087231626001c0ab80050132000c14d8d488007000c0028099227234b2004c0050132433c6ab800709be001404c81591ac9001e8be80058006021404187210e3e00147ef9191211900160019139027a0214041806f000a05540ab81590cd6463c03d87790efa21c442487910f7a1fdc4109191000e03ec07e91a8800f1c7c3908fdf0756001c00480b101fe0a6c6838d46800f33340038d5287571c8438b871f18de34a48728cbb1a6234d405880ff187a0abc233400781620a6c07f400580de000c09e808501061c8438f8723000e05940b1866b232600147ef87d101fa1e444388779075a01ea07ec0fb01fa02c414d8cc0800b464c003816500de1c8438f8723075600147ef83ada07e440a002c3ab2326020c0428003000e0594335816300de04f403e87210e3e01ec3bc88710f221ef43fb80051fbe002405880ff053645c2004ccc1198600241d643ab8fa2001e001800701060214335907908d1001e8c9800308d2463c0379139027a01ec83c877d109220843bc88710fee1ef43c8813d0e421c7c1d580fd01f6001c309829b1aa63f7c1d68d468c271df4424882119d634c429a85571a590eae09e807d0e421c7c08e8613000a429467a8fdf023e351c654861b005a0eac1e3806aa14b1c84391903f85362c4a002cd031aa640fc14d81ef01fe00140e5461399d646fc698406f800644e409e808501061c8438f806f02aa055c0ac91c70cd647148c7829b00f61de43be887110921e443f091931fbe341481c8613016203e2309c29b0e2e141c8498d5b18e613747d682c1058a184c30c82b304e1424e14d871f0e4619b281cccc909be330a682cd6d09be40e2037c003010a020c390871f214a05940b1866b00de3f7c8c8909301c63412849cccd080a330a335c66b044a089c8c88d528cd744e4694919119cd01be03790a502c6000c09e808501061c8438f807b0ef221c43c887bd1fbe46443e8866b01f2001405881d121263332335d0a50fa20594295829b0cd633d23e8c00322721f44675406fa14a058c037919321b234166828d02a1b343b481c83a987fa359a037d0a502ca000c89c919300de073e67391a480df42940b1919301ea047409e807d0e421c7c03d877910e21e443de87f721b23f7c8758d03236233dc004861b0752073c1e3804b03de)))) (q (q (ReplayFast.packedGroup 6 0x1ec00f83cd217a01423d9c61b197507463d9800900061c843918421082208d4001839f03a203cc63a41d18e3e08d420886870d1616d40e8907b0012000c36680f30b723fec861909b051641246698d6b845246ea680c2291a2907460e887b3801218668628cd883a3002400187210e460744210cd3319b90746208839f0e3e1c8483d84111fbe08d434386a70d1616d43d982250012000c0e88089218631d4055807b0eee21bc3ff84211a3635741c1861888431a9c346907b0cce1f9c1d08421083e0e0c6b585571a0141ee0048003012a023404c8cf9195a41ec66e47b38f6644e40048cd5218b1c8439180031a6702d408d47b38f6608d400480030e3e104434586870b6a171c2dc90e51a5a345469983fd04520e0c07990c30c311ece04680990f65430e0a6815119924124670485790ae1fcc3f882eea1670b9c572509ba302468a84ac2e72345423e390871f2365421e8438d42a11b0fec13b508580f61ddc43787cb0e3e1c8c7d6915f04da06448c081eb03de092283ec1eb20db07bc822505b853609d454d4ae78e4230fa3a6d10f15ce1d32827d0f50446345a81fc5b5220d40ee390872316253f5e0a4814b1a9d3eb684d807a9aa709d45634d1f823e40ea683c22f011131d6390871f07fe470230cc07b0eee21bc3b280370002457a2dcc71f0e4607a426bc25b01110806017806a801300240cdc72113d906661e68baa8013066430c80090e3e31d4100819b1a3e08f483685b90d15066e0cd87210012000c63a854b0a9e066468342018336002429582011a3e354c00187210e3e347469e84d71fbe051c6ab840520fa429c6964d3f800634fa100c19b0e4200240018c750a96153c0cc82890402341e39a87311a0e34420cdcc7503360e7c6a9906d1a3d354e63a80090e42000c2a7854b0e6a1cc468f90691a2311e42ba419b8e4200240018c750a9615442a7846303321cd439887330e46344414484011a3e34fc35a8ae7215611e42ba90630472354c34a819b01ef03dc4c4419b8d2a100403d877710de1ffc211819b070241f46974d5381de423c65f80b1209e427269fc72304660bc416d4d11801231d468882019a3e1cc4399871f0482080268fc0090e42000c63a854f033242ac23c8cc101ce352a688c00303a10b8e39887330e3e0b8a683d0691a9132de390871f078931d6207800895cf08841158d168333002400181990116025c04680991a7a1ecc14d840f1096433c5734c7384ea31be30d8a9e95cf0ae429586cd0e3e1c8c6ab90c309ae3474145827503a22a7c30d8d66909708c404447b3995a07dc696468f9a6a07dc658461784ea2a8a2ddc2e715d516e62e490f689af430c66240f1829203c2171c23f0d0e1a2c2e486b88333135c0cc42c18826359a0ccd0cf0582066420084051aad066600480030e42066489c90ab081e32ec2a7847901ce34ba0ccc2c1045a052400480030e4216ec30b819b033242ac20785b91985066600481490336138426c81988337000c39090ab081e32e42a7847901ce347a0ccc22d00f61dec42f87b70eee21bc3e582b900061c8436687170e3e1c8c34780870a9e42ac23c828b0f66212c0f581ef0492092c171910d0cd2457c0d9819904ea31ac0cd484b8ef6217c3db877710de1d9400b8191036206bc2da827505b232dc1b886728f6734fc0738cbe8d1f000c39a87210e621ccc38f872303d2085c207854f0a96022423c80a30ae9185e0048003045e03ce39a87210e62103c2a780f30a9516ee116814900061c8468a90ab081e16e465d42c180120b046af83a91a6a44e469282b9221e052400187212156103c66685b98a9e02c413a846321390e7e11f919085831c8400184130a9e0744855847904ee34bc0738cba8533087c1148d16852f1c84209854f08c6052485582771a2a03c465d42778e621ccc38f823b04031a1c34585c70d71074639084130a9e152c39a8731046a03ce23c857501560222078c0b104ea4272004c7210e3e3f7c00480f11ada356c0798095012e023467f8d41195e41a46a781d103ef08bc8b040f3801203c46b68d5b080a03cc6a781f7210a34c20fbc0030e3e1c8c89c823920b234840f682df05b607bc115819104da0b840d787bb0f662094437877f0f9601ec124813f1a8241a467f40f3801203c46b680f3227207468498d3081e700240788d6d080a0524116807b0ef221c43de8d2101e634c430d829b032e0742079c0f11a4200246b68405029208b403d877d10921f8426c84e118ea1c5c0798d4103ee1a3c10082c505823eb413b826f05c6185c42c42018d1e05241168299052e066c2dd85b910b107de116807b0ef6217c3db877710de1f2c63a87170e3e1c8c127904505c607bc0f5819122be06bc68885bb0b7209bc100885881e71de4438874f0eee21bc3b580f10e3e1c8c117916103d207b465781ef032200740fb804d073e03cc0054673803e00da338c08104cd186604a80970132352469e906919f1135e14d84d689bb0c2405283f889af1c8c4c643ab81ea2c22144d05b1aa503c638f87211fbe03c20fbc01d00a1066e03d877f104a212c3bd885f0f6e457c0d98673033609dc347885881e3002426f84d709ba45cc0a580031aae0264078821900f61df442487e1051234ac0fb8d47047a08cc68d907d1a7107de03f84df1aae357c39887330e46) (q (ReplayFast.packedGroup 6 0x16e636681990516012404280010e6a1ccc36a81670b721e1484d8549238a0e94013829b15320fbc1c583071f62122c1b34785810a1c7c041868702f209648cd45b98e6a1ccc3c283f50b720a6c54c83a50f2516e63908d2d1a2a32948e283cd04ea2ab20ccc0490e3e020c03e872302aa058c0cc81f703da003c01d8001190231dc6488c8d18fa074463f822908060f342dc41998092058c0aa8199155e0a6c562807d20ad2abe39887350ae21c846968ceb238a2794698419982c61cd40aa873307ea04ec0cc829b155e2b463918caf19fe3594462c11f079a2312562c7310e6a15c400087210e4615246488c8d18fa155c5854a998e421c7c3918a9f15360e8454c4aaf89be40ea3e0c0010a92429464141998e621cd42b887211a5a33ac65291c51a62155c0cc47b3853631ba30ac00119060a6c30a479385f2426a2dcc021217d012602480010f6631ea024c04900021ecc64340498b721c8c024871f045e07a40f781f702921ecc3e0468f8e621ccc357873507ea1e143478793074a09d45738d1d0d22348a3c9c793219219a456c468f9a4a09d434747f78152003c3e8c391007d1a3e3908d670d1e34141e68aac8f8300042108c8a8f670124391871f045e1e1e3c381ec8843000464a840508411e4e390871f158a2b441d08aae8f0f02a43b245b98092104438f822f0b721a1a3c2c7330e6a0fd43909039198a46b464b4765801e00ea210c0011902323463f8c77045200841e681ad812601de8ae80508093012403b842119b101de0a481471fae01ce8558cc080930004039807720fe06b4024861da22e321a30bcd110a9d0126366828b0e460a6c0248d1b0c2e330a024c6cd0516000c14d86150152012430e8275212633323abd0a5074b137c81c82751a41012614d87210e3e1c8c54d8a9f0746137c13b861b074a02c46928d6d081e065c2a7846301e2034c3c387851092217c3ab87c10f26002c0e580f9003601240f7811d00d232c230ed0931a491856000871f0e46320463c8c73192906b603b907f0d9a01cc14580030e4234a46958d15197634d413a840501e6103c2a7846301e21c84207854f08f2152c0008c8301521cd439887331a5a15d40498ca5004e06b429bc3ef071600fa0d6c027015204d403540f38e4247145634077800208d403b823500e606b420880f3046a137407ec6cd051600043908723190231e4643854920b501ce39a873100e614dc83f8619015242ac30e861505f203f230ec0730a6e41fc855861d1a8e471c144861b1a9e33d439a87210e621c7c2b88d490aae30aa30ed0ab20fe0a6c30e90930cd71fdc847461da1563414852461980021c8438f8723190e322c64a829b0c362c3c85585488c2b03740068fb28a6f08d4000853700ef31ec05480768a6f01cc20890ab046a000429b84dd0a9114de11a800120760a6c64384dd8152022226acd57013a33da171c4df214907460008c7d013a3232039c0030002320c69580a9035a34d420280730efa212441081d1215634c20e8c001190634ac69a840519aa137c29a8539093634bc1c790b880e701ec0398d2c808b00ac02241ad8002320c054823500ef1044044407381263294004c02721ad000e001822504463462001cd011a51000600082e30e3e1c847ef90c503a206b4039807700020024001871f0e46334c66b84d520b208e40f681ef05b60b7c0c8907089ab00240d6807300ee0004001871f0e46339c66a824105b60b7c170826d0cd61a342088686835b433c00081ad05c7000c391823d04fa0b7a0d6c00105c613540d684db85e2453226ac097012a00040049133199d0b8e00080030e421c7c39182e304320b6c26a90490236418c00982f103da413c85044d58e460004001821905b60024669821d05e2335a171d0c503a2002466b8cdb19a60b8c1fe8cdc85c7002400080030e4601ec853877b19ce335442f82410f6e1f420e8cd3f000300240008618800f104c17140018e421c7c7ef8007000244e48628ce68003001c0e880030e421c8c8878d3300010ea620283a8800300240018ce519ce335c66d8cd3080a0004210c14d218642ac6594001812e00243f3871f0e4601ec3bb877b0efa21bc42f88490eca1f2c3db8821000232cc13a8fad035e19a40c8907c8003025c004871f0e46000400981eb03de092c34a8cdc8003002400190ab19c2036c06e826d08c612040d7853719be0004258803684ef1ecc666426f9a72349c30d8d42800f074420882e30822074400187210e4634cc14c800900061c8466d8cd3000e153c24484791966039c66f4007801209dc66a81970fce185430e8cd7012e31b439087170e3e1c8c8618ce122f6457c03d80070ef61a0c42f868d0f6e411482681f303921bac1378b1309b6135442c41ad8006025404b90ad0359074600480030e421c8c0e88d3319b107460e880030e6a1c84399871f084242f489c913719ce0f041e284dd109542f6390871f1fbe07448878421000644dc00487e7000633946698cdb19ce10140fb822f0b7203cc6688c992186064c046915f20f719a45094ce7801241fa210c00919ce000c39087230841339e0e8800900061c84391840f218642f489c8ce720f542f6004840f2186074488780030e421c8c83dcd3301320fec04380090fce1c8438f872319ca3f7c87c8cdb03ee07a46688c9903de) (ReplayFast.packedGroup 6 0x32042a49091210a40fc82241998002435c64240fd80921c8c11d871f03d207bc0018299029203f469c8cf705ce026c846904681fb1cc400187330e3e012411d872303da064400780fd00fa02143458687074a06640008c8118fa433417391b6874b003c00087310e6632140ccc8c50d7103f6399871f04761c8c0f481ed042e003c0f782990292000484680fd082602240508199190903f614c814901fa435c0ccc00118fa4334173904681fb1cd4390873119e2350426f857113ca34f2024c0030d9a012407e8d1b1a5606640aa828b074a330a0cccd2b032e34e467b82e7013646da07ec71f0092021404186870d1601f400186cd0e621ccc0cc815502b20a2c3c288bd152e03f245ec15902aa16d414c8d151a6232ec26f8275230246bc0d9478580061e120ccc71f0092021404186870d1601f400186cd0e621ccc180829702c60a2c0cc88bd0536288c54bc8ff0d71288e00087231902321463e8c7905ce09d454a48ff804e23120ccc6cd00920a5c0b18198918b17e401f4049800600040248c8b1a560a6c3bf87871a5634e43998723042632ac0fa8a2e8eff34ac14d8d390e620c0467b82e70e462bc2335c00100123212233c17711ca23843d383a322890a5e3988003060203cc00487350e661c8c109813b052e0a6c335877f09be33fc2338cae8eff1c843918ae514460b9c0fa8c9e8cd71c843918cf1194e350408f84df11950a5e3908d27194a33ac698811f05ce137c47040f380021c843918c83190a31f42a4829b216501260018049052e345414d80f30f0e345c68a8d1d0e6a1ccc391821307ea328c1e681f5143d03ce14b8d150536000c68b80490e6a1c843988723060203cc67480a1004e0b9c57284df0efe348214bc003009219ac3c88787052d1e4e1fe90d4852f104c390854f08c614ac14c87350e661c7c391821307ea0a5c14d87931a7a32b40fa8a2914460e8450f479387fa1e4c653809f0fa303c48608c968f270a6c39183cd143e07d40fd8d08852f0a646938ca51a5a02441fe82968f231e143c3c0271f651e1639a87210e661c8c10983f50f0a0a6c3c887871a7a35940fa84df14451e4639982130e421c8c6538caf09be328451147878e421c8c1e68a1f15ea07d426f8d408f0b1ccc10987211a4e32946988d2d09be0f346508a488cd7000c02482990e6a1c84398830101e60284013866b0eff104c347c54b0a9e15d425e803c8cd7052430a829b032e1a3c3bc88710f7a072c0f7866a8d1f19b469e8cf91aca026c8b7466d87fa01ec04f809d19e119ae01380a10e6a1ccc03690b907160fba30ac7310e6a15c43908d2719d634c469682e709be155c5a140f38e62000c18087350e421b3439983f5027603cc20985b98a96153c2ba847d03330a2c3c240f38e66084c39a87210e621c8c2b880f305362b4426f88cb15ea2c2c5728a23009605c464f40f38e621cd42b88d27194a33ac6988d2d079a0b9c2ab8b2880930a640a48001190232346418c85013e0ff414d819700f61de443887bd039607c463f40038e3e1c8c0248083027a000c66c8cdb19a608a4079907f19ca07dc0f4840519a232640f78021033201dc0498cdc83330f3466e40f399a608a466d813d010a020c38f87230d1633742da83fd01e607dc0f68c9903220662079ccdb19ba0ff404180850e3e1a2c2da8cd3000231ec09e8d6b012603cc64c41998126457a001c04900060662210cd491a8e1cd4399871f19520fd409d83cd023e23fa0ccc0012246321a079c0271fc1000e36680031a3616e4001800119160124041871f0e4605540b1866b05361e1c69540038e460124041871f033207b400b8013001e07a40f7873501e605640fb86cd000604f404286d30daa10843fb85d906d20e3c1c584610e6a04ec0664199809203cc36681990516000c30a815900fa1c7c3918785004e1f4445e829b0cda1b4c36685d90e621ccc35787350e4634946668d6f04ea2a7454c8aa107de17941c58a9681e71b340cc828b0006012409e80830e3e1c8c07981c703ee07a40f681ef0d1d1d5e0008721190231e42a48d528d1f1b4c36684210fee176434740f381e60a6c3ab877e81e7345465d827501e51dfe390871f0e462a7c54d866f8c36341207ccd1f18ed000e024808501061b3438f866f0d0e1a340018d1b1aba08a407c85b98516330c29bc27512e90e9613a8723235503e66ab813d010a05540b18cf709aa356c63a807b0eee21bc3ff918d06e20dd41bf8d551ab20c1c240836680070124042871f01061a1c03e80010e6a1b34399872303320a2c00181f703d207b41fa8259001e426c07c815902760e9429b803b190114de13a8cb5192e1e4c08f82bb11110e9684d8a9901ea230207cc4df0106021438f868b0b6a04f465783a5238634846b2822901263eb2001c6cd03320a2c024813d00fa000439a8733000616e40ac8785117a0a6c3bf8cb91902347467480b1004e0ff404e807b0ef221c43c880f9023a14dc035477f82b201f4000877f04ea415c63c477f832e020c042871f0d1616d409e87350e421ccc3918a99153e2a6c0da83ef07461eec01788250efe01ec0e8838b1f5522f603e800120ae320a3c2c7350e661c8c1fa813b0f0a0a6c54c879304ea347467488c519451e4e3918cb5198a231464b47859a5a33ac68a8ca519760f3408f82751179))) (q (ReplayFast.packedGroup 6 0x353c26f8001190e09bc69b8d0b0e421ccc694821103e22532024c03d0006351c67a813f0092440c02a8d3719ea026c68c821d05121cc418087330e3e1c8c35a8d490d2a03e4057906d03d102be0418087015d03e638f8d290c36282a02acd471a9e137c6a7828919ea34dc39a87210e621ccc35a8d490ae2155c34a8c2c8093015402440f184761a2a02ac4131a6e33d404d813f0e620c0468c821d0002321c399871f1a9219b43bb886f0ed602bc041807d0d161a1c35c88ff118a32a400d811f079a015445e90e2815f1cd439086cd0e62152c2a78575097e11f41458292809333d46a784df0e621cd439091831a9100f6001800102920a6402480f1015e056401e8c8b1a72357c6ab8401013e1a5403d877710de1f2c3ff80f9014e06340148551052d03e669c82e1049d00f6001804901e202bc0ac80f902e603f40bc84050532052400082c119023e7c68e80a70d2a06340148551007a0dc421188010fca1e043c942c18006012407880af0e621ccc35a817301fa05e487080010d9a323434a82c1051631e413a8ad88583056485540fd8006012407880fd0e621ccc35a817321c203fa0b9c2990292350c6928d6707fa027c03d877910e21ef40b9800104de325214bc03d06e2108a0b9cd3522c6065c0e581ef03ea422c65840f98532052417080f9080a05cc0bc82970012029c399871f0e46138214bc0012122323413cc07b0d2a410a0b9c14905321cc407c87330d6a03f407f840505c205240048ca1212e32b414b8d0e81ff000438f87231906323414d861b222503e6170872102b2000464a8d431ace029c1fe809f1a260b948238cb103de07c485d8d3503060b042a540af81e2000c00080af191609bc13c40af82e603c40248003000202bc07c80ff05863244137c0a70e3e1c8c137803a8587101414c81490d9a137c84d828b02aa438416180a321610b0e45e90e700fe01ec0c6877d0aa22124410853481ff000c07887910f8103e60bc80f8815f0a640a480010d9a32546928d6d014e45cc26f909b04da0a2c68981551f7e064c0c6811d035e15443dd88250f2e208c07d8533015e03fa0b9c04900060a640a4800105c205cc6458d391ab645cc6868297001232aa13ccd0d1a721ccc3918d2b04220a6c13c4173800603c4024817308ce0b841618787051a1d5c29bc15520bd0b0e202817905320524399871f0e4622f403f80830586138610b876503d50b0e00085491922439c03d877d10921f8441082c30a7209b423180e10ead119e0bc82e1053205240008c951ada45cc172800919610b966898297812207fc823417980021c7c3918c85014e05e4137c00f004e44fc0f54179800200ec642417382e6000c07886cd0e6601f40aa817905161e143ab8211217505ce07886cd0f0a05cc14587870ead05ce0788049000605cc3c8861882e700043c88c8281f300043c88c8481e3012400182990d9a1cc418080f101f2346c69c8cf705ce026c2338d5b02c60a2c14b8cc281f303c4041873100060c0402486cd0e3e1c8c07c852b02c60a2c0b981e9117a09bc6748537196909be0f786cd0516426c14c814904de0b9c04d91110746411a137c6cd0516426c27087231a2e31c48b68aa905ca44347d18aa3213603d44608067156105ce366828b0e620c0414c871f0e4605cc1378ce919d6340c65a82750f6509be84d814905ce026c88883a304ee01ec3be88490fc209bc30d8d15052f09d4554426f8292349469a8275233905ce38f872304de455c8b540f98e62000c1808049052e03e4678908702e635021d2c7210e3e1c8c572866f15d503c639880030602012414c814900021cd439080f1191634e467b82e701361dfc2338d5b074a009c050868f07f627921d2ccf70e6a32ac09d83a488cf33dc0a487210e4645cc03d8b4715e21ddc07a886f0f4605dc2ab8d5681e31cc40018301009216e433580f908ce03c4000800918f903c614c82e701e2349439887330d6a16ec68e40f181360b9c0a487350e421cc43e8840501e2009c050868f13cb1c7c391808703d207bc82340f18292026c20282e700021c844f2854f08c603c48558c7893cb000438f8723010e07a40f790988fa30b9c0a480010e6a1c843988c95004e028434782c18e3e1c8c04382c103d207bc82044678a560a6439a8721027622f4043854b0a9e1544231846719d2340c8dc8c9f012203c48558cb488cf0524173809b0fa2328c08f84668fa30524233811f196210143e844678e421c7c23340f98e62000c18080f9001200043908c7d0a92445207cc8bd00fe1cd409d9089000231f407c8c908cd71cc418082991a2e33c484381731a8219ac3908ca7011e22f4043854f08c603c48558cbe917b1ccc38f8723042e07a20b9c29902921c8426f8b4702ea05cc29a807b224e20822dcc73100060c04024824301fa0a5c0cc85b90142103c04445bb8d2a2d722dcc7310e6a0a5c39086cd081e16e21d2c11f11d50666000871f0e4632546418c7d0c360a6c2dd40fd8e3e1c8c1379157164101260cc873300061c7c024823b0e4607a40f6821701fa028c0c882990d9a1cc404281550d161a1c14585b5152e05640aa80011902152463c9181036209d48d741998e66000c38f804904761c8c0f481ed042e03f4051800f0532052484680890826066486b872304761c7c0f481ef0002) (q (ReplayFast.packedGroup 6 0x1fcc3d0478d8fe61e323c3c82d10551e16416881c8f0320b440a477f905a202a3bec82d0ff91dee416879e8ef3214c423477790a620fa3b9c8530ff51dae42988348ecb22044204759910220ea3abc8250f611d4e42487a68c6f21c431b474f90e21eb2397c87f0e5d1b2e43e872e8d1f21d4397466f90e61cba336c87b0e5d19ae43c872e8c73217436542b78fba0ada005c753001518de3a7800a8c6b1c6c8a846338e7e4012318c71f0c6513de39084f68c3b1c7c31b44f98e4213e227dc72109f513d639084f48c331c7c31a46158e3e18e22ddc71f0c610a9639182a489fb1c8427e4007873a001a2dcc00121b915a637790068a730c3c7e2453580023252299c001192113860008c8e89b7000464644d58002322a233c0011911108e0008c848843000464143d7800232021d6c00118fd0e960008c7c8747000463c439f800231da172c00118f50b8e0008c86858b000464942c3800231a2160c58d00310a663a286b883ef028c0358069031207dc0c342978e923e5213bc663042109be26086f10e29092e84f87bc83ef1d247cb41cf8cc60fba03dc07b058907368bf82c48333159c2b4873c81ff05642a740fd8a96153421c84fa80f720943f140738f6e217c3ef40078006136c001908104da000c83482330e460bc48b382db210601f40b2807301fa1c8c001823305e20b6c03e800720ae1c8c001823305e20b6c03e80ff04bd001e136800700061c8c11982f105b6059403e906922ce420c0008c811922320c2018223032e097c0f781cd0f7a21c43bc81d100f5001e03980030e4608cc17882db02ca01f483491672106001c07ec1f720b203f40f7800f0076000463d8c7d0a9231fc63b80b10042047c047804d01f61dac437878e800f1c8c001823305e20b6c03e906922ce420c003825f20ae03fe3998214800f00046408c830446186c0038c9480e7000c391823305e20b6c0b2808520d2459c84187210e3e32e46598cb50ee6332481c840300e603fc61e40738006459c391823305e20b6c0b28cb3207231ac8348cb5048a0ae439a87210e2e07dc09d8c97023e01cc47088cb11ee0aac1eb83d51c4903fe38f8cbb04ee088c3458cc50b6a027482981b480e71cd439983f4809302440ff8021009900f600587590f75000e0018073000600040cc803d009244e43988301000603fc0008c8518fa0b9c0008c83190a1ccc87d8c77042607d451f404980060004024819981fe321a024c00320921b341458731007a0c0402480ff816a448c8164049a09200046408c8518f231f413a82e712bd00f60018073009200f400180ff0fce44b40078013205a01f401d803d227200046458c8300aa186c64a40ffa22e03fa0b9c01506a103fe01e80030002322c02a8c95000244e4641861b080a089463e814303a201ec3bc88710f7a0a348a081ef039a065463f40fd8e3e1c8c89d403d800600f4039c1530256419a01ec03d0093000430e403d80064124366828b222e1f9c82480010e4232046458c7d18f208a40a18275000e3254202861b190643fc0fb81ef18fe31dc047802100ee0e84563400780021c7c3918235191a07441fe807b0ef6217c3db8007036a06440cb81ed1905001e11a871f0759000e0019139000e015483f4007800e012400090e1190d001e02490e100e60a6c01e800322721c8439180fd12fe0004003854881fb00046428c8b0e621ccc64a86b501fd01ce0248003227200048708c82807b012400191390e6602ac03980fd02e600f4055823102f30be412f41738002322c8498c9481fb012405580032272000464190570006012489c80ab04621ccc89a82f9009103ce0aa8088815f08c438f85c922d101260248d47000644e469480550512186c67a8001190e002421040498e620124180800322721c8c0578d3919ee34ac17390a2815f000c0248731060202bc89c8073005203cc01d87350e421cc403e80810a9e152c2ba84bd008103ce30a82e30536350467f82e7074902be89c8001190a03cc0038198809302bc6a38003227234a403982890c36000464380a919ea1cd439887330e3e01246a484210d5e009c01f8399072e352c2ba83ef1a8a15641e48bb8815f02bc0008c8b000601cc6af91391a5605240e787310e6601246ab84d50d5e100403d80fd015208c43bc877d10e221243de87e122a605cc8bc40fda27234ac0ca8d0c815f000c03980fd015d05ce14d80a9029208c41708259233a42a413688c5001e44b207ec2310e621ccc02486af0fee03e62e681c0815f44e40008c952126320a039c00300ab10441cf4049815208c489c873304c600f682b82148007012401e800319ae000463d873304de334466a821108d1012601e8cdb0006336414c8cd70e620c0466782e7009201546728cd70e621ccc35a85bb19b9015666c87e700aa0e8c84a405580e6015466e40738136050c88d405588261c7c34686990d06171c6714049800600f466c87310602335c66782e719c2333c0008c7b19b61f9c39a87210e621ccc66e85710aae2d0c1d08b2900120fd201ec003007a351c68c8d37009202bc144910300aa05646a4809f0d2a01cc0008c871a16087482281f104de34a2057cd191a6e01540ac8d491a16104c0578073828e01ca057c193013e0ff410e871f0f26457c3bb85b510de1a0c34587cb0d1a08ec874824a80ab) (ReplayFast.packedGroup 6 0x1b627ffc64b1ffd40fe0148040a07713148125039864640b62bd859ca00f14842b850058872333c27a4fff864217b42ce43e1856a0f827f3c73b027600b403643f787720fda6fec57f1bf90f86327804b0cda1dcc1f04fd98cd215f430f4fd7865a0cfc00c4fc7825240342264173801a05ca7e2c02f00e13f0e36d84af0a1a38da7dfc80f08d93eee2888d5e9f63147c3a487bc9bfb17d42d54df99f6237f41e48df89f630f341e98e6699570c646554fab9a1a157231cc6391f531dfc2234fa38cb21cf27cfc3a11f093c4e29383f49de319d43584e7f8cb239ce2bf85ac9caf198410a4e3f8986118271bcae70cd5388628a81889adf35bc70cc1fb03e23852703c74719a135be70381f51d9535b62bd859e9ad70b7c1804d67885211226b2c49b0a5a39ca13dc6ed04f5357e2138495089135767ff84489ab707241d08f131cae09d47784d598742188a6abc73b027516fe2df86d89aab19b43b0869a90a321443364d538cda353e3b5859c853b1c74156829c9a971d8c2244d49990e19aa6a3ccc1088d351611b819d0381350e1be8599134d27364e689b3064226826a0c40f1f9d0a7632181c90cde434c14e4d3f8e6234f60d086d89a731b640d082a89a6f2064413855c90cf0c1c4334179815605e269ac193034d34c61e483db1c4134be0ae82a3022534b60558d2b82ae0222694c0ab02b20222693c41106d9349611781e704c619442dd4d239f321c02690c2b105d5347e21d848706261b6268ec439192116862bd85a09a370ac41238e249a332c2c3104d178d3a1d844344d15900e211266bccd705ae055c0c3812b0551217e42f8e37080a38ba689c38106ee39a242fc3fd10bd1e563ca8771009d3446119825e9a1f08cc16e4d0d8f0e1b2a685c2390111342632a86309a0b08f40df4d038b12340637b86d899ff020403f86868427095c331805f0425092e10d82490496072a67cc5b10cbe19840384cf7881e0db2667c409199d33d625b84bd069509a610680a500d90986134807f04c133c646382b315c133ae213848f089133a628e873c99cf14745684ce58a3a1182671c43909ed338605a811299bf1b3439e4cdd88c2336e36b85aa99b310cc8124cd782ae335611c82dc99a710cc2304cd18ca21cf2667c30f06d133363d1884499971cfc39e43538cb21ae21a4c34900220d4a664c66d0ec21a7a662c02f07ce0c241a54cc38e2a1b3c2d64cc18efe1b2a65fc7410e7932ee280855c99730ee44654cb582120aa2659c805106216743638446996317fc2d54caf8e9215aa656c7450ae932ae4038446995319b43bc86228f8b1d943e24ca7868216c2652c1dd0551328e3a2873c8faf201c3eb4ca18b0216ea64fc2b9054d326628c83b909e9325e28d8c90992b1dec3654c93904e156a648c10909ed323e19d8fe6991b161400c4c8b8efe32264359010990f201c2244c8584720b6a641c7470e7932064138829100a219422486bf202131fe0ba856098fb0c642ce4c7b8b0a31e62c1801898ef10cc27a44d784a6135a562c503158931d689882ea98e706040bd808898e302ac0c34c6f83ba18c2636c79d0f1e219439786bb202131ae89486fe98d307741524b29898a18ca585c86510892b9e432901095cb15ec3114ad18e921cf2562c42909cd2abe11c82a322012ab605180889553146427d4aa1860e0e1c1b34a9f87820f14184818e953b2a7c0a38a9c953f2a7c71e814f1cfd2a7e0a6814902a238fa54ec14b0292398254dc099011a025c70c4a998b0e16ea54bc02700d5288e2a1843909e927960ad80b90225257e33183f68ae713bc7c7456d8ae61ce42b648ff815200ac7d4447788ee13d2470c15b01b5232e21c85150a7613d2462c0b502a604ac089480b8ca6202a45ec113022e02f427a488182ca1532160c58f058121fe00a80b706de21f62e785d30db10a1e143887b86260c4436c48798a3e0fba43bc30d069521d60ab90b090e70bec39e4871a0ba06ba437c40f06dd219e1c4836890bf1004718485d8d5a1cf2429c16301b5212632a861c908f16042d548418a0219aa41fc23504bd20ee0418186906b089c85b48338cb61cf2416c5230e7920ae15482da904b0b2c04448238cb63e92409c1651025208625c843120492076186834e902b104c3f2481384823eea405c5810c392006328861c8fff103c1b347fd87b6013a3fdc5c706dd1fde03f807d05b51fce183834a8fe3005c1a645b7843a16dc3498fd90361184e3cf86128fcb090434447e3860e0dba3f0c06904ee01aa3efc07d05bd1f7620887db860e0da23e8c65704211f2e0b0905e8f93191434747c184820b6a3dec6550e791eee183834c8f6f1cbc3cb82ea861b0c3418586d88f671b2c3c3855a8edb0874048802103fe1db23d8c429063e111a0fbc02d026a07da3d7cfc70915152600085488f5b1c847e146238e32188a310c7190c41187e38c861e89c71c6c27145a18dba1682225c6df0895113e36f844e889b1b7c22644498dbe1122380c6db0e010a7638e829c89cf1c6c27344e58e361392150c71d05410a7e38e829e8e0b1b6c38244478dbe111a101c2b10405167636e859c8b3f1b742cf47a790ce204a3c4c8670f111e8e43388328d1f21dc347479b90ee1e6a005c85f00151e8642f87ae8f3f21bc66547978fe61fc23c9c7f30fb51e463f987c88f1f))))) (q (q (q (ReplayFast.packedGroup 6 0x4906920924311e6142c48552438a1a144c5ca52418a1e142428888f8a47f24542898b9ea47b05c43db523b8c8218fc5e152398efe113a91bc6e5168148d615c82e8a46715fc2f885aca463103435a522f8882044427b522d808e085a660ccc1089d48ae3918d02a4530c3c20483bea44f103434552258c7e1a3a911c2d30549488621491eca43f0a940ae81148b3f1c642bd863f1f92167a82ec7190af618fc82e51fb80fe02048fd521d81020f1290dc5e713f548660b788e2a42f021416e4845908a1e8c8165215918a15ba3ecc7d90541484e041808523f548460ae82da9927206464951eb8c8a47aa907c4a50e09483619b90b2a41710ec00c5155a2aa4042572c63f15c948263b2884ca40f1af437f5205862e0f128f6c7190afa1b8c42d91eca4071134900c77f106d47fe206823b23f547f60d085aca3f707b400b83c4a2ef1b8c8bb8d1ca3f3178c82651f7866e37f28fac3190b5547ce0ad80b9022947c62ed8704a3df124c71b51ed90c61c028f5c5e923d31a3c8f3c8630e09345668a8448a3cb423c1e251e382e204a28f0cc950251477e421884f0d35477624c84af16dd476e7dc86d8a3b310f436c51c78c7e15ec8e39038a3af10a4562900ba016111a8eaccb310c5474e744859b1d55474604f8612a39f18fc5a451cd8e8a15c2645cc8b089d472e252844ea393095c10b4fe99fd21c128e3cccd0c4547163348bfea387318c20d8b8ca383131c2b551bfa17e111a8ddc3370b6146e619c83f8a36f0d142d851b582a602228d9c259226146c61a283f8a35f33342cf51ad845e099a8d5c8630dfd46a611d86b2a34f1b7465451a58bd640e25bcc171024d123e25184a5091e2de2654c7190c7e15ec65451a384761a1a7e3c5111f8d46862908d3287c3144c1f0506d896641b2636c6db18d933c63728cf0a0a7177c829519d814e010a43fc41110fd168631f85a0a0330abc80c412f82a604ba888c657222101460108050a07318fc81c43f78a320fda69ac01f1a691ff604987fc9a5b08cc696519b8cb61ae243ac0a310e9454e11291529c7f147471f51958a364652876c15f21d942ce29390b29fb3055406e4d1d8c7a3f62675c50919d5238628d8d1c8f5b02e4470400180021eb208bc7210e46046400a871f022e02141e2910d82ba000a650c65319412a5e0af8a968b87170c886457382be15ca105c62707d6082c8ccd191233201b2648c3c1077e005c18a8c9103d54666007801103ce021c1df5195821213e28c9c73b0e6e46028c8c07f0102079c00b83bea31f104c8c6c23b01112a8620784791541460e20c855aa303130c2b5517f90ca1c028bec183200d1f1e3e38204a2f712e42305179846207123b3c6450b390236046804f0ece00da8bbcb0b202145d62c086530b59335e1798cd6a2e70be488a51718826459e0b2854a8d6f065c35b4cf1884e459a46eccf105560abc46e48df85560abc46f516f92360abc5845167a2ce124c6ae516d900a11228b1c50322c5168619285a0a2d745ac8b686470c8a2efa8b6d16b189e192c5e6516b8c7a190431f8bc0a2d3297c3248c00a2cf124c213846ea2c7144428788f6a2c302ac2b650958bd642528aec6f90dee0daa8abcb890cd22e328a8c9af0bc626a28a6c9a7212b17bc4ff499f864a0c8c4cf502b890640aa54bc0bd212906be0c98229035d02860508a96a28b10cc27b514182be338289dc093080201da80cc507203144d636c830d2267162c00c51318e8e1ad2894c2a905bd449e2e390a09fdf06747f7511f817a13cc08d511b8caa16341db85ba9c43097c32e8266825f04bc7108114a22b02ac0c3818d04be099c889c5210d0b1d1486246838d06021c342511183ba0842886c6cf0da61b5c0cf910784620702882c193035e06ac881c74f0f69440624a849b09422fd287fc0430082020487cc01106cd43de325859ca0a71b8c2bc90530e0143d63b787a1035143ce2818429088d43ae4318503085243aa878c19321451d7e3af87049a1b34342b050ed89e204523cfc2210f3d43ae4028446a1d3110c36c50e78cbe3e92872c6d10515438e12382b105dd4376292834aa1b314641fa4c898dca11ac3c08c88a1af1be4145405183fe014286ac193035d43263b18704a18f1b9480847cd8e9e1f32862c65d0e7911a623484209bbb001c26a4d7b9bba0f4c6bd50c382120a9a860c5031acd42fe3b186fea17b15ec31f859ea1771834305857f0b6142e63a3904ea16f0ee42dd50b38cc6019c1fc50b18a2e1cf2856c54b0a6542ae284855ca153198439e50a7884e111a728ce511b66038c7434ea384ea3a8a852c6610b65428e10e915ea02f405c175507d8dae068a3fcc2a703d91fd60c9822b03610e9e2928460804f009c83e439580560e52193c3a7064e1fd43fc50a188220da284fc0850102063284dc08100fe1a2a84cc3e7212f0c241de509589de046a849c19f037d034e0a380b101a5424617982a4a11f10ec846c3170db1421e18490858062006235bc22303691ace35987370d6d420e0988ce0a0ff14641d88a22a0fb028401f5071868e16c2836c17518eb31d43825067830a15c2699cd33027518a62068629062e0efa831cc73200d417633687790c3d416e22e83f8a0af0374145505390c620c42ce4fc780960ad47e3504f8e461cf2826c6e30dfd410e21890418df2) (q (ReplayFast.packedGroup 6 0x128c22391d70efe4b6c1d086cb16b60ac4547534d81922fac9a68b80a69f1c8c37892f50db14d361e38a4901920a445f1831f09464d249a5cb47056229d29a4c6df258a3302809c31f082a128c80990f2a6434c845c64ff3885a14b47f94d1d882a34325b4c7190cde1d94347884f16d20e8420c8d1d1f12254a5b4c947048e3e2434e841b0cd22da29a3d30b2546003c00b9345869616ba8abcbff167a2994604915716e94d0e8d8865f25ea16aa9a0cfef267f09f415251c3a57a4b14347884f18c62e3462d85e52385455e2f29156a67b2e845f58bff18120e8468e533b99aa01f40ab8fe6a63b1c6452786cb0f0a1a3c427933b267a4cfc8ab931ca67f2cac7c98b46a67b2f4c7c98c3ea6774cec5324cd5855233541535157848e3e2434e841b22ad4cee38c868f109e2ffc59e8c090cd24ce6123869ca3872a3c8e18b5b1f12318a426c33f0b5d1d663ac884c9777143c5dd4995848e2652415d2c90e4604ec7f3807f01020a9c415919901f94cde16e82a6a66b1c64632533388721be496f533188160efa944c2a9054e08e4944532f88724b32658c7190d1d1efe32c8cb0839717fc32c93148017065400587bf03954cb62bf85aea3df1b948f7532b8cb248ca994c6590b6549860ba82ee97c749845f1532788520e84992c4a3063e105422383dd0ee71dcc4045323848e0bba990c4a3063e49a252fd3210c9e190452f53219736190c523531f958a2f541d08c64a63b295453a8f9388523e4a944d28903ce4c6e007801706954c6638d871918552f8e5f1850b0a022e4a5f1cb950a0a2f8a98bc6bf1a8d4c5698585aca41f498496292db241d4c4e2bf8d00a41f1a3c5d78863241d4b1638c92c4975f49845c28c31261e12a49344a49975e19043218a4897732ee4320864314952ee65dc864f14f14c464e785e713414c3e5de831f1709346668c8700a2d345a431e864314c146fe36486c1237d46c6293865f00c646c2986cbf7095e2dd215fc4b317ed01ce03982bea193432422552f58b0a160c97a530b8b0a4a8a984c8e10872151498486f919aa0aa2984c7230db14c1e3718bfea60b31943218a92a3bb0ec41f74b838816153224bc2471991123e5c1848f23ba125a8e5c5092395475e28191d6a60747f497a53019eee3aec2ab8f80a5ff068c0ef808897074c0497f8b82a6032f5c5fa849d16e14bfe24984a916ed2e0e5c184911829125e5ef849716e52b5637386e315a9324e31a852d19254bf62be86690c414bee36d8e36a5f308bc0528262a5ef126c53452f580324bce08292a2a5e3128425a8b769e9b4bc47a685591d414bc62aa85531d394bbe74f8f4b0aae3d42976c58503454bae0c6813aa5d3021c0408262a5cf1c6c38c8c3aa5cb091c17452e3845e079a55bc6e50dce2ada970c66f102e3e4a96fc7230b0a1b6296dd2db0c824b763218a54a5b72a3c3278bd0a57f4afc321863d15214b662968c931f094b5e95c9010949f293c32086430c7a29425bfc419082a2dfa686c4b11a1929be5378c390c8629c2537c63d0c9229ba96ad2d50c82190c52952d5951a193c5e74baf94de193c5d752d381de3e4a968c43109761182967c1bb259b1764965c41106cd4b260b282a6a3ef197c8fb52c78cbe49ba82bc6f3054a0a9c7f78101020a415a962c71b18794b0e629832517a149a638d9268a5831a3c3f482eea57f318c3248a8ea57b14242808be4a5771c8c89a4a4f949e2f343278a8a989f0c241e14a4f8c8e192452747a78f4e206a540cc4f0c92191454052b98dce2b5a627cc4f0c9a2a2a95bc6e318d54ad60b78126a56719748274b798a1a2de2958c64d20a54abe3919042a55b10b427152ab8dee162c36c52a9805a029403452a7a54e30bc283892ea54f14042868924a4bb497405a82a8a54b0ac468652a385520a9c11c81e6a53f4a7c280850b17694a8632d852321714a7e5de850518614a7620a855a98d71b6c6354f999f321bfa94dc6590afe17c42d5529983b2085294bc6e317954a5637a86d8a5270b441525291a522142c28688faa5232edc2898928a51f1bdc89a528da51a2ef42898930a51b142c2868904993f03bc64f524d8cb24932945cbeb0a0a2e82944d27703cd4a1e28288f2a36719748d9490ba50e1404283890aa50f2f8c2868908a50b1abc71086b29a4718fc691902ca507193434752819f5240b293fc32320723ea67d48836a4fb148408a82a8a4f7109c60652718a2249c280ec527203949e692383c0a4ef16142d852758c9649ce1928d46a4e3140c284891ca4df1c8c7d2526d8a0649ae2878bb4a4d310a46a352678dc630da932c3251965498e15886caa4c3140c28785091755423e37c908ea4bf286c0688a6aa4bb0aa49118114a44f456c913525b8a3e15aa92cc1c715c948e691c88369f87190c7e14c8d8b6616b41a28c8ca2b7456c35c5165a2ca1ae2686c1751a19495e055883b04bd351e36f8d46a4ab02943595253808e04a2928c23b0549203615c82a48f1b0344406878d01d5493e2f69038995317e435745a1864a190436f86cb0cd632a43be87a307be07ec2d0508d862a4232926c73f0bfa1aba925c63f2495491e0438081248d0b1e16382a6977f2efc326864b149d2efe540864f177d492e3218641149949262128448a48f097c918524580961b2c3be83dea48716c42d685ff0695) (ReplayFast.packedGroup 6 0xfac39e51c382122aa464b83b1237f4b242a643eb8a3604241538cd52592055c27c83eb027511c6068847090af215c34f5199848e3e243f682e8a3230c8c93451578f0a30b23d3c7a708d9404e206908d07893f9e00b84429f270ac47d54f5787420c9487991d7101203bc3bc925905512f661929268977f492c5df4ab3956603445ec4d0d8e464a8c15480131a193cc643d836e9a1b005c2218d3c990f0c949404b7d8916103c2a54b6f863e3d6c7ab83cd1c5520ae258849b16dd072e0e58109054e4a8c00b930b10564b1c32f930305ea16c438783370e964c24919836a96ef12ac24a8b76905703240848b7d05524a8c153851b0e462ebc643874b0e7a324c964882b19aa06349998cc981021532649c51b09f232448cc9191010a4baa643c2a7055208e4147934505ba180403e81571fce4c52616c7190c86498a5d7c51b02121c8c16582f505e6413c7f38081232203f48ca47ed8ec21fb25bec659251217fc98a4a498c0209ba24bc0bb01bd072e4fc81cb092e0cdc32f80c525ea16c20e5ca0f092e2ebc4f680c917c6072c24b92c513ae29245be89c5094a0e8420c917725b2278c1af8a0896fb10a45e98b7d10363e4c07782c715b21b9c3814b7d894a321a524c4a5149e1b6c52489c5094a0e8420c92d9094a45dc36d8b7d254a29ac1af8a8896fb2d5c1af8b40949310a45278a9116ba0ac46a4455b8efe11220e5c1cb1892072c24b8a49066e197c2ad8c649493072c63284970c022df452780c9257a4b146028a8f17a2318c36f8419094e4a941488b5a8397072c61881cb092e292419b865f0ab63102524c1cb1882125c30080c917c62df452492c517d629d45da8c3f0dbe106425392a505222d1a5dcc65f066e156a0e5c9f9142a0a4424b81cb066e4b1c32f855b0e962ebe2ff8b7c8ab718042d941cb8a02125c96280c925b6156c5af8a9318160ac436f866f0e5e205c3cb931f01de0a9c0e582b925ca319a2adc0c913ae125c3008b7d138a125c391826114262ee496292db0ab614b41d084a7175d2ee606292f4975f256c4ce89e3048e1bc426086d91e6210ec1e1455b8dbe14042ad8b2b14aa0ac42538c928ab710a428083a10832138c40c8827094e156a5bec0c525ea29b632c85ac9487102c1e04497941e27b424b8a43142a29b44fc80c913ae4b1c3a389b1095e284c2f78705085214046a54b6988761b625a1cd4b0e0929b624b8a43142a03245368bbd170a2fdc1d0831f095243cc8eb877f01de21ac1638f8d159929b696d80c917c626c44e2932713ad297e1ce83ee9487032452f8bf714be312452f849714864b1461892c70e96140c6268a7f170a2d4498186430952176c2f88b7c94bf032452f8c0514be125c52192c501922fac963874b019214046058a6516ea2cf49818643095e0ac42ed85f1260e31aa52fca0f0a12125c52192c70e964b1452f8c41168e29d425293030c860ac42ed85f124ce31aa52fc50914be4c1432184a52606176c2f88b6894bf142432f80c514da12945a193030bb617c45be8b5725ea406c431880514be43ca5bec6df16d20ac48f44b6988521b7c32f80c515124bd48f68a5f237d2d0e36f93530cd649a457383190dc64a6c5c44a6d8a12197c5af8b911526128c15892f524d2297e18c85b0948703245218bf714862ee424b8c4d14fe2d441588bae948703245f18497258a297c0648be3258a290c61e842925b62f445c69351264a137c8094a439486176c0648be3092e4b145368a49176a31045a38b8114ea0c7c25782b1262e31aa536c6df1486176c0648be3092e4b6c536932716562f5452a82b1241d29b636f8b9126a6483a521c0c917c6125c9628a4314bf297c5d08c0b14ca2dd459e84150db629b2521c6df01922f8c9628a4314922ed45a38b8114ea1054536c2b11a19290e0648497018a4d1c536865901de2f8c96292db1486128c9a88b2b14aa0ac497a91f524d129b652786df268e03bc5f192c516862ed46208b47170229d461f84150bde29b25a1ca4f0dbe290c9a88b2b17aa2f4c52a85ef083629b612382b11991290e36f935326422db224bc291092d21461238850892f290c24b870f258d125e0648b6917ee2da452185fd149e03245f185db258a1b7c8ab8b7d14da2d0c5d58c2d0562105c24b515781922da44f9934501de2ef49878b85074212ac8eb4b69948617f406485f316d2293c602915724124cf25b4c0c9268a03bc5f18a430bfa17cc2ed86df16d24d2c527931d23852da636f8a4f258a4d349a88bd314aa2f4459582b116d14d3636f8b8d26a64c729a2c2a725124d0e147933a9487290c981d1b126860cc432f9303055204146464a4394864d145de5349902e13929a2c0c914862e845218bb5258a0a4452180c917c62db425186df268a4b6c52a8b2b17520ac42968c9382ea3eaa521c29101920f1c9a380ef14862fdc1e38bb901922f8c9628c9316fa29b45a1831f09560ac49a44c93878e2ee42148b85063e12ac8eb8d4707422d2c1588a7894870f1c0649345268e03bc5f1934d14862dd420a8c92a68b031406492f5269e4d12649c4b119262f82521d34d01920f1c148934701de2f8c962935126aa19043278a42a6ab4b1414880c9078e2f8c9a380ef269a4d4436f932126a72c9c1588a44a69f10ec9a75321a64219bc40b8f92a6a310a436f83c7063e))) (q (ReplayFast.packedGroup 6 0x156c63247c583960fae3a283ea8ab7072c3918c271816109c138874510450fae290904e84e32a4c5af82b10eca1b746338247040a3104281855a840b072c2908109054e0aa40e382391fee14fc0bd919502760e740238ae50f8a0812132c29104e2099428189d684cb072c2908723197e0fac8eb8c0f187a2fac61f842704ca2e0419191a5106e1dfc2254265987e29d45a382470e82148426391c120ae05640c0854f010e104c1328f390cd230dc3c0c6ef24cd0fae08483eb054e0b441698ff684e30a445978723039614848eb8a8104e2072c6028cab0de61e045ad8a8f22ae2e32655c1cb0a4230142698d0d01de10a438d87410dba2d6c54782b10cde49a440b832309ca493c5c64b5d8646402c27242718e46072c29091d715022cbc4eb8f9324c61b8437982708f0310a426987410a42470482b852b02b233542a780ef025a102c27283f11956206a138c4290af61c6c3a086dd0a422d746128a9123222b641588c2d2382415c34787810a5605a43f4846d04e23482931c723039614848eb8a81165e3e4c4eb842909a63434080926323232d745488b8f22af0ac48c84f9393ae10a438d81cb0e4614848eb8f93254a455c37786f30d061d042909273148a2a2426391c120ae19a40ac80dd24be39da939c6dd03e62e245ab9057048e0ac40b492c0a2af275c21484d30396148468680ef0202498c21492a522ae2912931c7410a42131c8e090570e2a153c09685db0816498c940515788524a9438d87410dba07cc93991c124ce14ac5ab915709c94a9619185eb250149ce21486dd0ab62c9a933c741098e4082597cb2f192627b282bc741098e15d268dc0810a9d324e08482a705920b2c7fb4b2f8e46072c29091d715022cbc82b82b905a20b4c7fb92c5168e29d46498c3e965f072c2908723197e0fac8eb8a81187a072c3918521197e0fac5978b471a36109c6074d1b9a3629d2927c52b2381346e36e855b8ab630b2597c1cb0a421c8c65f91d70dba493c82b82b905a20b4c7fb92c517ce296468d8b2e9fef072c0848ff701120ec429e9194a49f0fac5f5524ba496140c2828b9ea4972fa42878bb296d70c8c5b5513398062d645e782b124e53fd6214842d17bd07ce2ee866903e530462508c109f7f0d7c2684e25a49234e23fec7fd1f21072e0e5924a8d3b1c8c08484390d3a4a8c15486f91a7935b638c850525c1359e37a8d5f8db231762c49132975f196c19a83ee909f4aac00c41cb839627e23fec863100a357a3d3cfbf10c11a76084869d11c1150e08492a305523fbc2a1469d8a8a33520e5c0c9039507e621687a68397275c42781cb03f20a3434e8c3d25721c0a34ec69d1ada27b234ec4a50bd227b47ab8203938a080c50941f993ae213c0e581090ffa0a9c15492a304063fd41658fef0a86342c8f683b1084a1b448ca81f91026176c2ef85e90d3a3172427c1cb109e275c2d08baf141e129496286db0c7e19ac4038d6713d92ebe4ce82b112b5213e507863f0396275c28484a5109e042495182a9054e1c8c1408d3d24ce109433381f90bb6177c34e8a08909f042415481c70a36072c66a92c9192e13e4212839d089220243bf877910d62b9496b454382120aa40d08017054e0b2c28d88e10872150c27d92ff1fea0efa3fec109054e2ebc15447c78cb60fe20e5c1cb14291e8e21d8d028ecb193431f8a8c84071d1c90441a58562469c326857b0dba19bc3b28621080a19ac3d1924f0d1e213c2f4824704061f1c41c869f034a024c3fe83250eea10723c8c6dd1c49080e2f48791040535b621481f89a2b0c94227469d9a720aa436b8fef0bb1167e15481c71a2907e62528509168507ce32686dd03e61a3c337859f109e1d9434e81f1238507ce0f9884f1062210c6b681f92385211642291c2a513027c34a82212089483e2ef89f09a97352c37f52098cb649ba8d7c80f10c11e9e37680d10f4d3eae3768faa8f4f14b43d34fab81a21e9e3d384e49f3f1cfc38a4f9380264bca649c6dd1a352f8e618850317ed072e0e589f88b4314242808bea83970a440e58a0117c6072c8d78bbf19264b14904920f1f26271406492890192140436e82b1142618cc68e8b8d16ea0e842d04d378a02126c69b8f849f271b747c985010dba05d44f1852d09363eac2ae82b1104e2a3c40c8f9e9f2714045d48a550a5a3e4a907cc9313d93e4e0ba849b1f2518ce37884c10c6548268d78c9325492f8e0e591af177e324c95280c917c6032436e92c5241e482452a9289951e4a2453252a581922cac5a38b5b167a4a262538f56a35f46bc925c1cb140146be293872323ae492c50941f38af61a740f981fd235e470a933c2a91a72071c2128d159a2a470a931c31907e1492e649852703961c8c8eb8a81133a492c962895b0a021b74904c2b10d1e1fa4904524b8dba4b14907ca7502ea0ac40648beb0a121a3c3f4932295032a0431e86430c7e2a0a904c175264547d661f86351849475e32d8ccaa38715ec31047918f2235b2649cc930212470c37884391a731c8c69c92a2a38704248e1843f23ae0a3c66a808506cd475e8eb8c92a3db146c0848c9709f64b245c14c9382120aa464992c9051e335241cc7191f9240b23c8c79110711f1e15882470f8d475e14791d70a3604241538cd500fa4b240ab87110e1e422427c813b07ce0e6a8ebc51b0e46) (q (ReplayFast.packedGroup 6 0x328e2908ca2a1af3eac80dc4ad2619402e8b8854b0a8e058c86b500397220c7c6054fe3964e2cac18f8b3c9f572e4460584a318992d1e5af8b57164e2cf45a390eb203520ae253882a9f2700c443b4f5780ce3c4a712cfd70c1534562908cbe9a1b02dc36c4c9382ae0b6a648c52712bd31868a889ac9877146c27a4c03882a300a61cc05b027530b6639808900b64682611c6e513c5307e3238c6a980f1c045ecc6e50dc630725c5c1dd196a2f645c54b6588362dfc5b24c03863e128c7ad4bd98cae07745e6c06704292e2e2c0865703ba18c430e840d077a2dae18485b0904b0b244124b598cae1c7c596c52115a12b9e936928a8eff2b9c59d4205895a08120bdc12d02f6072c290848d0e92400a0bdc1cb1f260324096817b0d3b12b44eb417b8d3a2a040bd812c840b1284596417b851e2a4c246817b03960a3c99a86dd0a421c8c1028c0318c22d6461d82b10956125421485031716307c365872f0df21dfa1d7c3af1f6d2cfe603849518452b9e24a8b3e82f70424153817b05a23fda102c48d03960a3c99a86dd0a421c8c5af8c6718160ac41238b6b092a08146138c410df210a428186cb0e5e1dfe3bf8797264605a4132856d089a1cdc2a0831923ca0fba34ec1cb1f261a72563c3f5075f2a7c1d78fc08d3b032434e4a41895a12d45204823895a299234ecae7025a2e340e5812d15ce2b1c24685210d3a15b413288230e6e33545e684ad18092f362568ab50dce2f342f489d2979b348c18c8131031d2b1e2468ac6971b12d42568b7494af12b42508a5682f7072c964817b0ad9203666c880c906f10a4281883696d712ac5c84b5d96ba12ac24a8b7a96bb2f7c24f8b7295cf0324096848d03962b1c34e8d0d0ada302c295882319aa3194077855b15261b746208503085213943c28c2d16bd2b1e0e585210d3a15d42b6873710463354084854f081604c47db469d8d3a072a546ca63092a29a2545c57b1ffd29c63738ad8901b148419a9025086a203439b83f907de04d47e0856c901b14842ba856b026a3f041f84623838e188a3b2c10909f51a760bd812b19a9188e1ce86228b3f01fc03e82dc84170c1c1b542038af6187a096c0c9025906062f685e9135904b650781cb025a082c0c089d713da3d5c3a4920913890606105812d0396148439187490e7a060433289d7051a072c3a481830a42080c563850308522b6431f8b6b254a1b9455582651581080e4eb83c70dce27b4281842916d6080a105c12d0396148439187490e7a060c0c0810919260a9c154813b0cca0bc4105868d13ae13ec21286d10b3e143c101459f8c7e167c71286670efe1acc43591f0825b283c096818113ae072c3a285210e461cf4904899d0d3a2d7431f87190dba0ac43b2880d0a0649a4335832315ce1b9494b8b6d06be2ea2406c2b1176a1d9631f87190dba143c3b2469d839604242ad82a726760a0434e895a8f23201422745438dee17620d2c719180904b654081810a8604b43c8926d151a06944068bcd15162f6461c480d901a3d5c5e9480d8dba2ec45388b8d1859069696281cb0aa2203408e81a516bb29d47ab8a54951b2d1c5ad8f5716551e46962812d25162d72096c9d7025a140c4f6412d933a1e44631899d0f222a444ce8791258a1b740e58c2d05621dfc3c2866b187e49a457383190dc21b947129191184a12f409647918f22203654792c515191e462f492c50396154408e81a514ea10a49528b6b25021b843728319148a29ac25e870510c6201440c812d1c49069615881a5048e071c406879096d717a46a54b5d94ca2cf46048a8d8562238636e91ea8a872a040c08109054e0aa411c854319224cdc1408d39084a275c4708c63258617a486448e182120a9c154823919224cdc1408d39084a072c2ad869d152229542f4850f190d1a7636e869d1037143c4e2469d9c4a1dfc4358c2d246e40422a1c109054e0aa411c86fd1fee0b4c1494271864a2daa132c4bd0ae906060e5826503022efc138855b0d3a206c5468c3b0852150c4704b2f897a32b2470c55b25ce492c899481b84ca0604138869d0396156c59747658cd6201c68a469d84ca06041388c0a8ab714ec4704271839614843a084bf0aea060c095855a830309940c082708a87150c61d84290a06072c3a481830a4245f42ba852b08e611ec25e8d39171603bc5ae427184e2302c2a18c410852140c0e58749030614848be85750a5611cc23d84bd1a7203bc272881b100e43cc1918b9084e34cd43b286dd0d3a302c1388a8d16b230ec158850308523522096c4290a06148407784e5158a14ac1ce856d025a0fc2138c1cb1f26302c34e8c41085209c27c9c7452411060614881809abb3f8c76f4181851e0604153812b1a1b072c3a084bf195714842ba418183961d0425f85210302208c66a812b0ae9060629084bf0ade060466b4b2f98823d5c5ea426584ca2cbc50a4c9183961484042853f19224652597c291165d2f661588bd8965f2cbc5074b8d8efe3452597c55b051e04244f68b2f17c23d5c5d44b2f8ab604240e585210e4632fc33289d724da3d5c558842d01de14847d5852b025647322adc1cb0a421c8c65f9343054d0996132855a90470404964455b8ab6324c4114837a69219ba411c1cb0e92309c6058c4122fa14ac411828d15b5208e28184270dda03446ae846c8ab7) (ReplayFast.packedGroup 6 0x20140e58a450cb2031405f903f263a3b4463d85b09da32ef418c8f931da2113c3708b03034a46425ded15717ee143c5de4f0d8be2333a768cb5123962cf2352ca450d4a17c433a86b28d4b160432c85ad0f4a196438f873d0d4a333c6504ec7889e275a5b5c65916d6490a708c50913ad2d1e3908b469c17382c7868e1b03f63b42705ce0b03e207fc7084e0b9c1607d4763531d8846000c23483aca61b25e4287897a948b1e940bf81390cb229140e58d110a9244dc001873d0d5a0fd495ed2bd002249b2960c0ab03194af62d980c5069544de32c9137257a4b042c183310b554b0605f8c8ca57b4af41df51378cb21ab439e8721196e0f0419883f8a0c31b449974ef18bce282271bc22f03d12d1e21c904095271cf489b813a8a93021c2a44a89845e08d43184a458f4a21762c0871f0cb221723d8c22f03c91e96292852121ae1ec40bf85210a4e149428d84ff0e722a243d28ef114891ec639c865915122a4c0bf873909fe146c29285210a4e2d1c0e58a890cb24b1436d86b90bb61c1443188050f612d1e29385250a361ce40bf92c1261a160432c8e3720c216c2015c02b00812a4e2f886b88f632d1c96d87b1055647a2522cb47148a2a4a0adc15b01b94b0629081cb0b02196496093178a4e149439a85b11f2604cc98ac281054d4b060bf82929de319642f88ef0a0cb020c8324a898e72148429292c102fe146c293930d0cb248cc41f8a890bb6435c32c92330a364b1429085270a4a13fc5a392db0f4a1b6c8f4930f85620aac5174d118fee344241fd09b107d4b060bf85210a4e146c98681ca95272a4c5ea8c0b25823102986c5810cb216c42d686a7194218c4184822f077a1526040825e82ff04e432c874702fe14840c1930c82ff04e432c8549049a1d1c32c85250e7a413c986817f00864c3a82cd05912b607d4210530f8e421b4c38f83ad194e454400182f708d2108a986c73d0da6413c86e85b0a4630bcc1534fab82ba046a2a4c747027219641268549209e1cf438f86d30b6243740bf84d1008613841cf83ad1f5607fc0fd8423084209540f450dd82764c2c05a90df0062000c83ac3090031152609b8548a0c30c2491883bc8a9304e432c824d20ea43749198747051a418432c851b0a4e13fc12692330e8e2a2486b85db0f4a1b6c2a451518786160c5b550dd8a4e19642c08e370b620c240629242a0eb149c32c81cb018a160492183070b6138de71b8ca08f4b302c3d28c4ca0c3418435383012606090486850618cb2149c818c5ad0b66160c801c031069538de32c858124e6300e007801724852a2632c86ae849b096410b413981922a2486e813904992a2686e8659027242e2522d00317a91ea652a8c0314891e966328b9117aa4544620474d8e8e096410890af0601152696d92c515aa1bfc43188050f622a241568e36849b1964919874705c2009c346811d0e7a1b4c1d685b1198a000c17882f308460e94866906105ca436c09f83a3016240c42a881770f4a1ea483a875b01f6152423481ef00b6084412688131a8a1d32234c71f20a211a2818d18b2061418666280030e3e41849858fe500ce07ac23447b196062c4c57987b115ed4c2e00b80130e42046c8308085261332dc0015307862a0ef268dc07d1a354c163fb806c97072e0c27d530384821a2a97fc40f06d14bd675d8de72587038c73a4b25964a0aec56d50dd8cb243742d8858525864bce06291eaa5e31b6c8f452eb8b0216c2973c3b507dd4b963218a0e9fc7149c1db83ee968f3f8c5a352e1a1421aca93dc51b0882041c93d92d9a66213ea93dc51b09ee041c00c4ff59fea49ec5f452c3a1ba1964952c5830b61040e08184f6a1bb032432c9233198a4374391865919464a940e5858119424b0c2d652d78c9e2712960c2b125814b0e32c8139249d4b063279268a57b160c2d652a5805e019c1a590dd0e460c3409882a705020a4a86ec65924664372910c2ad05622bc286ec02f21ba196493650dda1ba07bc01780270cb2488405286ad00da097c1f382311bba3e92910c6590192331491085210e8a493c35a5267860e0062910c02f0192435c0139221254a13842d285db0632499c19880bf00320a4c0d18285033e109450a92b9a192275a952c0c909a1488601780c9198a169486e81ef0cb2488400b834b0a4e493c65081e9010e0da2945c975131a0aec4ce4d1d8a163472910c65903d649cc6504be389664bc22d0c5a117c5469605d86d8a1bb00bc32c926d004e469401790dd014a01b41f3825f0462377432c86ad1f49437686e8659005e49b2544ca2f15262a3c5328a751512286c13586db244149ce30e867903c949b62d685830b0a47ae05f8018a1bb43740648cc4a1bb43742d285db234a196406492670a4e0cc492786b50e621d14149802f06323eac05f801903460a140cf842523d5499e01787f2a4c71b6c56a8e36a49f1a94742873ca46f02141b450dda1ba46940f4808710cd47c600f9104a3d72a4c8648a64a1bb16948d286590e3e328430e86a50cf23e9486e4fab94823eaa86ec1e5002e00bc86e51e58d161aca814c23f03813a16814800285373c747a9829b1d09217642e85aca34b032401780670fe5468608384faa3230aac63551578a12142c5d051518c824c9a899c0c30031437686e873c8eff12cc4c04205840a1dfa875c6f923b1)))) (q (q (ReplayFast.packedGroup 6 0x4f660ee911127af08549eac0a500d54f4e38c863d25f54f4615a850d0d1d4f3e2b593cd8e761aba9e5c40d0fc90b1e08482c6a79308740d8523380be085a41cc63f10712fbe2598bee844348cc35741b3813e0882039c22904ea01cc0d953c78dee0a2a9e2c48b0972428268cc57d0cd2178c68c53c380b6085a9e0c31509da0f129dfcd0d00314506554914109e94ef63898f5a996732cc8d553bb83b20aa23f8c00f0fe14ee60168070a76f0ac417453b58cc239ca9d9c6610b594ec61bb8f2ca75f148c1a08460a75b43ac00c5233882648ca9d5c3b923294b260af92c8a60f10e498347cd812e1f326c1c73304224c723e6c09b013e3682124c147027e360a10dc0970436065400f81f104921f340d341778aae05da04ac099012a3a4a858c72121614ea61048260a74f4c241848002a74b147425b93a380621182800d0a7084e40029d0c4131cb53c362c38f0c8f6b1ed43a781a6a73f197c2d9539d816a02dc27b517b886245ea9cdc67515312ff660d849517f94e6619090f68d931b2423753978dbe14443475395802200fa4fdc9fb13fe28442ee8a0693f74e544fe85e313f54e562ef85e91409014601081ff21ea014272dc2410d0d36166c280e901c6396a6c2cd8501ca37329c9c1c503820a140cf5391803a00846da41e59a7a07929c7c15d054622f29c6c4d302294e2e37e860c9c7b050c71e4117822e0b929c4c39d09e94e1e00a800d0caa194c1a6538584d60a7a977c15f022509e60b180e08443088413c4f4d9e9a4bba9c1c207034508de0ce8237037d056e059912301b502e605c815aa7031024187836ea6ff4dfc5a8816f11d54dfe0ba816d12614df69b484fb09ee16bc9bdc30926614d36329934ca6f31cdc10853778cba08429bac3b915514dce05980de847f08fc0e2537182c203829b7c53d0ad54db6256851125f532ee2968cba8ec71d8c86351ff8e8247fa9b5c51d0e8a46029b4c6d709ee13ec18b9330a6cf1c8428d8cca951b298c2538a7c94b712cc2568a5a94af295c54653658a460fe29b1c6f726c3161c2ec535f877613d29aec2af0d1d411e04f83ff208d4d6e12c87470601403e390900ea3d31b6c28982b323d1477e8ef861ea1731d0426387149c13071c0fd8e08935b197485c49ab935226ac33489ac9edf100c1ff84071edd26fe32389bea6b318f432089c0979f31443258bcea6af07840ea81caa6ab054c08953538cb6198c1305351826204529a7c1e903ca06842dd534d8b0218c28a2c51722891d663ac85bca697161c63753498a161a3a8c1c50b23054d1e07a8634a68b0cec3df4fc99f9243da9a1c8432386071c108533b8cba1d1c12c86b0a667114c36c4c6f8cae31ba6fec33b1bf94af61e0865b153d49c632e86a9042d06be2ea9028807b064c01e81ae96f30acc5bc51c18a3e47028ffc6f125793c363288f0c9923019c64850578a3e415a101c63f04051d9628d8764a38718fc8e14baf8a462eba8bec74922f9242e938890aa36f198c8db502d8c5a47fa653c63f2059024632f8ca680a3024402843f78caa0fda43ac2f310e9491e28a9246a65f198499d4cd38a2e334a7ecc0b31fb14c2e391930a87e73f7c00143f187e61cec1f852838dba4a0a992c5050cd54c5e0188fe501994af625f8714a4f3130c2b7526987923aca60fc5e3183d403628384290892403480c5233846a34a28b2d1650d5d472610b821504a207b289bc05b2391443e04180850d0d31e606b8c03a5fe122a5b5c2810db121762c183330b551a962819268835b41a4001417f82ca0b6a09cc659027205fc3529233042a085c6a2825b16d6149c9998345007e300c32c82170a4e21741e38253042a07bc56391fd1e26004c89b86ad0d4e02141fd83b108163e9408d8c850a660eb4887839f09b60b940a580210359300e5b581390d4a196410b852726660d14997926c96d704e43528c7916d603249924b6b82721a9463c92790cb2085c29292bd0d4e16946018ac716d6328263cc6a50272196410b821502fe03240ec92bd018a1ab405f904f052631e498b533d990a055c0ae813aa67716142d651fda3fa07b299bc6750cfa07b2999c65924f216cc356904e964b2c945af532f8a4e196482786ad042d4c9e1e08002a64b196410a9279264a16b48fe8581158d4c9632c82170b4a1ab4601913f0e794c8e23f887aa643161460152f78032041415352798cb2085410b85b104a616142c081ec96d31be45b44f09a1361ad2563c215042e094c0f647a5854e055c66a46a58cb248cc06486a5091a1e9409c86591e1249e43a28ca30e3e1c84563856a9e131e940bf865924f21d14651871f1e1149e686b86a4a49f12cc5ca52478a76338a8ecd2f714f91a9699586590d4a1d140bf813923b2063c7db8331248e32dc7d251d9a3b2196435287450f4a05fc6518f098e4249e47845059884641641cf4f098cb2328c36985ad07d61d149278f090d694c7e1a083f8a3b31a9432c871f1945472e38e87191641464638d871d16251a9606486a49e1b19d43184f098d5a3444001873c8d4b1a9450a4ecf8dea4762762c1570fee0632704ce091d9e07d47624c038cb2300a6b7cd6f1e112dae32c85b100622daa352c6a51e19455e84d86b29e1b1964768c5ad148b160c2c292f28d4b3c343d281390cb20fd435292db02fe3c342ed870510c6) (q (ReplayFast.packedGroup 6 0x50842ba47579b7636cc6be876d1b9904ce0af80b502661d5aa5fc4f11f81528636786d3289d4a7606380c118b9496e3a2925aa40f15e42ef849329413ffe0b7817511c932ce2858325094a32ca414c4b31fd2407a271c4af253a209c414883110ca481c7ff43d18d961a943c283d109c547568ea8704a7df142c9f754bd8de212ec38a54bba4de072aa5cd03b0da22ca2937c66324dd52de06880eaa96b1d1c12e86590bfe1ae2890d121218d52ce292917aa943528485346358c6a048465d54b180b602b2a57c7e3073552b62628cd8a887191ca2154ab84d609ea655c74919551e9e3d386fe9a2f345c38052658a1e4992880c6df220152a6331904ea94f0ad4324866aa94b0acc33554a38cba2b42a50d2010b391ff628887fca93f1d14a4ec51f0ae1526e2bc85e10b793f1e19284271f8d526661f80f51275319e62f8c670cd231923dac19303fe00843da4df38b0e162c0f64db18c9e4f425ebc3b9228211040668031005a0fda5bbc4ad17c12dc630e85bb0d1308ec344422184421ae2415c82b16ee2dc424f8bd6951b36c45468df2a51f10cc39084b70a76491c46593a5016a0c243d7856d0a6e4a3c66754978afe4a52a4ac2372927071411e82a4a923078c0d1548f8bfa29b2a46c237054a0aa411e815d05b9522e36a84570e794bae329845925d552262188461290f00c43dd54858caa49baa41c65325d5520638e826b10b551fe0b1854c97232e445c2849916f52006160880088fb11f405c529d8a164a72a3ec74719a151ee21386e51a9551e62a7810905bd51de209881517624c0aa3ac0e301ca35f2351c1bb0345172635486a30e7908fe2e4823e91870cdc9cf48a19186228c15588a091870ac415688c2a8e70ad41598a34a8e30ad41578a2c9ccb102c85a4cc18dbe330272ac1130232057c27a4dd59bae0f346ea4e4b9bf239924cfc99f139a26ea6d8c047151a392c0ff8e548047007401080231b6151be43d8366a8db003c00980cc907701fc41d546ba63632341a749cd939a267c18f89a6a8d3031405f8c5c9d8700c440e499f933e27320facf4914aa07fc0fa8ec29e930f6c1e98f48a6bb1c749ae546787f214641e283f0a8cb1d2482754638bfe45d2593c5ff0b591ece15d8b2687a30f241e887b2a8c3072497e545f8cd61b0c2ce520b816e482aa2ec0f126060a92427cd03109d516e32e90b0a8b331eca184eaf855e325480c4e83816a0452717ceaf1d06047c7175457816a054c08a54558146514e016806aa8a314b44fc544f90f60daaa26c51713d92ec63a28cd096ff4c2436c4b6596ca2dfc5d850998c3a08542069098820714fc08150b78caa42da3cac58f284903ee011808f023e1e5407d544b8e3a0abc97d54499d0e1664754544798f616baa22c65703ba0852a21c4190d350c5e18b83c29f2b196c3a28f94a88319447d3939a99a31c7c668543f8e8e197412c86b8a87b0c9487b484d8afe17d4426543b8caa19d465494398e720fe2a1bc16d18e950d635f86bb220103ae38280eb0f1621aa880c5111a913b2612393b69c3b4404a1a84ad09662f5a5f7c4ad17dd34de2968d369c273b2470e8e0d03e2384aa1ad101182a44042538bdea3c314b46124c9d82be046a64dcc9b193a4782a19c431275d491615a864f24894bf631e92fca86319842d8537da2ea4df2a17c493285b109c192850f088d50ae1589282a853195c0ee861ca84f00642c781e3284b0ee442453e3a7c614442868bf4a8471ce4a10c73707dd20de38d86df106d3d5e3318f569a570904695535184c6320c12f4f0f87ce313a769c0b526a13b267648f0f03f63b4a764c1ff03ea3b22a0fc3f10cc63f7c28c83f8a83b1a0c344840d0c39506e1d987698caa2a623abc4e9022906a611b8214806f064c00f803703521d5c3b4507ba0f6283aa0cc19f03814f363a293cca80f0c1ca0354178cae085aa0ac3c5077e146427b45d78ba2175c36c54139a7a07b2a08c73b0d71503e208836ea81b21ec1b447b980224b2a0dac1b50f72034aa05c07f01021a2288ac157222900de04c8036a783102c9e04045871601122e2c4f11fbd16fe2e285bea81317d433090baa80f0e248934b0f8e322c3aa02c64d0c9629529e2c4312789500e25684b317d9207e2ab881ea8032b3c5aa82bb1631393623f84750db137d651f8a1b057628ba6f8c3e310e52a3654681fb03e237d2546cdf103ea393252dca5b15194ffe06c93fd8df2122a081c51b02052c3e38d871d161d1dd629383ee835f10440d785d5002e0dba20fc775083d08961128612a7f7043c15353618cea4d829fcc2a902ba0a92751ce471d463a3a9fbc1c105154fd65848ac105762d029f9c0a900852e662888513173135b63208d6ca7e310c494a53ef88321582804c427092611227c3cf8d20123e1a9f6c3a1234d33a63a28ce8a0bb130c6564cdb8676336c71f4dbf867645ea2cbc59725f532a632d8ca89b5b1c8428a873c9aeb1b7482e4d738cc63e926b8cd731b5a35c40f88d749b5b07d40fd8dac9b57145427d4d739ae636ac0ff8dbe991b197c64653eb999e0fd29f4c65f0b554f9e32e8ccaa7cb1c6432085130d1d4bbe00a843f15524bbc27a4f999f32329a9f1c9150a1224ba486c50d0a1224329f0c9270a1a30c29efd3dd03b20a929eec01902220a9a9edc3b10a7a13d2838c66120e1) (ReplayFast.packedGroup 6 0x46aa8f3c4ad23cd54e637392faa70b01a40088fc0a20312b488047d781ea43043eb9384979b198c5e649a98bbe26a234cc3a10d313f9e0098fe6a3cf49948f355378dc644aaa9ac2ad225554ce1578c1ea84f0d0ca134059a6ea044464c83b90ca20a8c40086191026016486c553183c60a92a97c81505464dd2a96c41301f9205632a83b9284a18642c38814970f32649d586d7170d54ae3298cbe8fdb17743f64b878a320ee4a12938f09f12dce30585ac84e32dcc1388b86a6bf11049af8018a84f0d349ba8111284d50b616086d8a403091c4a24c97818a325a4afd43d240250b23f6d0e30fda4ce218ac1d90a4e019ca95830b062a257aa95c0b70031325e65a8c9703b211028a9c65f031d445632d818e9f431c6c7d047c3865e408a026c02103f6065402687c322a50bde17b9114a35b02ac8d655298e8a1aba2a1c1bb0a85469605980dc9bab469406e4d779baa35daa5bc4a1296d549e35d86c51a9545b6362916caa4b197c14b55238c964c92a90c189060108961578224aa3f0bd439e551d8cb6320aa8dc495214d546628a8bb09c831ce435a4d999b3239040738e94951b35c470580e71519545e33493389a2f178c68b55158cae1cf242cc63d10b1345e371863d0cd2345a992c71b264954360338663042d353e3308d149013202432285dd1a9d32ce3258cb28ec7124c3b185112a193f2632585791f913a6e1558e9a9a9f15e46a755138e8a1ad28c0c51d2301544628e856a8d3718f4334869aaa1f141c9ae550d8926429aa85c5790bba167282ec51d20b954260f182a8aa0f10cc7c75505855a0abc45a45e1935e27fc2f08a06a29b176ca1f818099bb180419d84c50e2a1cdc39c8cdc87b319a41ec869a991f1b3c36884c5191d333628890088d33329c66682028d231a4434c8f38a12b147c0e741b3880206ca0c0d095030245344fe5095942242544d755039d7e15647bd530788124c1c29c4f6d8802101c2028f6c86970d3c1a5865f1ce5540668d856ca9ff1b7436f8bf8a9fb1b94a6954fb8126027470253ad8dfa38728f7c65d053139b65b493ac9cbb391c73182e71cb91a5e15786969c971c8436c8441888210fc00c4dfb894a274a681c3151a0537e66fc8e4b1bf60f6c73648f58cc6063a479c8f3120623d48b191eea9f328444ac8247133553de059912301b953d62ba81590ad553ce3a084bf0ad553c622c8fb89b230fb41004d198dc634626c0d429081a31ba124c2491b2205046c04e3d8cae163c0ed86309c77039c75e41498292051c0a0814d1cf5052671d813f0292390a71dce3d1c7549f60a79046a3f349f42b8512b8db644aa1e6c3cd11b1187e2968b7a87b30f641e4861e961747e458592fca9df3dac78b861b1eb1155697f8fb48aa7155475a8553260153b601493be8aab155498048ef8a26143c47754eb8872122a91fd23f0a22143c4814a21856a2882700c04b1c015296219844101993de67bc86931e6550ce60584a718994e6628a853d09f1434e19492e6a03325a44b98d49894a259264ac7450a3e1ae41fa80a5106d2de633085ff0b664cbc7eb483996f2143464a483787ea46241f7482f8bc215e49cc47d583b6163c0d1479d82de129c80647998dba19149ae47898dba20e234fc4bb28651a5e21480f50e3a20dc6a485551d5d14c632294a487970aec3ea8e9a8543106434f429f8cea32a2112c16f09661c7436d80f520323abc3ce87990f1e21943c4881721a620bc808870501da407c2b086bf0d821a5c1c180990a6214bc273829f05420f2c11254e9894a4302a73c5f51ce5300660086411739539649884a5122d538e2bf9430a16b103485a43bd881a0ef2660c6470c8a2f121e6ccc111d501de1e6807687fb10c4672407787fa01da91ec50d2479538615d87b69d6f1c749784e9b85764e12660c2bb1181128e18f84a319813a4e74d8e930d263ada74dc6990d223a6a5cdcb9b0c7a2e72927c4ad249d26ee4dd94df8c8a2702a6ed4dd172a12c45b054dd8956129c5b354db8c7e2f428e7d1cf169523360ba816d119953662d883890b59535e631863f18a95356100820e9fff3ffc5a5816d12554856923853b242946be72a84fa88d71b94216852d0dfe46bc23554d38dce2b02a68c5231065533e3768adaa99b1b9460753398c924ce2932c64b24c952eea4294baa5df0ed49774d838e46360a9b7c51526dd49ee009927aa0c31b5c83050dd8e4643720bdc59302f504b62c9812c901b130c406545b8e8e516aa65c663201d2c9e32c8b26a5f3081c97c5059a0e641629edc51527b521e632d8878812b025c04a537784b24dda126c65d0499419e28f9066a3831d048e04c778a2e31daa2ac13528a9515e0959456908f194c423539b8ca24e6a9d2c4312749532638f84110e423f7c72d8002a98f1c7c39084131fbe000c00382350b72059426e51438bf2450a60fc6e3183d1d3632e874ca3df1b7c8f746398dbe18e2939c65124e52b1e32e8ac6a017104c805519985624662643c63f190d4a262009288a487196492152818c7e4a0293dc00d24f5418621f906083e71c640f9527d8a2a49f298ec72326394b9e28c92e688d31c8c2344b5d971a2d72132c51f04c9211631f8844a98b14648ee521b8bda486a833c74920cd530e29c83f4a31b16ec30e84112319530605182009a5308c469454218a3e))) (q (ReplayFast.packedGroup 6 0x37720dec0d50dee06f467e8b3308a61b6438f83f289bb0acc46441bd81aa563c37b957f0bb633f45998d210e3e3c3433a939b26c2510435985431a0606f419a943b040e1372690d58f01aa0d7c67e86f70bb6032c69084591f160e6c0dd94f70515348659990250db20d749934cfd81aa32262c595a096671c8421986d89103377482c46a981ea35b22cbcf8b1a0106be19e8029073503ce11c8df281ab563c1ae80f30dfa322426581af01aa03cc64488810dee51fc14540d5ab1e0d7407986fd1912132c06a81af837617440d7958f0dee55fc2ed914306b23434a768b330031137612f9221277d0356abf8c89184603cc37e84cb1c3a035433e85cf09ba3484649901110c6201435487211ad2358c67e85570b2d1aa6abf8c89184603cc37e8e1d0dee035433e958f0b9e137469087f7202221b43cb82b9133a484416d83590db23e7412286a920ca0bb4862941126fd3e76abf85db0dfa1bdc36c835926c2132c7ce865d0d721ce47ec803b07360d447dc84f907ce49c27ecc00f1fb13e7636c8c230dfa132c70e85db1f3a444c32d930f06723ee40d18e4aa61f0e6c0049466a2272ef49874d21aafe03cc37e8c891c3a03542e784dd0572176c37b936118460b4c808886d0f2e348426b957f01e6176c37b93610dfa322470e80d52b1e132c2e784dd05721c8c611901110da1e5c690865d2226488436c83591f72392c0ec82109a4326740e5937f1a42256a910c5db00722cce018839a89bb563c1ac8c230dee4c2436c901110c2203c91040d58bb655fc37b93611912308c07986fd09963874ac785d90d661b5c2c58589048a13748e580d5278e0ae43fb823324223444a0a84fd1fb200ec1cd94690632242c36d901110c621b44028797089e274446e82e90d1e18fc59940d58b16469483280d51fb2317226ec6f70bb6176436b86b326c255cc16982d12b22137426b839b1a723a0c088803118b9165e4ce8b1718622fdc2cb8c44a823146c7dc530fa3962efc98792faa44355d44f151139a5655ca7ecc02d158d34ae1688d2a9a5b043c16982a69a570b4c0444c8986be563a425d22112b5058e32e821681e7563c1af884b035e03ccabf884b0cfa563c1af86f7191205fc145816323493226079957f1096563c1af87231f2a32242468d2d22262802644c7230cf60d7c964854f0a2a172433e86750dee176cac385cf28da3222079d58f06be212c0d7957f2b1e0d7c42580f3091a1d1433d867d20c61bdc6958fd9293e34b27eccc931fb20a2a695d57f2b1e0d7c42580f3091a1d1433d867d20c61c8c7ca8d2c9a5302e415340f38cfa19ec2ed94110ada03cc69581af278d322639191ef03ce1b6427782a8909755fc3a2958f06be450c2ed86b32a521cec328865d0dee32a4832854910964734a17852b1a5212342eb84251912278aa17d58f2afe176ca94873b0dee0d7c3a28ca90d6619748328549109647343288d29091a176491486d7285e153c8a4956f09f550be2a787651a5b278cac290c710c6275c4e28805285d212e69680ab1096061c14580bf01b934a62ed86b30e8a1bdc9e785751a5234b42ec828b0a9e48a436b80b909f556862c4959aab3f196c64a559d84fa000aacdc0cb226556662a6815f09f54a163a280812509565e37b92cd086a0c1c67255958d5e0204710559385662282ac7d58f1361564616984d70395563e2f68a00a86b0acca1a558d8e8a196c35743fda74a0ff2a08c74522c250442b5558b8e7615d2ac4c7450bb6196c92d82212aad0ff61a683fc96f712d45bd4b7789422ddaac3c52118e632b2ac2cbfb0ffa24caac1c4a10966305aa9fd53f0111165e155871d0a06165c8795581816a0462abfca012afb17a4509510b8e3a442a609c4b30942304aabdd4c90bb155e619483eeaaef14542ba55758dee109414580cf08dd55ceab782a6aae314f48be556f81720a2aab6c441109d55ae1ae8686859f0b3c044512182e24482ab4c90d0a2224a294ad20b2529559e21d8d6696c302d406648ef876e508a476c8ed11de2d82ab2cd7701c637e2ab1c4b302de4fbaab0c4ad1a9552a60628ca5020a52a2aafc1092186325c0b28cd4aab71474aad555d896e0ff2aadc4b70ad55566390851515a1555e3a295558a3e15d2885c2ad25053a7e0338527027532ae3a58fa495e71d248854add830632aa552c67f0d0202223d9caf3154a2bcc3d98adc95e72bcc15d8aaa9cbf397c6e880e31d3d554e29c8a98885b072421651f3a3e60a2aaa8c6dd1aa5553e43d8fce8fb312cca25442d874210b407a87d909cd5536207946eaa971434895512189324482aa4c2b920d9551e32692fa83f303d40fc54ab8862359a934c73b042d357e22980c31abd41ae0b690e29d6307245724d9f858219923a7c74f20d503860aa80e09af7020404281869af335e407380e51b3e36741e48da09af335e40718dd91bc20f246ef4d799d5249a47584d779aee35ec1e483db1af13a566c28e94a02f0aec0ba9017295548de91b905eaa8b084410a9543814a099aaa0cdd5051554fe0c28574aa7b0614044553b8dca44aa65dc1711975444e2909113176204b2a54c2c118dd44862969120a90b52a4a42817aa9030ab497d48ed8a22143c4765207864a481a9b8c27f26e149962bd9480a1ef196c8074fa98a1e0c9465986bd0d7e3ea487b51aba4ca) (q (ReplayFast.packedGroup 6 0xad444b4fc3a9321b9c2f78fc2a933179c2f79498a9db14ecaad43e186fe0de42f38a030e320f825ccc6db20222e644314fc38bce27c45018953112e1c647e15499806625b25b6c139121123c6478851316d94fa6a4c8b22a75f30d42968c1887fb0d8c1fe48fb923e141447d4ff9856a28da5d6c507175917be2f789b095db2bb415582b114552bb651e82ad15d917be7fc85eea713197c80745ef8bde284a887d10f05bd2c7638e87191639128e38c84a2920314442878900a6b3144444f53198d8a111a982c2b50566250a972d2e512b5486e2888509126110b6135842c821b11040868aa89ff34cacac74f87855e0ab44414c538e8a466a58ccb5518a62a1c58c81c91f0d3e4e3a284d09bfb31742ec4dd586624fa26b0c21504220294a294c599a8a53b2600cd0d01992f2602f83f497372e6c3238c0096d3006463d8b6893b327642f19359141527664ec8c590c822f225b2c71b26322d946b04cdb887a31e25f9c65f24352f1e22084f4977748a446549d98c7a191c5e346298c522fcc2858b9c8c5314245dd44518e32318a019c6290066176c7c989d90a3a11449df8cdb0676130c39b839b108f43842ba44518c523e4c4ec93890066176c2bf8dd50e3e211c9d784511a01375601986291f2627649c4857f0bb637f439980cb0b2e06ec6ea8ff89bfb00cc2bf86f70bb637f442e85ab259a0d040dd8b33260a1f029d7c57f0bb61c7c32988471bfa565c0dd87c0a713147401985db0df236fc21884b7277e4ebc672857f168e340438f8c4f000609f4abd4ef18a564e224ecd56f0c5200cc2ed86f72b521ccc32993131de20d7c6ea81bb0afe176c996884d061a392c7dc49b7a1e627644db850f2a3556a601985db1ce5569e4e785e313a55696241856e9bab15fc37b85d906ba3752ad1ce730e761cdc9968575154215c2ad0c9b30a262232acec50f1115564e3308216ab2337ec2f18bee9bf737ec4fa55858bb616bc908c583242155d638c8a0e9f273e4cab7c629298953b60e082310421531650485e314254efe9df86fd18c14efe2f785e714093e4e01985db0afe3e4c9df833b0b5d4efe7c994c507161bf401986291f260d7c26593ad0afe1bdc2ed84e106ba4efc2ec91751bab1bdc8878e5b1baa4f1a9dfc6f7006615fc7c994c5067e0cb40dd835f0dfa132c9d684e1277d4b5e96b895aa98b00cc2bf85db0b5d4c161e1959c9f27176c01993b500663e4c7fc8ef100653fe62bf86f70bb616b49968733068e0ccc96785969f2700cc2bf86290bb62d1c77892af27e21c7c39985ab2442489c42e8341051a0f0c1308003260a4162778c5db0afe1bdc2d6932d0e66197c7c947c18afe0d1c2cb46298066176c32c87c10e8a3bc466d952929da2de4a088ff92ade2f642d69175016a18a48b29399298955be3a28659097a10f49a480d727fa15048b254ed806619647fc85db0f8254a414c874522b60a3412f9175213553164eb947f8e0627b2a1dc53f0ae1489e0069226a5bb02d41534b998e324b72476c8ed0bce2e6296ec68f27ca4b72a0ac5db276950463a286592b1a466c28f932b282210345d89164a82309647428f9487c31b6c2f38953112e0f844de48819102000aa01d17b0972145ca08848aa6931c7c2c090ea8f83176c01986591de21f04987d3450b0a2174acd47c18066176c8ba87c0a353079c11791a8a20f227c159899c8f833fe40198ef1057e4c3c5de85db0cb216cc18c87c117b24044763c863100a3b1a3e0c0331de23fe414686590bb616cc19f926d261e505499080d728061f0405a82a725460b4c10b835b09ad1f0632c85db0b5a1b3c3e08083010a47f410a93488f831f0404381c105b60a2a3e0c5db0f821acc26b91068f8340a43e0828aa85f503c35754158cb2176c2d993211fad0afe25682bea20f3444883828aa82305945be5403840202948ab53858e3a2c0a9a4c08320ca4792987c5db11854a16208930298f31be463c415d82ba1f02913c5db0b6616b41a38c7a9de33fe47785221805616ca90dc5db0b660cc464652118b0a566a8a1d4c50a99444e2c18554a08b333c1f849f18bce27c2778cef113613fe699580329f3b3fe46864d6d85620acc4564bdb895a12845ed4d698e463e52636c04b18da04a247ec50f11f92ba63a2958d0cb6489c64a4a3994720ab45744d639ff243aa309c4b3202221b43cb886b0f0e218c3cd81750a1a0acc80f856122aa0bac1ff809f02a2087c8228613009604a2690c64b2691287622084fc91432284ac982af056a2872019c03319fb33f4500440ba28a102c4644cfd8bbe2822664c4b313f126a65f785df2805242690d89a92436269a019c28d0065232621985170f1746bc05a84fa837b196c9c28c9481ff141448440ed8f3a263206ac07d1991015632886750d5d00ce06a958f2afe00cc2ed80cb0186317437b8b3306be151c82e80ff010e19ec942403381aa55fc2ed80cb01863174019871f0cea150c2cb4033aafe563c06a81bd11921bdc06580c318ba2ccc06485db00663f7c5d78054806755fc37b80d50196030c62e958f037a2324064936b0bb61fdc39192af0db2114c1cd80332b06308c808886b26fe1e2c0764055a8a600ec1cd84530db2450c02a888091931bdc06580c318ba2ccc2ed832b066a1164acd9441189e1b6495d81bb0e661cc43fb86b90076) (ReplayFast.packedGroup 6 0x235668382a4919f235446782b51449235615682af115918a6251957e8bab492436c446f88de235415688b288df0abc15a8a2a88a300cc237890f08a2178c4b6803307c2114423786290bc6175444b89bf23ee25944b1850f06be41924dfc4ad12c924de36d943526d924062598c1088df11bc314c4510bd228022eac63d140647dc4df446f93b20f8444b85d52aea11ba2eac4a307c22ddc1af84ad2b4d11be1f0953908de47dc2ea446f89465312228c4510192128c31489d309461bf44fd83e108de0d7c4ef446f894612b47088f8d10c2203c373842701a211ba314c4a308a20f8448091f7126e37ec31484a30bb627649da81cb163a4bec25183e100660d7c55e493780661bf414984510306176cad189018946569c83187190946384437384ad07c2176c4ec92fb0a1e230c4e04451975a11441f0889786765612228cbad13b2128c1f0803314e211444898937112e12b438c91f712024bea228c033094629c45d689d908a2569c28884ad26da3e448084451975a276425183e123ee11441af8d4888a3128c480803314e211424ecc4a307c2176c80c88c313b140668fb93b5149d3e468b68862975b128c44d90ef2032128c83186fd13f60f842ed86db06be277c7c8886327ca2eb44e050198946384483187190dce27d428684b3203145562618cd319b24dbc464832b077d43be01984a314e2226c4e984ad0a22418c38c84a320334bec80c89fca18f40448aa8863048a1e6c9298216a0cb1b6c3358865218e534c97d445188a24bea831c4a314154066251863f1415225e44d85e3112d2eb6261833519b20e6c7ef90e1284123ee47d851317593fe60ec81a29f4b252487189909a9312842568bdc97270c643b148f98a32198c1fc83ef00ca017c1d8882527bd03fe8b180ff0a26141c5c948f38a0223e207fc7270e5a458c07f88f2920324046a449bf8c7a26fa708c03312e135b60b78560957b1b943738abc9a932e74289891285bb0a949fc82dc992b43048048c0e8947128c0de4a398066289e37e8292937b043c96484f88ffb227c4eb87fd13c5042e15282a703aa042c044477394720ac41558a268d4b0e1c245429d8dc61a920dec1bd0bb626f43b98659192a0f844de87731a920a7496d8bbd0cb21f148e581bd00660afc2e992629a9319649a292271953030463d4c958e8a54a414c9165082645f441f47bf9fae1efa5ccc9830bbe26124dec9bd0ee619642ed81bd0e8a54a4208916496db12b45fd4b19895a2ffa4dec9bd07c22c643b94b2f9ada3fe44714b198bb6234632c930e915f234445782af144d234615a82ad11a126f615f89bc93e34c14a908888937b06f41f085db19fa227c4fc850d118626f24f3c111254526f644f92bd00662b545cc8a0e90b7221415a893e90230ad45174773837a33f22cac0150022033214ec1bd07c2176c4618cfc837b0a7406481bc853b1dcc14e81bd07c216542eac81b13ad16562ea85948ee70a74360ce1113f10a76995829d16da0f8214ec0330dfa0a7414945958e8a176c32d958d2b12466c7d2915b0cf612f483287210a9e418a14ec1bd053a04b4500429d853a06f41f0917d0a5614840c18b2f184655d436d89d713c6263421389bd01a209ac2368811100a216c8538595140117568be87450bb6196cac6919b1f4a1754a6345ef9a922b3214ed32b037a072c14e85d392b60ab44c6429d837a072c8e5829d177e27c214ec5d3037a072c42581bd0396174c1f091f725ca0a744ce8b1913f10a7636d85ef0ee6279c14e82ad0d82406258cc9d7094a2c622e9c5db0cb606f41f080330e8e32a48cd867b1f4a42041ac9308837b06f464a84ff07c255ec877928d20ba495c2e952558a16222a877c5db0cb60cd45d783f9073a43bc7ef85b90866032c034887d24a955ee64a8fc3913e277628889d6837b0f8464a84ff0bb606f44ee928d0ba6130c12a835d1f8506f664a83e1037a23f2a1dc17d287506f63a385db0cb632a48cd900f0cf609747fd81bd121555be1599520aad30ad415688d8aa7b512c5815521856222da58cc6e723964bec7c68863163250ac988c63f151d4b96019928a8ba7176c261905d05321acc0d790e101861ccc1cd85d3226b116489a5019aaea00cc37e85ef0ee6190c80c92fa992b227c64a92bd856a256a922c07f05925482910c08303ce2aea64ad2e52aea26f464a83e09f871d1c65694f52a79325637392fb16db0d7c25089e293e326f437383e113e24bea574c4cb073506f632d8c9502fa4af40de949e95770b2c15249f186be4eb24f3c03312b927763a3865b233632a44168523066a2ebc12e867b196e0fe40088068937b00cc4ba496f864a2caa487c71915ad243638c893891fb5684288959c91db2434ab48bec8ee700cc49f45ef806625ba1f0c5ef07c24efa2f3c34524d90f864d885ef09460f8437e8b6c894700cc37e85db287e0a4a1f0cae907c2179c2f785db1f8614743a2958f0cb2489c03884a28d4b1b943738aba89471cf44a98897137a4884025839e87c3179c2f78ae907c223b447e890e87c32ba425185e70bde1b6c9888953112e26f41f08a032ade0c7c38c86a487bf1dcc1ef46a58c9e49143528d47073a279c21388cb13b9128e57485e70bde4c444f88953137a280cab7864f09452ba67e185ef0bb62ba27e1c5e70bde3f0cab7c9532933)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc45b048bda3c21bf45ae83e10e0a178c18c938b0c16153426684e10db61c6457f8a4f248222f257fd38b28da07ac1f0870510c620142d48319068a033405b80b515fe1ca4227916895ff1c1418c86db0e3222f427f890b10e613ec6628a1d9c16256a45ec863100a219422788c70cd5178e8f086fd27164e7c85d87370c76182c2a6828d28da2d7426683e10bc64a8c91080b5019a00b445e81e7045e491245ec28d0e0a218440787d310c653f415282b905e236c4705827b84f6252a2f1c6fd16ba0f8492087191022178a2a6c57f2862044e18c8661051a478437e84cd16ba1384089951f10e6564c108802f198a15345b082a68a9b1bf45ae83e10e0a218c40c880529fa51b40f68083010e153445e84f91216113c4e5891715fe18f4a9e41138cc251b40898031019a02d47f282a707da0bc4ac94113a39200bc1f68d91198a3f94294807d01aa044c50e418980fe020c0c44db18db61c645668ab1143636c44605589902231aa887c5cb170b21ec00c4b818482443a30fcb810c3e2e12714ce2906ee0e0c7164e299c6a0df471454ff99ca1b5c36a86d129fd127e24f89e0ab0b32bc2079196aaf714743a4860d068216a456890b1189e000ca9cc2f30ae95486146874919ee5284a8886fb2665542eac28180a9ff1474999946f29e3103c6574c158962127c60a51358b960d1c06191348d231a447c18f370d2a3dda5f3cbe71895534e06889e0a473270c1d089ea938f259406889c6a07314441919239207147861488a14a1a31444281892497cf478461f4bdd810e434257fcbdd15fe4d1c5f354cf8676531e2fa932c9abf032c6af54c58fce2b42638c51d23fe0e249684bab8e8a32b4a7a8c7092272f9c2838912923b1c8428d90a891e731ec821449d893a142c282851312391276394872d093a23cc863850717552fae48b850717d540aea7a902aa90b12845354ba5977633645d25461894230621d7c3af24b50c9e21992d9061213ea182cae523860c142028326966312cc2568b3089271b94249545f956a144446048bba7020fba45cc8b9117550ee20c8f88a7872efc6b48a80a2831c0485fc86310ca20c48a04493892642fc804528f906220142ce86c7089907260e484a9161530a64108ba5a51e55725b3c4d7278602225b1c72901fd002e1018ae5044e002a494cc290a0e24a224ecb63095e12745d24b6396c612645b3543780fe1fe2a1ac02711fe085aa10c1c71615486638c9218a82b0764a04c2a927f23a0a9cfc65f21764e7a96cc43325b2451226cc4d918114f962ff88c28d330c9434c53e186762d22342c7210a2a1a129ecc65f06624b9a906d20d027128d60b78a34a7a315fc9f853cf82da239a8d6d50d235a2f329a2c5ff027132a60638ca8a61f0acca1b52efa16641d47ab52e58a7221e2863c50d25e13e7637190c6967300b45b04b359f3a0332570ca652a2e2ffa519ca3316722cd4a308ae0943f0aac1588a1e95bf28c41568adea4f719a4a2143fd896e0ff2768c6611da122e615982ab1171486632193d094533e2c0ec907c91ef293c048d211012123ce47988f6925b28a409448e791ce05d44964b498186032ca2c485d8cc2217499785b3068e44ca471c8e302da48645a452498a2a50ea889c57f2225405e15590169f5312947d449098a4e52122f0c9090bc1489e37294ce88d7126423544e38bda138a68cc63d1a3105de04e8176991b375464648d18bfe23427d8c71f1f61150e2c58542a3bf1914a854c8f8c02323a8e7c30b29e145b628c92eea2c7005493d50dd8e6a43726eac5831ba9456e36d94fea133426431851418dba517a757c71d1d5d2f5e28c8bd6a1df4a6ca0450658c7a477a4e6c3c7139938263a293ce990f195c9ec4bfd8a3245025edcbdb17f905de0a2817680e705340394ae3808e382254ac50f190d188e5e68623192128a67ff863f11c605b490c91ce91c7238c0ba89289443105c7c448df8e8a4aca463c8c7055e2882463c8c7055a229a469c8df056a0ab446948df94520abc45844dd91be137457148bb952a0abc45d4ae391be2b8a7dfc16f296d2bae7df8a3b055a2baa7dfc2b1055628a246dcfbf11b60ad45184fbf85620acc4524af9895a128457c48e59f7e2bac15788e4a0c70aac58150198da251ba7dfc2b30556234a7c8cfbf1f693e3646483bf010a33842054f79861a3a0601883509c232c3c9784dfb8db20c3422c9002999b174c71f4c8b896a26c2608c431274a030c6b34bada96e309258ec7210872359a55ecf8f19a92ade3629561034928e69f085010a0e24c248fc5010a1a247a44bc8bf0a0e2b0a364c48d0aea3872314cc05272e24e22f1cc6b0d7e1b9c55a91011181136648b906b14c909ee06886c904f50f56978912b09662ada091ce2d1d023d6409184d907aa23da2e9c32b2b35128e2308451886a566a1f0c3e10946114431485d3112e19842ed85b306320cec2f18e111472569a2f1c0330bc625b44e78a398dce12b448748978c5250542e9c4a3298a18a451c85db112e174c538c1832b45174e22888970396174a515c95d12fe3fcc4be489780660f84314845110b61b9c44b835f14062ddc8088863100a227c15a8ccd129528967f988909407223415a894890233e1c408888693bf26dc4eb46918d223de24ecc1830a4202d409d490f8e5a322a102c2b10409) (ReplayFast.packedGroup 6 0x28b2091c291099e048c8f081fd03e2003c009944703020b1411f828d091a003ca7e86ff10c2203ca7e866306c1048e0fe829103e2003c009944703020b142678c1503fa0a440f8800f0026511c0c082c50146114c2eb80a303e207f4148800f0026511c0c082c50b164ccc37081a3014607c4148818108a60b1411f845b091a048c0ed8a68824718ec0c08013001e199403881e30c4e395440891af024507f614890bb0e76028c2d1846103e2005c30680912906334c1e191e1001e182c87780710e6e18ec2ed828d0026037c9d8836729fe021c0408085081e098c7c78301057253f424f8b65093a03ec37f8c6b1ca23e64430885b03fa1f4c407827a8b470a4430680a30c1642ec39985a310bf172c99941f18146032c05180c324ce07c2134c347066644ca0f8c9b103e20a4405180c315160604162826908a2217c2678c1581460a44a904a8b8196511a134c0a308a207c414680c305224cb40c082c5136209a481180cb091a133c11f8c5d0db2478437086ff10c2203c331848d06c111c6709895a86c314e41f8806920ce14ac238426983e20a449968181058a028c228828d0186037c42f848d099e0d843a4851d05f244b41788873019609a45c286e1265a06042b885390a562a2c56d8ea32aca270a545c6ff10c2203c238c47112e929ce73883771cd511c623889e290bf028c230873b10bd0d860f88291265a060416280a308a2030c24684cf0a3a2b440658c5d26660d84370865714d3478447dc6ff10c620c45008a0f151627121b0c0a3019607c4148932d03020b1405180c3003201c462e885f0c761cdc39d866508c2133c47d83010ae202b429c836110fa0594685861491f7133c246932d03020b1462e86d90dc201c42b1817d26be3a0c29c92311022048e50a919118d6048c47d83211389217e14880a3047e33945c88248847f0a4405184cf08b62b420f8c2910c16028c85d87330196030c88740798e7615c203ac237047e4d32011c07900ea217c7b68f6f00463bb47be8f1f1ee63cec0f88076945b1d249d8857492cf4b2c35944df8afe4c4c39985aa83f34a9c5398a19145a29f453481f91169092685d81811b6103ee6ca8d8b1bbe35f46ec8de512ce09246d184df016203ea5c8cc151721127e25a849e9b6f0a442f08cd31b6e3c765c8861f0a8e3e026dbcdb1182b2f8c60a49679bb235f41ed8de09017520c83a880a81c303846dc837b1df103861c083731b6d028e87f80e112ce028c3a386510d5e01546934967851a0384051871f0522259c33a86fb0c1234a62c0938b2905259e05180e11a52028c070946d0522096435382f112ce1ec415380b5019a00c4a4186090a724e6a694c6512261259e786934d0c111d8e32886752261038605182e1051a0a442668b5d1a5245d40c08de71dd2007c9b88ebb05e60be47a98f37043e086c78e82371e061d8c13a80e11ce91d8e882896112e622144b2896706461d8a9b8c291099a34a45ae80a322ea06046f3828d25874dcc9614d298522028c30683530c151ee6a0e863086a714e42e38ca082274dc469440a3a07e028c08987470f720d4c05181130e8e0a443dc8b5d099a563c4d847b985f21ee287cd377000a4cea3dcc0a3052213345ae946d02261d1c3dc943f2546528487c80b506020334151802d1c1625144ac81bd025d1ee6089874728da028c1488b5d099a1d3487c89b10f72563e35c865b069256264cf8a1c8f73028c14881130e8e09743dc50f9822619649958f65841616ca3dccb5d099a26c43dc8349060e196c715d2cb0d5d1ee629c8a1d133e196c1f886af0f7201a250ecf651eb60e0c6ec40a3a8da028c50e8e2b2546424405a81e7019a021c87c553d8b9a070a50ec0a328da044c3a38291099a2d7471592a3016a033401694a106020a8c50e54a184aa0bc40f382a49a0b44b46828300a71700c46004e2b852213345ae84e1022638ac1468659265652842d2803127155286a5085b09c5738aca78c031298316541a74e2b852251b405181eb0c1213342e585c10a722d742708c01005a0fc44cf895b1dbe3c540fd8e2aa07300c41a7412f92a2255444190391291028ea3681130e8e4ddc12694c101460a4417984cd16ba138486291b3000a0a9c05a812ea983044c126946d0e9a1c8c01691b310fe03329d8c36729e23f4a9c5c6fb18013e669d88f329c2336ec77d83771dfd371e111822b1b8d2ace14e8c6a91db0ad449c45e387c228322a6c8d31c21044e0898a0e87830fe41e04113a1fe178c8f086fd16ba13342a684e11566044ca929316822747841f086fd099a2d742a685e328da2acc0898aff03d623b478e4ab38b5e4cb4a5048ed8a723dc430d830725963e0a2f1c8ed23c21bf426685e30692147cac248eda3c21bf45ae83e1099a153414689b129fa36c437f8863100a0c647cc88ed26e6113c5598e748bc7478437e8b5d07c213342a68de71eca178c4d85245860e0d3a6d8cde71eca178e1bb8f768a9b47849c586fd099a2d74270854d2a4a182ca3685e3262e43bc95180b5019a00446d8909103ce021c1b34db18dfa42ec39d88bc8bc7478437e8b5d051a4e2c26684e10a9a5494305857f28da178c52794fd0e3223f437e8b5d07c2562245ec7490ae9178ea18866115a2472428a94c12a0236422a6d1e127161bf4305854d28da178c45e8affa546)) (q (ReplayFast.packedGroup 6 0x30c06585e718f62d949d383331ace0da25b2c4610e7616c22f3c0cb018603ec14889450c121eec14885e713612516a558735291101ae14880fb0e6e1cc439c8747128a13448c584310186032c85d8d6708fe393443d959b06d20684040821100d603ec148950b08fe393443d959b034211c24a2c94521ae4c5c85d8a1c928b10c406180cb08c2359c30587bb18f616b2038c291051a03ec180807109a210c406180cb128a514c04090371ace29b623f940c928b0a4403884d10196030c22d80fb0862462c180828d20b2547c6b383531516251423f84791c9a21ec80282c12b360da4332941517b925161808cd1250a1aca3facead1bb6038c73546919106253c863895880e30c0486d829101f61a4486b9317128a00b403887f5133e444ca1849458522435c98b90db01f625143fa899f222616ba4a2c29121ae138498b946d21b603ec5369113290616c4a1886590c161bd494a86d9002210e41e18a691fe2382c4a3894916de2512536c99f0feb39a46ec80e31d511a461808291051a03ec21880c301961a44a298081206e359c1a989b106d20c1c2f346918196030c07d84310602436c14890591ace0d4c3fa911322ea29b43418691091e26c2348d2f50d224efc50847f5886226c43fa87bb08c11fd622f85e79066123e25a84b113ed0d4e30586091f46117c13d40fba07e0a4405187f5052203ea0f8ce6f1a26362a07dc0a3091e0d4c5b280fb0cbe179a07dc0a301922d741a9828d16ca03ec0c08de726e64b0c75d82f9026a54340f84b658146123c47dc0c9018a1fca46fc0c906910d4e051848f01f618340648b5d11f6182c05185a909c22cb4293951f10e6543419892f31722169446f83530b9a1b445b24d05804207fc87a8048982b37fca3a8e04972354c40e548fb814603ec064848f16ba182c98d8fe509c20314887448f91f6123c0518a2d948a16ba247c0fb091e1cdc85d448f91f603ec305857f0146032456e848f09c217342e58353145a42a40e58b65817e031455dd46f170a021c0f481a2945b1cec85d48fb814603245ae88fb143b20cc4d848fb81f61832419ca1d10660dd41bb8de6906737841be8f7681f723ec14880a3145a0324051813901f61d1c5ae834909c220ca516c0fb014614942938139069103ee07d88fb8522028c3fac0c909991f4e56e81ca81f7028c3a387d3052203245ae80fb0272138439e87f51361217e70589588feb2d7432d95888fa71d1c07d80a30d1a0b84064829116ba04e4270873d0d561a8432d8097936218242da85cd1c22267c76f8dd91ece3cb43fa822b012e461a07dc0a30a4a148426480a301f6048e148813881f703ec14880a30a4a148441585270a3656245b240fb8522182405185250a361cd405f94690b9621ec87440a3a07e03ec051845d0146048c28e958501f5048e05180fb02460a442678b9109c2217c183959a8cfb34140c481be81f70a4405180fb091a2e4428e8ce5086a2e442468a2c81f703ec4d840ad8d6619ec33e8089030a02b211fca690e4634f469c8abb1d0503ee11f8123287e048c6db80a3052203ec267853911f64b9460a80c30e8e334447d80cb04f60a4462e93330dc21f4c0de8a1481f7028c6db80cb02461d1c668828d0186037c13d823f05221384669846129a2431421a8071078628b46698b650da213846d8946f010a103c7e98a1d2a0e0df407d4db78146048c13d823f0e8e0a4439d87350a3a133c6db8e2b1cea10d443e4e758e761d1c3574b658a8e133c30f8f1d1ec63b9c6a18de4950b0c04a2b82a694d34a8c9108e82847f08fc4d8427b94a609ea11fc291093e08fa47dd31d06c30bc4001423f847e028c22e823f0246028c270836110bf1d1ca6887f108be3e8a1b0c0a308a208fc06183612746499a1b0c0a308be08fe14880a306c2005c42f848d047d217e0518361002e048c3a38291051a23ec267845b25ca334442f945b049a43141e19453206e000a42fc1230e8e028c1b0801711f6116c6688291099e4b94529860910be1c841e185cd1bba4c7242fc12306c2028c47d829114a618242c5885e91f70a44091836114a61824051874709c223ec86284570b7e46ca529c65924ed23ee1b0800f0246028c3a384e129a201c4669801703220a3406180df0d1a0a4417086090b6a162c47d845719a2320c1e186ab0b9a4ec41b381a31c220c042078bdd054603ec7cc8a9b043a467a47dc6090b16237e2708fca8fa723ec50a43618522028c2288361091a33945c843618522028c091827b0c12030c3a38361049a1f4c267851d25ca237c66894550e990d8614880a3024609ec30480c306c2133c3e9c4e10196443a1b0c2910146048c13d80c30e8e0a3428e8cd101964b9403883610fa633a4a3283ad08ce0e7c0f5842103f6294c1908a848fa71824399910e8b47534c4ba43618e8e147466885db29fa23ea13dc6590b62160cacd4123824626c20f8ce391e6e3ba473a81ff24bd048e13d80a303e2005c091845d08be0a3400980df052256145c893b106c2060497a436183e2048c051801708ba09ec148845f2b0a2e441b38081010e4b2c99782630d22284a13dc0a30246117422f82910c1a182c0fe8b9109c244d20fec2910c1a16a4568871f2af506c63fa81b1043a3ce2091c1f1002e004c0078291014607f4a238181024636c411fcb910a3a) (q (ReplayFast.packedGroup 6 0xd2450e406fa12e2dc201ec71f0b0e4fc2011c03d0e92008c037851f1f62549432f80912712413ca368fdf000604be8578d8280df008c0379175007a0a4407d812f096e51b498b93290b664cb42d7873b0cc206f42b19455200a1a0c18b8a6903d611c42f193bf2472319c4ac8e3115c63c620dec06b01f504be011806f007a1d2414680fb037a14dc09741bd81f600f4011806f0e920c0486d812fa22616bc2d693170e66556c1998c1125fd01be0118291007a01bc097860b0afe03ec25b93170b621ccc726412f81f6196425b93170b62160c893913080df00f407d828d0e92008c037812f0522182c2bf86f5262e16c4399873b0db2120c657412f81f614740fe955c80df4cac32c840300de16c2035c7490cf5008e07d803d037a12dc2468291004618340c082c50e9201ac7cb8fb129e2086c84581810c1a26c409782431c5209241bb8ee103fe3cba124cee503fe3cd2121cdb51b9e07fc6bf421b81f600f40de84b728da123414880230c1a0604162874900d63e5c7d8828d060226c4097821b03d6384c01690cb206601a210dcfb105920b2c12141bd807a0a44011860d03020b143a4806b1f2e3ec414680fb037a51b42ca821b05e614dc8458249150a10e429d87af119509264d881eb1c260ff4097421b8a3e22f20dec74901f6030caad93a52aba52ac2a0832f06d101ae07d803d00d612dc1a4946d0522008c3068181058a1d2414682e1037a158c29b94550ace2b4410d847f1c9a21ec12486650b2207bc1078df30432267c7978e6b1ed249f47af42498cae1894238421b85e61d2407d8a852122232c3139228837b0d2418090db029b267c3fa406b8522008c0c0860d00d60d244d880ad906602b41bd83731bc502b66ed83811ebd01ae01e80fb274a1eecaae4023807a0a440118f9518a6138c8844023829a1234035946d007a1d24148828d01f6008c12486a10b2a06f40be9455015906f687c81eb06921d2417083010572267c408821b0bc206f41b2889d12e6262c4ea83bf0fae232c4f546a18ca21ae2124c749287e1ae43289221254646a453480b5212214ec8fc4023829a1234035834928da1a3401e8291051a03ec17085db0c1209244d887630e9a0bcc2b1818502fa14dca2a8567118a338c54e824d0b2a07ac1e1800315a21a841b280890432008c1a4899f025e35c454d911d0eb6093c7668e1703f63c2a3a6c03d029a0a4407d874909c61ad439d867b88f215c2124c74904920bcc542876317750926391874906020b241658763048619748d9867b0491090e3a48a692546079c29d80b523f105360a6806b28da00f43a4829101f60b84a1f874d0602515435c8651177629a44d881eb04850ff652083fc84870d244cf87a90486086e6ed8ee11e5e086c78b40ad815a4b823d4cdd91e5a3b7c10d8f148e9b00f43a482f32b16053401e87490d71090e1c281bd1ae225620a6c06b28da00f43a4828d01f6053439d865d0ca21a845dd8caf29ea15d4534854105e60614a9e81eb048602220a6c14d00790ff62558a62829b0a44304874902990926568851505920b2c5348089042e46cc02b920b0b7d01ae01e874901f653b4aad84b70a3a55746688e6500d63e54aab82f3000501ae01e87490a3a334407d955d29da0a441fe87f10c121784a1f8fc514d207ac238403d852203ec035803d0122134486b946d09c219f43a382488cfb197c9cf8331068a006405991131d9e2dca124c65f05220244268828d01f64cac20182490b61100e2c192372225092632d86b900df501c35a403d852200f439b874705fa18340c0806f09a2435c4d892f501660334018824880df0a4401e874705fa1cc4035828d01f6030c06594ab00de0cbc8c581810c1a26c41b4808501b6100a037c0fb007a1ce439880c3019652ac39b806b199e0fba01ec03d006201bca60448f802a0d3a037c03d006201ac07d80c3065e01bc1798fd3274e52ac1b4406f80d600f4018829123160c0486d806f0c1a06044d88403891e4bd201ec291007a134486b84030c1a2872201c29100d6196c35c865b14d900f60358291051a03ec21890230186032c20182f303123f4c29b87a9007a183433e403da542534446282e508ce4c241d683a305c60f5c0588303004a09d401e440380d6148c06580c301f610c4148828d0602436c037860d03020b144168d671f5e100c3a6801717ba0da23a6c431058a408c991959a88070a4430680fb0862060416280cb0186359c201907f0e9a005c1b4474d8862408cacd83b508f231da201c6550862408c23f823e80df0c04291828d0cb64a84a688cd1201e456481b842320b22f7403490cd0ea209dc3a6824122e21a2c11b806f032214cc2da83d709aa100c8514a6d8d6a138e2e3860884f722544ff90c713dd05362e386b480e301c420a841b138101c64fa8417137101ae14880fb00d601c41798fd3029a13448c5845b0186032c2718a8b04f6182c85d87332955138e061843109c619f23d4c1bf038a005c98494aa8cfb179c2f082c514d9179e37a836318ba2dfa271c6090c1a52ac58e8cd107e50536035807128aa0a3429b818905e60a4417085e721ae51b498b867d029a564ca4181e71c1625243d4894e829b267c6ae8f5b1e8239a47968efb0452053413a904712c2258c4b4897309c625aa2f3c06b00e23f4c17980fb0862) (ReplayFast.packedGroup 6 0x11bc46788d303e622ba00ed03f003906c632c85b08357204434841a997da0c7c5db416786420c8c5ca41458e6a1c84399871f00064e9c1e040238c1a008a0a0c9d7131a27e44f6879d113d04fea82947111ad01c64cf80712779046611582231e4103860708e1081f703ec08c837b07023caa08ccdcb06e6372207dcf991b99025e0018095873a16e2039c183074a013438f872315e6108c5c08750809b04fc0a082e520920e8a011c18105890076011801d05220a3407d80730e421c7c7ef800305e2108c1799037009a0e9439a87310ade204c3a8848902820e8a039c7210e3e3f7c00182f108460bcc1d2872317ba01cc5c08751027a0514856407385e21cc439981390d72138c8984023803a03ec0118073009a1d240c185270ae901ce039802301f60a34148801d0a4e547487382fd273e0cc41a2834121ae134417d82f50cbe164c17080bf25e6323463d950d03222e4430585b5070a025c09883e70b9a501c241848503462a749a782190232025474a81671dc606cc7754167803e06ac3d587a120ee1f3c0d8824f1e0a1a5477f41199b9a36cc6ef8dbb1bd21f3420290f0812f149c08e813b0f5a3a547288d05182901ce039801d0192031492240738522008c00e85272a3a0324268860d00e5008e00e80fb00460be417d8119012e14840b38574812f03ec148801d023204e404b80bf019203148c5900321ae559c305917506f21a0c4d58c611f05025e07d801d0232025c56e8167a2fa11cc23d814d817e0314091cc7b0db1025e07d8291003a008c08c8139017e0314a2c944718f6520c30581cb1c6e025c0fe4119803a237c07d801d0046046417c82fb0a4201342ba41198522007406484d121ae046430681bc823303ec00e80c90522134401182f104b2095403980c5017e182435586a728d2359c94a8b91260e17349a7907c8047008c47d801c80470074011812301920a4407d80bf018a511c63d9459290616c430581fd1ace046456e847322f90466305811d05c2134486b8119026a17344d887571c2201c47cc8e330eda3b8a08cc1cb0e6e182c1809051012f17340d14023803a237c011406b8bc211c2011c01d052203ec01180c909a201360c1852100d5008e00e829101922b7486b81bd052218343468609003a032456e90d705c2171c04b401d80460bc400e90cf000500760118291051a03ec026814d023208fc00e8fed0cbe5494268837e803b007408c829101f6462c25b94f0803b008c0a68119047e013417882fb05f20a44146955502ce07bc33182571f5e45344168d9121ae06a47bb8ebb1ea6379c71c8f031ee253ec0a1801d045201da0b3c02305f6053408c816701f508fe1f28df082cf00c4a7880c329a20cbca55816682330534026802305f60a4408c8f970cc620b42688072823303ec01182fb05e204640a682f905224aa41f88475090211e466784091c9a098ca4e8f90829b053412e845d262d05360a6804d214a01340a680230b5e4ca4996858302cf4ba41b4414d84ba053422e8348829b0134148802305f2059c12c914d1362097407d8481029a120412484b700e2378c0718eb482cf008c0b3823f04f64ba42ca836884f7008c07d82fb04ba059c061845b019639346cf873c847f0134148802301f60bc412e816708ea0d9413182f9090206040a6416781f6008c17d804d04ba0be4146825508fe11d424084792126059c11f8571279a21ec850423f809a26c412e802301f611fc23a848108f20a3412a909302ce333c14885e109a231dc061848d05f60a4422d80cb10f61cf466885c9003218ec11f8d3d258a204450789c504f60c84a77416780460bc417d82f9052203ec1b293611ff6059c131946d09a24884924958084c7030c06585e684bb0d4c12e804d00460a3407d837f0b4e1964330931727a20ccc8bc959b034608bc131808106d10dfe2d68e7308050d4e12e804d051a03ec2d7932d08050976a438119809a01ce05689b0809b01cc2ed802305e20bec148828d01f60d4ca36804d0cbe54949c4887309a2435c33e932b04b21a9c12e837f08060c641f1938b1a4a1b84152811913d6262c4ea889d0f3a27da08cc90b0dfe218c402844f13962724446822512f5013607d829100460bec039835305f24c5c02684d10232182c85d86f50afe1cec36c84730ae1046601180fb05220bec0398353009a1344146932b1f46145424685db0231047e91c8a0c8233285456a86ff10c6275c4f688052181013603980fb0522008c17d8353262e520c14682f928da0bc41bf860b21761bd4877857f03fa0e1439d92e31a1a00b421c8575054a046486b804d090a26c40f880e300e23aca026cd951ba237846be8dc31b66368ca7d811f00990dfe99586ab080616c21a9d3d106a501ce01182910c1a1aac12c868d05e2182407d86f50b6a0bec17c828d08c60b8429b837f078e3e54a6884d121ae51b47618595070a482c016836509061214a338ffb1e1a04f43d882950ac626c40f88e1100e63d2c1bb8f408ac737846d18de529f6207a29bd12d0b864fc4a36437f80460a4430686ab1906182407d82f906fe0ff62e08e4c86ff0dfc1c284390a52120c2b643858dea3f721bfc0c3019625121bcc7f3015b02b4419838506f20dfc6eb42c98b02194c8c6424994e63632121c71f0b0e4a5210dc4ab13a907f62bf9294837b)))) (q (q (ReplayFast.packedGroup 6 0x218c4308819101e25c44c08955129e251c4a683a112f1260694f8b0f290125c6515898090b34c3442c495793a626244b886e712ad19a633483a120c9255e38e89f512ae1294a40495d8e3a25244d98a8713a524865cc895d13061b9c490497f86ee373a4bcc94b1f0a2532490c97b130232cc4bc488da4762f3a3bfc77f12422c3c485870525e2218c1578805111a430444849218c7a242c3828863100a25fc48890c1124125fe32f897f100a1e6c39590c114de30ac0b79253239125fe5f8822517c91dfe3bf897f0e0a218c40290c112f5224e44a8893111a3ea44454985883212cc6b6497da7c2182c42e49258cba094c35a490392fa2494282890292fb144c2838bb292db17d49da41f9a3b207e24b2c57f1665258e4c48981130e261493d897890b325f44c146ed8dda2c7c5068a0712e6262c4f089d5142215f413584270dbe2162454c96512d2258c454896c9573192c5ce49bb864a3f224bec97b130a25f44dd920712f10f2e0b883ca9377192c4dd4aa7923e2a9c56488bf1586448455c46ed8dda2afc3748ad28ddb1bac3768c1a959727dc4e1895913c2275444e89ff02de3f1a179cb63047e20441794a87855a307a537ca6f218245a2534c3e10e3a1c64a938afc93df19343278ba6923324644ab864f138124a64948a5683570f8437f886310862efc40891cb035627bc53490c724aa4bea534c9f31d622602533c4b30942299a4f7d29125e10d1606180cb0f1642c4332834505822d4a4f5d179038a08f40c449cb9d16394c0718db48b47168c4e189591c022272216c13f085a25624dcc8951106442c443489b93de26e44e5920f23551efe63d87be9113222c44d8893110650ec444442d93d6227428389eb141a22744f08973131610b44e142f38e0244ac431871b0d861c74179883115f650f457a4a638a3254720c4c18906010a765b1829d07c2298c52b89290f79298e527892e92531924531953515f1247e48f8928925f0f844089191156524663248647128d24567d289d291d3032ca5548d791ae23a41578aee90671bb4213857b0c711e763ce8a68900f1924419479383ba502234bc59528da2a1a17ec2fd11ae1e4c57742fd85fa4f8c335872f0d2e1b2a3c9d3e3167623a23c2cadf0b611a5e40387850f262c0448a8b070d2e2d3c58a4915922a2464675892e8d2f2c1c58a869701ea3a6c5654b15981a33ac6174b0797be2fa49a38bf496032c045838ceb16292dfe2838eae96e709149164537897a0e6a138c53704e12dc67c6908d11912dbe5888b0c928b51b44a24b5783b6158a5a2d4550ae92c7e38e8719163d2cee5a28b3b169f1a5c5a748d785660aac46b4b538c4e068a59fc019241602cc2454b378c5e0fc2588cca502625112586cc87005a5112582c3f9005a01a41f78081240929ce539856a95c73af46f480e31ced2b7e18690e8953b00b40664a9b8aee31f2545c6db18d61b8c94b8b57171234746234763816e14543b14a878b22476a542c02d0f8d2906a028a409507030c0658019061a128a1a2c3452b3529ee38e86c515ee22f45814a739a361d6a51ec175147929b652f917694b3104c5b847d797d614443eb4a3394662cda491c5e326722992489c9130a22140c49148a7914e14442838a5894d3310c3248a76893b1274978478b8866145c064878a94c71c6c38e84a11609297637391aa9153177c7d448a7914e140c45443c1ab3619541e04a3d82da22aa3e7c7cf25f528de51b86490c9a2d4a51bca3d0c8a28da475caf1055e23aa528c64b0c9a292a526d09b2a2529065e2864f150d28c63a284c30a3a1d6a50fc64b0c9a28c250ed409034225124e4cccf18ee4bfc68f8cf6928b4a8c4658e8291f70b0459948ef9c820fba46fc65b11a70cd49b248cb8106079c9fc480b8b02068c40548bd864a480ca1e48b3986a1c0c5fd48af8e02218c457912a82c31eb466a8161054d22be94186451521214680895910e012126677868e90670ac44284133a59204cc66a482d8a1e49d240fc81f01d203946c3481f9b36039c7214103820602223ebc503124d1f3e60989010bd20f523decd49167d1eee66787dd0b751ebe72684cc8f5711443e1959a8f533aa475983771b451e76326864514f51d8e9ce93310f151d6ea7a81870ae91d5e06584048e9b43b472a46f58c8a193445941fb9e223b540fd8e1e8d57021c72d92508d230ca432a8fe28cfb042428d843f077613ea33dc087242d18968fa8c4a8c2b389c7a783db1e890aee58b8b5105762b322f3ca1f15bd178e60491c51809086610c8c468b87170c325864d148d0d56187835516e1158e9eb82108a6f14dc2b18bf88b8729743278b968b4f43445f485071229158e18f8323178514de1908323173d11ee39d856a88e7166447144059f163332201c54f0ad90f966cf86d887c71c7c3de43c18e3e0cbc477882c870b194493985ba86ff1eb43e582a686a73a4475286951d390d161dd88c885fb1c6c38e8b1085e71c6c38e8b0c8597296c15a94e484f745b400c4263a29e30d20fec1fd17cd097620884090c2909561db8848849f2e0c27b42238202088a11fc23f0c92191c3228a4c847f08fc541864f178108fe325864d14a1088e16582a683fb07f410c85dd275d086661b852d183907f662385dd188907ce6268c410a5a309a0dec8b715222a1c3cc8a2e8367) (q (ReplayFast.packedGroup 6 0x27c404881b9053a472c96d826b047e1bdc2bf932d0b622ccc2fa87330e6e1cec821933314e62f8c24e423f83120a341358091053a4b6c8e589f1037208fcaae928d22561b8c504423f83120a3413580cb0186024437e829d25b6472c4f881b917b231ec2d883450e6e1cec895928d098638fc8aa823e868b16bc2d886590c1509ae0c4833b00560ccc048829d051a09ac37b857f2656259413083c3263a37ea135c189067600ac1998091051a06e41358431068a123463c8347199e0e121a3c34711e50e160018d1126390d162188189067600ac1a3833301220a7496d91cb051a27c40dc8345096e31e427088f2868b4a3454542fd933a227c4d889c5096a47a2179d4830b021c7c9758b6b2a6209a214ec18901221c7c2c09483067606e4146904304d71bf44ce889f131a26c44e292d70e3a127c8f44189831206e44ad889f12ea275c15a85110dce12b437f8863100a113c22483190d8a520c507864326d9062637e81b90526030c065801d18f60cec46894cf290616c447b873b1b7e1bec59992c5031108fe946902b230106264f1895b113e062425082b5156507ae25691aa8357479c55a40a3814606ac0f5801d1022290444f89c512ea263428986e70e3a44ac1af8cfc83d729044508a01113e27144ba898d0a261b9c38e912b19fa17b40e1c35f136106f64268733180106e62ed917507c106ae05181b9144e00740d5871d06be23f440889d725ae12b493141ab91fa2c0c55188d915ee28bc37382b50c9e12b40d541b9814610c4513801d01860cec25c80cb18f62d9209fc6ff10c6201409f41b38e3a263209fd1ab120a3eec5d440a38146285207fd1231f66422488b807f1ad5028e0d980a3002a02d405b829301fe04fc3a381b909fe49045b18cd10ec506e6a7e8a4110222ddc0d5413f814600540d980b5016e0a4c09f80ff803a53f40dc91cb07c206f499594e70bea293c39d932d26fa0c6407f912b08de231c494890e837b06e400e81c30cb21d1c2ff942e83731c7ca418d2922ea4c5c2fa86fa8367030c051ca15014623f44eb897513c6034467841aba0224bec431880501bd04fe11f94fd11fa2ddc36d901110c620140de868f01bf1c7436284491605028e50a81b901be04fc0d980a30f160e7437085170e420a4c00e8c830e8e19448aa9583035506e606f813f0366028c3708293131a1c740f5801d0a2e10cc3a481b926aa1d3493c41eb847e4a34ac187cf03d640420dcc40b228a007428b80cb0e921014261853f068a06e4a9f40a384d617d4051829284d745d499683331f1904fe50a813f29fa29040fcc89f13c626340c484a1289507ae43181bd8e5a55a40de4189913e141c4f6413f81be0a4ca67801c81bf1bec0c48721036604fc06f91cb28da16542c886d9084a07ac91f89e113aa262c24a826a83d723f48ad83e129fa2ddc37f8863100a11245818bfb180a499455a40df8df606240d98721027e3de49dc829301be033401481eb03f2546456541f98c0a27ec2d141eb803a53f40f5951909960e6c2ed8e1d0dfe218c40292411022226c41989211152224c0b7871d218e52dc4f741eba9fa007430289fb0736123437f8863047e23f442c944b137104fe37d818903661c84149801d28da34a47eb8af5038604fc91f86ec8387293c8e594fd07c223f4408912a83671c840658b3305822dc20c4c6fb2772070c0c481b30a520a4c06f84cb1c3a033401484e105e6381c34b41b38312070c37d80cb052606cc3a381eb177e10b4a7e897083d7334422b81e883670a4c00e80cb0312070c37d860503661c7c16081e92666473c51541b3847e4a344fd919103d606cc1ea842c83d707e4533892e83d31c7ca16418983861bec0c4878503d20074a3684cb019a3f5c014839b0bfe0a720f4c54705ae289c96a8b2503e6353417e418981960a4c63d801d0676520c2d887330e6e1b644f58f8b20fa07a471b90510311070e9dc86fb03d60a4c06f83e528da03342ca81c300520bcc1c28697078622021c2d46d0e921bec38f8651070a1864328862b0f621ad2179c60513f6168c4fd94fd05e50f96149801d0e9207ac37d851d09861d5c423801707ca21bc9b543e5803a130c28e80cb0c0a27ec1cd82c508b20f9456841eb8df60a4c00e81eb0f0a51b47eb829d15eb17fc994429d853a10b20f5c293003a07ac065833b0eae31ec97685b115ea07120f5c6fb15f21e14a3681ea95f30a4c00e80cb067631ec2d8948303d22bd604180870a9e464a3c2c71f0f090e1636c84431fce42341c24abf89e63d5a534ca69157e4bc23c2c6530b021e12577c86d0f2e218c40289150baa430493547a78dca1e9a56fd46d03812b4e821858f2b352a1e330946d150e3584564d0af045e1fe2543d46d2b262a1ca2990af286d2b0e004839a957f54dc5f74aad8cbe15fc9c585b0950f08441078661005a2cd2515ca2b073529be7db8aad2aa925ce32f89730b59299e53391d8853319642ff8298945700ec0408f30940f560c4f0849b13ed2626159923c930f2f0c61983a118a1260e1d980889303081c1f84973a376182a30cd3810c31222695188cb1f1d1866a0786189067252c8048948824f21a43b088630f364a349bf8889260a049a135c973138627fc4f089d5141a09ac192883292f312cc978496b8cba2d9a454c8a912d525c61f095830dfe) (ReplayFast.packedGroup 6 0x99a037c6fd00a200c433093b300de17d481f8073012209a419984590ac6076c7c6819d144e313c98980031bba1fdca29905880e740fc149946d262e1bdc556871f227e3314001827d215e377413b406f80a24ecc37e83890c15014609380c90dfa06e40288a4500ea01bc2d785b10cbe03fc2fa801d05262e3400e870510d21d844318805029a206c039414d967a30245328ba114422dd207fc12700a2291403785b10cbe520c0e586fd00ea03240dc834501fe123456e81b9024e03240288a450dfa01d403794830b62197c1a280ff05260d1c37e8a4500ea031439180c916ee0ab473640ff829a275c37e828d15aa1bfc431880503961c8c0c480fe829b1bf4149870510d21d840a6870510d21d84431880500e6143c11f8bd280e71c8c2ea86f900e508fe1798a5480e71c8c2ea8c950502430a037c6fd024e014452280750e46032403982fd047e123403786f7061a4bcc5c685f5065908fe02881270dfa01cc17e81cb148a01d405f823f0bea3f5c1968a71144d0cb62a186ab2ad508fe37e812700a201cc18c8723019206e400e8293047e4c4a17eca450e4645d42fa801d05261bdc18692f303765242039c6fd024e291403a80c90d3a01ca156c1a3038e06f62568b19180a3464604406f824e02fc5228a27003a3f5c03787d280eb2c9c09c40738632049c02880bf148a1c8c37e81b912e601cc14683470e0a218c4028075037a113c860844b0a1e1094213904116d6430c5d141bd824e06e438288690ec203240a6cc05167a2b846044075a2ea524471240738dfa049c0288a4512e60c6405f8723019206e456a8a2706fe1bfc00e88631fae201403781cb22fa2cb49bd85a900e6113c22584250eca2b9a039c6830bc63e0c73c84bd138d01be8ba80752921014609380c9037201bc2bf814d0dee014499685b10bea1ccc32f8b8d0e0a218c402807313ad014609380c900de01440de8b8c80a30ab418c8127029a02fc037932b051a098406280c90372164c95c842526261ccc39094e7207e0e1421183ad22a23c3c83a83c7073e064402842ad8632049c03780c922ea17d45c68127029a01bc37b80c5017e07a421280c903724ae20a6c06f029a4cb451385f5003905360378127019206e4513801d017e05340dec35f16ed05368fb884d06321c14431880513ae4304225844f13da109c2878b1d136901be09386fd00de053457a8138829b1bf40379483024e03240dc814d051a0ab434e81bc855b29144b941bd837a472c156850f17a61c1452a88690ec20bce5958bcb2a2e2f42156ca4f0e0a21a43b0886310862014227844925e21b1c57585e70ee60f64576414d824e032437e8a4512e61a740a64189897a2b720a6cad5037201bca418127144e1bfc43188050b621ccc00e80c913ae43044f6818905e605320c4cad50dfe218c4eb88690ec2210c4028a4f177a06244b1895714d2112415686c7128e254c1ec895485e71cec39b81c9897a48520a6c6fd01ff1bec039c81b0ba901be09380c90dfa031405f806f02724f9499087be80df049c064869d024e01cc06280bf051a31ec037814d066e03fc39987210b5a313c1cb8384837b1c14434876110c6210c5198923181103fe0a683370632049c03980c903721c14431880500de02fc062818901fe2eec63d870510c620144ef823f20810536037812701920722037c1b900e60a3437e81270e0a218c40280c5063203242c0865312e60624290806f168e03fe4eb844f0896143c21389b480df1c7c436879710c6201405f831900de0204042806d023604ec0b4891515de1be44db4073824e0324513801d067e0cdc19680bf18f6490c09380c90d3a049c51380c9037206f400e8ad50dfe218c40280bf066e0cfc18c81890e9245f407f937b10a605340399081000505360c1801d065a0cdc19f83190dfa2cb42d492f519ea1bec0a6823f884a4ae20dec127003a2b540dc86ff10c6201419b831901921c7c3298b2d03132ef422789cf12ba25ea093c2f30afe062437b823f024e06f4a73412783120a34179932b0dfa15fc37b823f03720f5439182fd262651b45568d290b62222495187370e762d1c0778573099a2d742b581270e090f560c4828d047e0bcc99583d503120a34179823f03721c7ca419313063210945c688a10e0a218c40289d7088e1ca41f244058e8a36b217ed46d0e460bf457f43479a8a4cfa179c23f03120a341a382f3080a51b457f8af507ab55d44f889d7133a227c95f83d4880b062414682f3068e08fc2028af511424afc1f2440583120a341a3823f066e228496b83e485e70d1ca41833f0e3e08fc0c482f3047e1bf41a394630b0225cc48c8189051a22841f2c9d7133a227c4c6871d07ab12b449b434783120a3411f81b9068e520c4f883d4868f08fc1a383e528da2bfa1f2c1b9047e0624146834711420f56aba89d712b6227c4d88a0f1412190c28884a9256d07264eb895b131a26c45078a090392284a1a3c319031208fc0dc858105390bf601882f39a522d8498a429d93ae227c4d88a090a2212a48268863100a43cc85389ed168e278a11fc18901220a340dc823f05e64b6c14e94cf04d50a760c4828d047e032c0618c7b053a16c432c92af03722f64380886d0f2e26744ad889f20d6284a14ec23f0122062417992db051a06e419d826baaea0bf211fc189051a))) (q (ReplayFast.packedGroup 6 0x74196851d0192028a196c05113ae28044e28975095a2972051c4c3014651943ab832d0cca078ca0490912aed0d164a885df12a507ae0f58051068a2904064928d13f2256c4e2889f096605bc15a8c6c868b07ac28e80510dfa007406484c301861d5c05180cb28ca0cb433282c103c6524ca48432d8a3a1d2482e94f5212248c40ef945726de54fa0f5c05119fa2b540288a0113ae07ac4e241a981a2109c3d3416782ce06a218ac4ad0b850c26040946e85fb41d45e342f58df2035c21e8b7c81bf037c62c414d805a0532179c4a116f501be402806e855b021c813429d83760a2a135d3e90c4909a64648cd306123e3203bc22d0132050c03b423f872615aa0f6cc3f21e6302203ac65919461b4c03a41bd8152085a0dcc1b325e1049e0ee909881ff08ac89d402f990e00bca2240cf8d7645fa037d3190d1d014601b80c90d3a014401b8ed1148a01bc1469431003a1bf44b68ad500ea0e4c56e80c910a2218c40283370632275c5de844e80df1bf40288037144e033c03780c90d39037e6a281b72a89033e0628a45286201d405f8ed101921c8c06785f50dee213c43b83151799033ea18860b068e3fe47eb406f80a2289c01b8a4528621bf406481b900de0314522943100ea02fc29380672a1a25cc5e691ad21ba04ec1178267109e3d5c03e911e80df0c644eb870510c6201422790c915ce143c2138b47175100de037932b00a2198409380cf006e02449f28d6920364dfc44f89d7133a2824883921b1f3900de037932b00a2033c0938a27068e1bf458680df006e123407f8b79164e17fc05986cf05160b4c0de8d7b06b6103c2b68e1c837b517426b86b281ff123406f932b068e4c5c5ae90d728621be4889868504fe03aa01bc051019e01bc093803715ea2c340dc80fe806f014406786610062158c0ea806f024e289c06f931716c24c8458687f905a617fc1b8932b068e07bc0dc8593037a062c9bf8ebb1d163a3c75a8395006e369a0dec5ff0cc20a64a94825b0822341a06fc66101962d2413481d90ac5033e028806f024e4cac37e80cf01224f940de8fd9144e165406680b705e60144037812701bd06f603780cf27ca024402881270e3e3e5480d80de819f01440378127265619840678fd9144e158c6a2823f0026005ca36858514a62de47c6845f08b2117481f8c4f03da09ac5f186f9208634fc0de426ba07e1174270904306d508fe0a68ac683db33a43a28ddd168a085a067c05100de520ca3180cf262d049e00e824d296a4f94a2940df80a201bc995866103de1bf42c980df1fb2049ca3680cd18b22b1c05b8009029a4f940f694310da63e540c5937f09a21ea47438eb31d1a00dc6d141ed80120f9c5fe81410e8a3e540dece851bba1ad20a6c56328a601fc0f6412780a206e404893e101ff09ac4e28641141d037e028806f26561bf40dc85812906518c18c80cf053a0a4a067d483006219840488b5704d101be028806f1692275c256805100de2d24a4194310afe033c14689d70b06037c1bf86fd15aa19842d990bb0d9e1b4c36b81b90dfe218c40290c101fe556409394cb2436124c17a814c824f1bf40288661019e01bca4194310afe037c5a4828d13ae2b540dc86ff10c6201486080ff2ab221ac3c3858306fe16cc85d86cf0da61b5c47e9009029a0bc410b821128a6071c1518081077e13f42958127037a2c2c49d901f189506f649a8829188d049e0938938829b198415382a527be071c016959310e613a48de8c1d18422c2c61240eba3e60a9a067c05100de2d244eb84ad00a201bc5a49483286215fc4eb80cf0dfa0a4c06f86d703721c144318805218203ac3a594cb01ff502461b8c3d284230fa075c6610a3e23d4016805f28b24b7469593db186e30f45368c3e819f01bc0288b4913ae12b4028806f03721bf45a494310afe23f44eb84930b0a0a4c3308c590b6642ec36786d7190203fc9bf814d0516033c075414da6fe0ae413f89e3237a14ac2ae8931261e2d4207fc0510cc201bc5a49483286215fc4eb81b90dfa1c144318805218223f424985850526037c62c86cf01fe2d8405a802d2b26085411782671a5e01f41458e831776037207fc2a9038e278c5dd8c37187a2c2c61f40df80a201bc5a489d7095a01440378b49290650c42bf86fd0da61b3c2c2858301be0a344eb8ad50cc247240168b61150e54944288863100a16cc0dc90c1029a532c17d80ff04ed05363bf8c3e81ff1bf485d81ed010e0e341b78b3f0a5603fa093c829189103fe44f882913f1037e3308c590526037c54380ff051602cc066802d2b262b2410a40df93ca451c670406f80a219840dc831900de007414693e112da0cfc19b8563038e037c58688fd037a2b5476386fe81bf0144037801d27c21a74037801d00a24f84146896d15aa0cdc18c81b90dfe218c40288fd01be113c5818ba117fe245ca998c0880df1bf418c8051037200c40378723144e05342ca80cd16c2049c05b82a9194a15fc0e3823f066e0ab4179c48d18f22d72156c70510c620144eb844f2192144490d87d7084e491c48d423f8afe15dc47e81bd0e0a218c4028843089e178c5cd8621180905364be826908b24aaa093c72300622d8498a938a80df1bf402880310cc201bc36986cf0afe31ec2c0858512fa02cc05a8a2718b22a1c14580ff8fee42bc13b80738466) (q (ReplayFast.packedGroup 6 0x16743968a030e560b2c8ea83191fd616fc15a889e8b3b16a4094870110c620c42f385ed0bea1b0c393859d06322adc7f583d28beb44ac90d89172a962fda2f6c7250e5222ba2f3c70110c620142d486fd0252095448589d70b7e0f4c94145bf94b6430453a45a9803a04a43a48fb10b521c6431f85750b7e1afc37388c110b6440455a45758a3e0cd48c084c31c7e15d49e0908b07e116fe2df92bd113d16fe31f87191f8644aa2d4c1291f62283a2d1c065042d0c163318523088a00741b883c709a61c8418281c710e608422c6c01d0cc6434c47c45538c7e1f9a1fbc06506720fda02cc3b9285231a436b80588a7f07746348d810427084c41244fd877219542198821066a31dc9ba815f228512a60ee8c69102a2e1a24fc1dd26961a0416e449da9320d12237c46f11d511365a882b31261112e4768a8e888f245c1598b3c87a71c6c4f6412980a228040948055220d05360a6913c865b032c06184310df207a218bd55d1536410a0dcc325089905f638f8ad2819f1b6c3f487eb019e1a3a094c9c5065a4a3402a844b093a0cb432580330db610b49bf831902fa06e439180c3062e111c962940922561cbc97881c70dc61e3cac1812911d20f4c8d38c5a888f00cc669848d2aea4bc218bc93112721c644bc41b986320154019937f03161b6c8e584470e5e4bc43c7848d2b06334c218958108c204a439a804707b60f4c82183171c5d05f6325832d00aa4dfc0c5817d161a227c9dc8c9b0096256a0bec64b089600cc196849d088e06e48c8912b25e21b8cac1803d186e311c0be8b1a8373192c2258033085a0c6424e8cd3091a06e2223c93111b212cc75b432d88961274223849f0a2614144938433065a0c641908e3f11e1127e3258033085a0c64190955d093e12a4962925d2256071c37294cd27da308224fd55d0db6472c24f912b09521afc37294cd16121aa46104447888e1274225864b006610b418c832109fa12a4a0481e30eae26c227ed55d09524644274cc23225512a62198e3f1361127e46c891b0e3a54ea24ec44b006623f4325842d064a275a196c033065a24e469186e51235124e2c38d0088df0acc15588d88897015451344478a26227a216c6db22821af435d8d5288171b0c53d43e5898614743a4953887ab163ca48432d896e2e92193c517064d0bde28b92d8821b003408642df802a336a081d06902050ade39395268543162c35142558e42298a11dc58d04a9089621a87c283d7323c66e41c98e421c7c7ef81ad0006103c8b387310e6a059430b41ab8862500a0c2c2b3107105f6286822482d71444ab0410384660bda02cc0592a5e2e1a078c52b0aa5028e32594de813755c4081405580aa014404d85db19fa0f84abf86752675026e04d80c901460a340288a0113ae12b419689c48137028c00e828d00a21b6c94680f1088e1c04431809b02d62f4c4828af719824d720b5c09b00a2028c078828d003a111c380886b0f0e05f4431928d0db6192c09f84b302d64fbc0b7889e82d724ec9ae8b22827f24c49ae8b168137271405180f1051a0074223870110d61e1c04d88c1159a558c56c409b8146332405180f1027e0a3400e844700a21c04435878702fa0154586916b052a21a43b0886310624a340f782e113f20614a2182a123064fbc203816b02de24e49e982b701361e7a0c2c6fd00a210b4586893b081605bc5d6417da51a2f144998c55130a311209fc0f1003a0a3402a8051072e05f40c28b0d038e0b7c5588bd3174212b45e886e7027e34641af8bca81e301540d580f1049a4ddc14691b304765154a2987df26b503c658680f0835701541cb80a3251a0a340e489c50c9606ac8f386e717ee245c3ec8b02839309343918b0d135a00b4a2991b30a5250fc84d94a50b7d028e4e2805100aa07ac05180c903920b7e8f389d683f32abc6ab41c980aa007402881eb0146148414680c90e922b3c5e28b6d17f61b9c287947b116630642ad81c883d7176c1f2957e81471d2400e828d00aa01441cb80a305be14741ea84c322d62d140f5915503f2111e56a835f29f907e636d870110c6111c69183192aba07e2223cc3d1272543c59042df80aa0e5c051828d00a223f40be8b0d22d60b7c4eb4185854a0bc40c242df85be1af435f86e7117a2ac216fc70110c620149479009064a2ea45dd8703176905f64eb88fd02fa2ac45e9890515ee1b9c66084ad289505f647e864b064a1a748ea40a3a6ee46cc11d828d049a09640518b0d02fa0b7c03e9452885b032c391801d051a0bec1789117054a082411b81d9209e28a42e9845b07363f34302440b803a014437e843106be12e43028a0b194e0c642308ac324d106161078b39055105f65ac8b0d0cae55643a48211060240b4315817d030a4632051c24d04b2197400e80a307ca17e4526945287cb09648f740f18e464ddc12689ad28a6115c8d9943f010216fc07843d58e3e195c67341eb803a032c3ab8017282a07649ef82f1041d028e29081830cba4d6c8e69137102646ca02ac28d03d6028c2ed83e100aa55f41cb40558e8e0152051c1eb01460f5400e80c906be53f4ac186ff10c60f644fc89e307ca2ac47df890487cb4a3444f879b056a012c0b7812887b329fc50d88b71f7e29aa1eac0a3072e275c4fc8fa913890e5e0288a00865b3ea48d586e71599028e02886fd0e92) (ReplayFast.packedGroup 6 0x51220a4c01d0526025c2b493730dde17cc38787850186032c62e86d91666114422c84352916187c3c58149281250540f186650a720d9c34b83f082931bbc06180cb18ba2cccac0801d207e15a436c845108b2522c3cf818b032210d42da80fb0b9a0d9c0708087010a0fec16a8149043a1f348af479fa752173483e478b803a0a4c04b870f0f0a1bbc06180cb18ba1b6421a8457003a1e2a30fd03f003a1e7c30f85470f622af404290188f63062c3d982d7103e3d423cfc457003a29ca3c2c01d0526025c2f9903f0dde3b0c3c2882b0f3e26c23c2c01d0526025c38787850b2a00743d38367081e15aa3d3c515026615b4a2b87a48f0b17cc3778ec3207e00743c2882b0e5a1e7e0c5937f0f5119c604386708f332a346fa47858b2a00743c2878b94e615ac29e83668f0b165428a8fb91f991c363778ec30ee9025e00e870d207e1c8c16b80968e5f253c4a5893f1286405c4a0470da1fe0074149870d0e5d1aae35589308e5f00744d8829304161cba3bfc65d0012010c12d82168eeb26844b089a3133e034424a8e68891f00342474763854a08cc16e42e79cba0b9c0718dce88e70b5c2a3818b0c3e1ecc3b18edb1e8611cc7aa477392d203444ed476985ae1ecc7a98f411db2350c6e847639d563a246d28d431d7d1cbe39780ac8e1b1c34a27474d8e6e1c3c2d9472f8e16513a396c9a512c2263c4bb901713451c9644c88871122220c4458d5b11091c0e1b6836b01024e5237dc00d10391bb630289fb05891b964a8824713f91afe7498eb51d821a5474c46bd83b20a82355c88f0a5a2242354c66124ed183e28f84c3230215d4a7a860f0a9d1a8e2c087b88d2f020481e468b8a4e197c549468193f61814a7c82610c9d19de4cd82b3113919d606188e88c9f1a0c6338f3c8c87121482046358dba3482312c71d145d188684683c28c2f29f40b788b48c1f195404083b3106d17d636e850f137517be1db8c9080f319fcaa9840f00f11246213849124fd17b65ea83251815093e28b824e8bcf34f42b145df8a460fba2dfcc99216e50949ba80d502be463a127c433049d16a64c890c113251686040836e89271c7c249459d8e4255b22c6c71f2a29154e3fb826689fb019419c88f4895f02fc977449d81060214345442b838e21121ecc6ad1ae50d1637e805d0525018e293806323710c160ed8bcc820f1b5c160810726e90bfe52c85ba84cb019c32a8527235a2f3409d81db016a3c4c84383f8835310ac36b834480bb04fc2c9805d07c206a43a38cd10a36149ca208cfc835355f402ec055027e01740d4813f00ba099418282ff2a190c160338d73299644641f9426580ce149c09d82650e621272132cd732996437c1f9422380ce198c3a48f97030643740c741a98e3e127202ec13f0a4e007437e805d0e92060c064826522fa1b2429589d712ea06a44f1405d827e032427e86550e3e017409f85ef0dce0c1443189d70b1a12ba02ec4fd027e256c32685530446275c2ce86550a4e161c1ec834500ba16841fc831923a9167609f86550e3e2b542c6c5272a3e430ca3f4553860a12bc43144fd827e032427e454d871a176227ec30510c604fc0e584af93ae27e44ad898d0a12442a254c3b30ee90d561ac8354860b1c1438086e706091276331852710e654321c9c393216512668ee80888897446c68481e300310f6655283d888570ee43b243d98caa34242dd935713050d1638f8527077242dc9d58109137a54b218ed53125ed0c1656685ef095e1264555882115810b2e3228a12827f04fc513429f83ba0b72109d4271fd504fe2c9813f2afe04fc1f081291f62007438f85df0bb6164c3a38255287e0a7ca68890b07a62b544d48345093a551a086c5870caa146402c83f7077245b43b4942503b600640868bc9154905060f19408827f04a400e82cb0cc604fc35f86e729fa2304410945f156a05042f78b4282831b9ca7e8821156a147c3a494652ab2099455189ed02d212b4806413f863a04a4165801d0dba1c04431886110d620c4421880f0f0e050438c863f1a4642f418c802507b2148c4109583060a28e4895813f2812071c572839d039d04fe51c8819027e45bc109863526ba2c4a1ecc1411a461c044318319108604a41658805063a0f6421589ed29d2275a215cbf70e0630c21ecc58d0a321c84307866328da44f4032844110e62ff413b826b873a49620a0c70110d61e1c430880f10c60c74094801d028220841358c4912722b5c7df8c2084d704a4291801d0596032c06188212b06206436e84fd28fa0b0451c853f232209ac470864522de04fc10987990c6a2c4a109ca2511810506507831d059604a410983d90f2604a4165831d042605041ecc4a917ad084e12a8141236619dc0ee821318d10c7609482cb0cc6147ca6287491f2e198c28f8d23063223d41f7809580120252165c5a90a9a112c00e81290dba1c04431889f059620841ec921913f10b2e38088631086348c31f857b1f36009444f87190c1e1bf42fa872d1f0e204450182cb056a0c746a58a7f128a1094215851900163bc4414454d8dce25d2225c5a9003a04a42ce854d0aa62044225812909fa50240f183c08aa7154c27e8a0e8aa728e41e988ae8a9b16742d4801d02522084ac185230e8e095495094d128fa28e42a9854c8b3b167422581290dfa16a43808863100a))))) (q (q (q (ReplayFast.packedGroup 6 0x14fe29f871f0b321562182c5b70b0246dc18280188b6f0cc42f745998a4e4f9c906453f8a7e156627191ac8a7f138c03385270cc248349f385fd26ce44646ea8003078a504484f44e39da2127c300801c893f019c9068661017e3b44ac98bcd148a16c4062822f066e0cc400e860b003209948d6867104ce076414990dd1e2647ec6808b472031049e5c58126856705c415987970f1e0bbc5b991e288772a24108439983b2078c0bd428799a24c9c39e4235853e31a412094a883af16c439986d882ab15b43a0856b0e6a075c8ce89b102aa1f7405641558ada1d042b5873502a9075e37781550e2905e60eb89b1050e1d142b585210e76544492d856d07321a9c11a916102f20e6c2088307236a040c1538e81067e45d48fe856288071bac56d439987321d142b5873b0d72180c50a4287a1c215b20ebc7450ad61cd4a88925b0ada0dc4201919d06e20d240eb828688070dc43a2856b0e764cac20187dd2651100ea0383710b62160c89343998e8a15ac290925b02510a1e1b88287069202b21cac49d149a061a143c37109c5075e056815583ae449c37880150876122c0aa828701b50b7611e827d05e20b7416b438f85ae0b563cc8148853b05a41738e5d01c6374a11bc65f18f6184497b41278b0201640ee8c6f28520a949e58ca50a7e4fe424f8f8f092500be330858117160774a418127284a00ba0ffc28f00e107f637b87230f8221da0fdc521176107d6372899683cb1b4414e41c5857e50ca0dfc0dd168e036a0bbc01d0525023e10e90d480931da4024828d02ee01247a78033037e3cfc047899b02da3b5c44e8599145a27fa0bbc049011e05a40e28d5102ee3d4c81f908901ca15640f280811cc60a1c1b784890ada27e20bbc049051a023c0bb81bf009207146a880090c2a07d424682450e0a218c418884303f626744e2817518a627e20fdc9c5133a00240df815b02ee05d44fc824507e23e5c0c79153073a1b9432a8a0f12b642f470c8ae483eb091400481691386056c180899b02ea27dc88a8f9729f107160198a14837f0e2c0154177a22e06fc024808f02d207ec793903f29ee3c942ac839109123ca42b6803313ed056e39b94388093023c00481690526007488b83010e6e1ce40ad80491d963c9470a81fb072a0e641fc85b31e463ca402a859907b62f0a024c08f052600741c7808f052600740fa80c902d2445c1808009023a422403f8737042e056c3a482e105aa37dc024876d03fe1dc452d87531dea3d2c0bb81c51ea20d7c06a41f582d2023c149911706021cdc004821702b61d240fa82d51bee07ec0ff8617027e00dc456816f14ed07ee79380e51cb107d60478293071e00720f2cf5306be0394a7b8e62811f06fc0f285db011e1bbc00481690ad21c5439b87310e721d043a1937f0276422488b9123016a01fc10b81fb051e1eb411b909305ba2a5c08d94eb1e9a07d20fdc1e50bb6023c377871500121cdc0b485690e821d0c9bf9117042e422439c813b016a00a481f8dfd19fe0d7c1ac831d017203547a6828f03eb27d43b9872f132a39620f2c08f03ca17ec81f41e5811e16d40048e271dba445c79481e51dee06fc7a9872501ca0a0c73141e583261ed49e4408f811e06fe1c7903e811f0a3c201903f02b6422488b807f01021a8404781bf03ca1b44378870b01aa1c943f19381145a30ec0fe8f5101ca39820f2d03f011e0e4438a408f8012100c0b49117017e40fc844807f01021a840a281c502b637dc047912300521cdc39c87410e1e1c24a0587251e6204ec10b8081028a01fc43d838b23d640740c88b91023610e4a7581e903ca52fc0fd866503ea35bc52a41fb9e463bcc7a381fb0b6d100e3968403098e12fc38144038e5a1d040b4876923fe42248918847010214542014769872240fa396c29126fd0b5616a8ed88d431cfc30186a123c91c967a980e901ca374c0ad8e628e1b239c0b793cf16991a5e39b8261012e341c10a46659e9234c4711426384c630622e3c0e501ce369a276c5210ad5132632f91ba88e70b5c00142d581ca03a4727815b1b5d075e2e38d26812f020c04b41bf8a42211a0a4c81f1cbd025e03e826680f3075c10a4071803a01c439182d70a72000a039d13d042202940394071803a0a4c04b807900e21c4c38880c90dde0524a3486d9062213247dc801d291a14e4a37840f273223148034149a8d21b6418892cc80e301e4064903f003a0a4c04b86ef00e21c5439b87411ce620ac76194690db20c44966948d015a1da2038c01d0526025c03c93730e1e17340a480c90dde17cc7618569018a02fc0df882b00e2149c6b994bb07c651a455d41bf8dde1484aa6856a829317cc06486ef1d8600740a489a70eea2424396414981921bbc76181490a4255542b594f528d204d4207854f0db213b41f8414981921c3203cd373003a0a4c04b86ef02921c4c3888d5f0b2a132416a84730b2a51b400e853906ce4b2c0438081010a35ec207867b037e15c403c873b0a3e1454a298e83042e0a9c3fc87250c3e05b44ce461f8d7e284a239c01d0ce20d9a16ac59512ce00741b392cb010e56520a4d03f003a0a4c04b86ef02921c5439b87390e8239cc16a8c8915061b64599801708b24b3411b9409015a11ca16ac097003a0a4c37787150e6e39cc3a0903f1d8602b4415818b207e4dcc97a89a726fe) (q (ReplayFast.packedGroup 6 0x566c741922b13910d0e1a1852320b61eaa1a1c34300224bbc2ca4343a072519a198c85d191a40c2197c5db03022fcc42e9030822b0074338809702ee0be403f826103ba1a1c0ec8209014a02ac045828104fa09fc08a8343065e0e540c0432f803a09840f7867127e60cbc1da83310bb21624a34959b29e2519c094847784e21fd2198d3f3048a11dc6338331142511de6f680e31cf10ed600e867104c20e5642e8e73206237541b443438e46183485d85a5006239b4184432f9b4e3a2c7608e7d1d6a3a3c7238401028e34d4115874e85f334ac46a42dd8be64ed214cc5332a390a1e1e381288427032409441d7851a01720ccd2ab2b35057e300815e815f17cc05740758cb2101402880750bfa285203ac1990426075c03a8659206214748e6419980a2084c2ff86590332131c50a4213867e17f4109832f0cb21d14143932b093a4932143cd1b1f79084e109833e83af01d40eb85fd23fe415c0ff41d783ae4d14461813883af01d4a4f851f065e19643a2932b080a1cf466f86d50da600840eb8e6505b906663a281790d5d01d603a85fd0e8a196466191ff02b3131c0ff407585320be405586590e8a040c202807528ae35ec0c39257054e05641a18567033200841434343865e19643a2925b2a224c840a64299853200743a286590d6a4cac14c832f0cb204e41ca43418bfa0cfa197c581265619642d88b270f75084e2fe91fe81fb0d0419a860880b303f428c8a8500b104969bf8eba80b3016487b8745029603f4a1183b905fa0ed400c946d01fa016487b8745029614643a3873f0cb61a34390843320463fac24682fd0122084c065884f0bbe0e741d883b508ee5174acd84f701de11f43e38047224a1acc2ed860906e20cbc0e38d3f0dc2049450689f31132184c4cc4125942a1c14431879b10862b9459788e3024a2252197c48d054a0ae450a899d26fe27c463a4213a1ee1cfc3a3829281fb016487b87470e7e1c8407e843306820cbc1a1833504260bf424f84e3909e0a4a24fc0fd066a125e39089c888fb077c94942fd8026279a07ec03101fa43dc02c874502961464917946d05f903f687b80590e8a1d1c32d83070a3211dc4de8721029620dc04080fd022200640a5946c88ef0ee41d883b5297e46fc21c854507720ed4a5f8d390df2335205cc0b908fa11da16ec65b07ea20dc151c0a51e110166a65805905ba14644de82a309ae09da151c40f054512463c48a0c890f2d7c62681711279016616e85190e8a121c032847f02220a8c4de874700be016439091d70cb607640ea8207231e006404486b327b24b9c8698a230bb60cbc36086090b3a289c4d789ff141a278424889d488ff2aa49dd844085bb196c28c87210e7a0ec415182dd09ae05949fd42dd85ba0ed432d821726f201940ec801885bb0a8c1da83b109e2196c009800d27ba4b241548d0b09ae48ca151c2a3192e11fa151c519245e465427c84f50dae10fc243806527be00649c782a305ba4e0a151c51909f213d421f848700ca196c39082a30e79121e32d90d888ff196c1d883b5299611fc08784d70b460a8e9ef82a326f111fe28c8721076a48bc15484f7228a076436886d7003201949c587c6883f130c66c860e88270594a3c440389e63e3a1d4c4ad21810e7e1fc8069243a177a1ccd57f0e090e3e3d68279092e13da1a8c15f067f014450a4039871645d40af85af0b66531c85286d70da61b3c2c185850e7636fc01c8293005242249798b6901ae01fc5b09393254602a63fb828a807316cc39d8dbf214a1cdc2d791752112161403f807d007202a405381e706020a345228b61225103c6078950326010cde37184028663282468b8a0e82bf057c137873709820cc4242826f0de21cc436c80b30b0a3f5c3a643319f6a16b20afc48309120d7c1ad84c104de1ce439b86f119ba1d0c31991ff0b660cc48ba88c307160cfc19b818b06a23f542a5916704021a5c041815f25921fe489e81c105160e3a1a8cb6126f90cde1c4826f0e6e49b4064838904de1d0c3988aa10c660e2c1838351066e4bca17ac2f522ce020c9fb43378906121c24480131a7a2f34147826103d2072c94582d7066e04d40a44337951a256a198c58529b10c162099302822b0a8c85740bdab32151a049c30f081214e47e8809321da53ac08a4093861e10247e88ccf0a72004c00680bd0916090c2e2404f8126107c0274289a10604c47698d2b20fe514a117c38d08fe11d4aa74227948a523a0e8c6dd0c8a19ba0d6c0bf018a4bbc1cc8bcc835311048d08018829706a40e5411782124eec72540ff8d524cbc300931a81ef176420891a2815f1bbc38a40218da64ecc391871f015e44bc08d87210da61b3436a83c70cc207bc0eb8337066250d408b83ad07ae03dc10b839f1bba0084816800109b614d40a580fe81ef1c8c39081ef040e136c21180f7224e14d207bc6670d2a4a2435a80f713d102be36991b70e421c7c08d866103de085467c82771e1e23fc0d680031bba108426a83ad03a2051415c80af032a0ea4144861b044e41ba0a2c04d0749046e033853f1d3e02d408d926f1ae624743458fab010a051208dcbcd0e62166429f8e9f016a138ca86822f236231eca1883310032076408d422faa1a08bc29f8e9f016a127c398830502122afca09449f8a7e3a7c05a8c8d0e0e127a08dc0970235) (ReplayFast.packedGroup 6 0x4c721c2c0150026566c7f2828d051e4d240068041016a462c03a924700363f7c1f9802107090fce28f80750cbe4d2421e8015001a1be4a4b83f506d2021c040867128261f821edd227184d0f2e3008cc2879336340748e46837350f436381b8877f10e47c743b5a2ce0c021d8c20b01590ebe208868883f3085c0fc820e864f002410b42fd93c627e467589d685e71b549d38ce4831f0144a3083b1075e2ddcac18327031e0f841da82f3091a128417e80c9282a45ba1dac63f0e3213a21d7c63f0e32063c1f084e9290a0d14158828d09422d02193cb7705e61234669833b28c2123466983af064e02d418c803108660ec439083e1068a329c427876b10d2301a1d8c4a118410ebe5bb848d19b20bca0c7cb77019212840c7891b0a0e303a0c7c2f3094212340c7891b0a222f820c7ccd90251011600480a7008a063a1ccc51d0a3e3a021caca1326fe1afa1bdc4bb098a07fa1bcc71d05565382073cea91b3a039c72243479b5238ec72443438f5236841bd8ea6867f28f451a88a280bb285c02e8a188663160421d86a2865f1bbc81043238dba1f22184c6011da10bf628e85d309450be6325850f064a4a3a173c0330e0109a6219902504d10abe0a38750853f1c8482583f2853b0ee405e8c98850b271428980c9113d01e632b80788373143c0dc417982f23822138c67f283501be36f806e835755740d54247855e0f2a11bc50f1179086e32d88ee82ef196c1d7415b8bb617d20a0c54129e5045e2f98e7e80431cc401041158e7e0a7c33c8924822734ac63440f78c823562052c719244901b66ba8d550792554200fc335104238fc261841f02b610cc81e908b2a01006e00d8723003a0294089801f019202fc0628cb521860ae411c8077052603dc1408c5d163a34b42ce85db0c1a045c2668b5d061201447fb94f9263601b47968e1b12b2270c508899b07b6466207bc0a5003e430c65a80c5017e044c00e807705260a0413e8c5d01ed007e089801b003a007c00680cb005a04540fe9593025248fc13881810cee12444ff4115803e0294065817700ee1bdc016800f0226006c9519341022a418421c84eb09e615cc30684cd16ba55cc9c7805110bd0456089801f001a029406581772682003c95180770dee00b4018801b0e460074989860d030211c40e38d2f278e55cc244811503021834a7c89d513fe26bc1918f2e822b04a428c84f5073a280450789b1238e275a00fc113014a529400f82fd0e4600742718076803f0294a52872302ee01dc955922b02ee09b405294a5022640fc00d87232b364f7c5b0827d16d6007c989860d030240e408a82170e76198c9b4411582ee09fc5b0903f10ea04540a081291385050623f805f076234aa08ac9cd0fe9044e00d9111142a01444d881770e4640fc052860d022a0d1c1ea895b142a12d41cc88631062044c4fe8a05256220bc19189c10782274a089c01d142a12d41cc886d0f2e0604306895b207e006c4ce84b50562438c123875f02d23cdc15c82e70902044a08ac6f70b0e2ccc5a38ec304350296052833f0c190296052817700ee1bdc81f801b0e46045491592ab26261b64acd92f32072060450e89b10436050433181fd042e017c11b827d25b908de37b80eb06ca34aa0a0c723133e1884094811f1eb104560bb80770dee1b5c0a08181022a114421a8431259d050605b86d70e464cb46468dfa822b00744d880b70dae02940bb80770dee40fc00d87231d86050408a86bd03fa267c3108f590436047c3d192f30251086e26680ac83fb198ca868a9d042d045608a94f88283373c0fe8f2e814b05dc03b86f7207e006c00e87230b0e45d488886d9030202940a08ec3022a373c79789b103fb0dec3d78f36822b045425a81f507a60e6443188050b5207f4123942b13d2140c4e941fd929a43044a44141819205042284115971e48044c740a5a2ea060403b801b22220074a7c8177207e00744cd80a5050609f4153829d28ae3a62052c9af0dee1c8c2c386d907aa4d8c208946f1c9a114410d8f3680ef285400d903f02ee09b41a3801f222201dc0c0860b003a2824371870110d21d845008a13133a26c44ad864520a6091c4bf8f88803f282400e801b0c1601dc0c0808f0d0641ec77789b10dc61c0443487771e7a37b4783821d003e526c882408f8d061a04633864f03de3bbc6f68f07011e440c69a40778c16164c028917518be26bc5088c670d06179479e8eef1bda3c1c10e91f08037007413080970ce205dc17c80a50036395c30682a504fa0a04154807f0e46511405a868700ee03240658e831bfa272203bc01d0ce2025c0bb82f900fe098405294450d0e006c10a8663055202d472b81810c1a0a9413f827d050202ac9f9872300ee04a406283b51bfa0de41b44077869211da00dc177003a0984391820903b2045415380b50036183485d860b0f8200c40fe82370199006e00e82610412045415380b5065e19c404b817705f201fc0ee868703b2029405581ef27e60cc41a1839506920a149798019077e04a400d82711ebe3d147568e2d1bb63dac03b8f58850b00741308209022a0a9c05a83310ce205dc04b82f9014a07640ee8343072a0cbc03f868727e61c8c0088379076a0a1443d43b5876a26ac37b8dfc86f300441bc932309990ed61a4899f1ed50e5600e8261012e076439180c908a2))) (q (ReplayFast.packedGroup 6 0x15b47ed84ed030d07268ae81c90a720d9c1b590ff000602140fb80ad0b9a1704aa041f783920d9c04291a5051e0724266853900060dac8ae828b0bae06ec22841c9a2ba07dc2408475051608841b293090391088666783690006021ca0c41f7851e00740e9903f02ba0d94304860b027201d46bd808b00a2121a0aec369261205720e9d03f015907262408e4d0ba24f1a0aecfcd0b9a12149e341478b6a09b4391871f196e16e414f9309000e22041eb827f08460e8c10e814505ca051c0da87510322065c1208687266e10820a2c72321fa05740a28750833f1bcc2e5860a832b2d544b78b3c800b4cbc32c91fd000a094c358417f80fe02046164171a496088c2d3414d8376076c83e411f8ca6413a087c65d21663d5c85a86ae81d331a40ee87d116225114178823304ce017c58640e5868e03940748d8e81fb18f465840f18d0603ae0ee833081631c840848cb5018a02fc0ec844101621d9484791ec819f131c3a08603195a08840bc40b9819e02e444f40cf8192033a06dc43323d9033e1a2828d068a033c158899c819f00cc360864d13ae27e425282b725e102e608e813f0c9a0ad401980b9019e047409489f9051a26740b890e3142612cc97881b300b20f4a05cc50d13f1028616682ce811f1c8c239408b81161ea41b9834281170bd46ce403f9e023be41be8db8804f4a2c1a94023819200fc19e832b1042566c011865716ad008e064803f067a12e441080010862008c9ea945328aa01f482f8027282a022c14986f118e22df2045c001206a0d7c84d80c9104204a401f833b06320a4418091b318ae4de44fd8c6708563192013c00106be426c045819101922084094803f067a0cac19d84b903de09a414a93df03b2167c170829128b618144fd8026804700041af80c9007e0cf4195833b004612e44108431014209a417b93df03b2043c10782f1011d02860949415189e0e2405086f10e2a1cdc07540a1852609344fd868318ce047c7ba403f8972334caae8001086200fc05080f10de22ca4061809701b602e2078c0010526028601f835f09720a4412c825712fa1814844839a807f45ec39d94b310421ce4000835f0862557425c8cd3042e0284a29839b00fa0d5c2ed905f017203c401f959a81e3085ca2a81290522317ca298081076a0cdc1518fb518ce536462b85790b7a20f49a18c6481730a4c3788b7c807f005c32b858f03b600fa058d3bb0031023e2cf8d0f29a9009e633864f04963c82011c4b900021c8c38f88210e421cd48bd8c4f00060b5c1488bdd205e0d7c981886707164cec37640018192000414684b910420cb42188129004611849d183190656023c0788026811f1be439187330e4205342b18c4f03a6000c0bf827f0d49009e147832d266a208416c86f90862410c2bb83510b2219743418c670c0a27ec0138bbb0316121c7604027911a188448194151eea235caa889868047000441082d9065a1be4218873b0e6a145c82180eb282a19d418985908003000439990430cba198c16c828f065a1be4136843110f6032c01180c90186007442785e1207e182409483690ce2023a011c87b033e175c2c84001819602c4acd80b90df2008c82180b1004e0004218858b1a7a155466782150422116c1f780c927a9034e7b48f7b06ee37aa058c0230626410a011c0b9004e000416c828f065a09b42318723075a119c1d180250046005c181913d21f60b9406980b10f0618dc0c9819507ae44e421040238e421cc407e81c91f82000c13e83051bba1ad401141c987461c8437c93c50a663f7c0a780030ea209f46ee842281fb0e8c390826d08c616d47ef800304fa437c1eb8ddd05ca064c211821d0369000616c843108ba4ff4183852b081e4bfc1a680f10e621c840e493090002084411c916702ca29ba078c4312086213c94e817281730b64147832d0df210c406b80d90172117401881bd061a213c1a680191a7a2f3410a81f70bc203f482a82a513ca4bfc2b680f1162e27dc645829a837b1c847ef8380817310c405c87350902118205cc0c9065a1be421880b901d6120481140eb837a053205cc0c901ae1be4218828320aa03ac15382a50a2e334c05c8d3d211a566a1c0d05500050b6616c921120850b6616c87351b7e1b4c838832d08c60e04001827d04fe00841368041074622041eb8ddd21be515421182e5028a433410e80b1213a1d441fd9302870300843908661065a454216cc2d9096e1cd46df86d320e20084390828f065a118c2da804107020c3c1e143818e4609b400184d504fe09f400383a307ae108c10e918b21be1aa417290af036a065c21042d98e6a36fc01087210e620cb421884610666313c00182d904fe0d949fe81c922ce2d1483942d9800609fc16c43518b2206f600785e6807f18c41de861c804f009c0de803e85eb1ea41c0834282e70a3416f80d70df20e1c1c4817323fe10f4352838b00260d6c1af80152b360d441cc8e8105ea51dcac686ed13f63ff41f1856507090bd68ff843d01ae005437c828b261250647ca883b13f60e120b9c173051a4dfa0b9c2df01ae1be41c383890716004c1ad843d06be1a9405a80152b360a341a8818b02e60e947fe937505e90e1e1c382df802a0b7c0619038870b4bd42e383c885bf0034020843d002a004c37c959b1fca0e1459f82df081e4c4c65b80210392) (q (ReplayFast.packedGroup 6 0x2d439f83410b02001436983410cc216cc86283ed1cad02d639f8341016a198407085810afe0a3c11385b300622d84153867b22c903861a093b281bb0d0442e40d383e6121c75c40bb8546080205ac01d0bfe50fa056c601217102ae38d88408117027c1ff911c80fb0ccc952407780d6218c36d83d30d1d01ae0358c2305cd01d60a6845080d701ac01580c9104204a2035c0330d3a1c1202bcc45008302e453f403d8cbe4c7a01aca13230a256a015c0011361008624380510037121c00ac33f0172238a000c0150002008401a8307003600ac01e915d00622e1201ac307003600ac01e915d003a003401a91970416021c156828b0ba203e42cb834a806b006c183915d003a00d404382ad06ca4fda01ac307003600ac01e90eb006a0da201ed15d003a1c7c14f828b055a0da41b38463028d008600a801b060e457400e8021007a035c05d91970a721b641568002807b010424290410e3e06f2010c0150042082c02080358afe00d2010c0150002035c183908480030054183915d003a003c00980210da6162c63d81a106d6333c1b4881d0fe2032404380810002148c41b918904be196c147860b00d50086009802b060e457401e8021008212140de86d88083465c04280dc804300f40078307003a010422e931b069e0a3c2668b471c9a3f7c14f80031bba108c01084690759010600d83070082015c064801d1af620ec0c5836906ce324c1798c1080af00f4009800f060e457400e931b069e01d40fe8307001e0d3c98d865f00ae00f400d946d211604dca6193eb06ca0a84828815c80eb197c08180ab051651b40db829f026e046c9a84041801e0c1c8ae801d198e0a3c36c8dfb08b251b41a781390082046c1304041801e0c1c8ae8cc70db211641a78051051e51b409c8dfb0026007402181fd29f100f6009800f00360c1c8ae801d0e3e07a4020836906ce06ec01e814d1c9a12141a7805703ca00ac99585f31016014411c8c931a2253e4021cd851b310106040808508120b248c686550fe1006e00d80430b1e01040f1825c8087006c3918307210a00349c380430f7643ac2cb919704e21fca021c581006b030c247401b860e00d400d9085016a4a8a00dc0350e460c1c8ae800f008202042048075003601dc36c804306d64abc5a3828f069e04e44a240778026003c2c58c7b051e182203ac04108221c8c183854306d6015c24b904303420324a0440578026003ca35401b851e006a021c00f0e4617c440e87f108aa196c3e288368083003c391830706d20d9c9558431069e0a3c995801a806b0c1c8ae803501020da41b386bd00021c8c84280b7292e1bea01ac307006a02141699223021607648424035806a0aa41528307051e006c01880b50cba006435e821505120daa01ac28f060e457439181d9210a02dc36c959b00364bcca7882df0cba4cac2d28f64802b00d400b80150622004418780410006213c1898e6d06da0214040804319ee21ec379801d00ae02b426684cf0a3a03240c38571284604a450a4057806a00541898011061e01040018311109e21ec379819f03621822020c03500220104188830f0022005400b828104fa21ec0f487231bba04ba01ad03f00ae072400e828f006a02043fb836906ce1c8c23a847907fa21f403a867509a101d600e87f7051e006c35993cd0206473201ac05703920a3c8ae80350e4634ac03b807506d613342e0933280eb006c1b284750c124b7c03a959b09a101de0e4801d006a34ac20882d100ae0a3c03e83650116134400085490d6601da045c723003a006c35993cd0e8a388439e407d86d6133401fc5432b3500d602b81c904fe09f4147801d04da0ab41b483670b6a118c23a847900fa051c7e6904110fa525c01f80f3011600d4738837d1b1100d6070837d006a053c06940e1803a378c6e38dc10302065c35981b52296364a01ac37d01a63dfc78d84070d6e1d5401a8834811709b47b08dd71eba399c1158407029e00d47d6407d80ae00740e482ad06ce11e423a846306d216d413f827d051e09b403e808b1c9a137c43e80f301c2038c68882331c42099c0008f930d5d038e35981810492034c78b8f2f1dfa053c1ff8197013e428a070c37706ea09246de8deb029e0ffc6f681191b8a1adc0cb8755036a20d46cb809f2296373a045c22f06cd01f600e871f0e4216e423383a31fbe001c1ba888108460b140a29127055e0b9202bc1c9003a015c39187f70086136c233837309c1015e0e99127039209fc13e828f04da015c03e8085027a055c0b282d300860da41b38fcf011615b47da80e10b6a10c486b81f102c603ec10e87cd01c607dc7d64163a1ae0074688943102c651b485980e31bc237646f2855702cd015e0e981c904fe45740c680571a82122a02bc057031907de6f084011bd1015e24186d703a6449c0e4828f207e08840d880570ada3f6c0fb80ab08f61ad2110c01d0c1a182c00d94e300a24524a7c80fa80af0a3c81f86d703a6072400e81b10c12015c6428ec50542022c0b1d2f326fd015e0e482d1207e10f421c843103a609f400e828f0c120d94695805707aa4bcc0c5937f0115015e02b896b0395015e066894500ae135c0b1418d83a6072400e828f0a720d9c1b587ff21fe021c0408fcd05b6006c94d81f7031a022c1108fb901924dfa110d19500b204a424341f7803a) (ReplayFast.packedGroup 6 0x34aa034c4290a120f4202ed2932a89014636e853080030dc4000404988b240e201ec5070a064a1a01bc2d3080500860158050803f004c0108293003e3132010c01b01aa40540c5828f04f20aec84481488037006c50a80130ff9007e0358863100a2fdc60b8fbb1261006e147801b13da14641c7829323820aec0c582d700260524a36939d005209ea00dc01b05ae0a4c8e0818b057600f200dc4d300364704149401bab024dcc16b818b162e0aec01b401390420cd400d801f295a40ec2628435052203249b980212382062c024832f0e6e004c16b958100d22c5c15d803705220172034c8210036007c0f594ad098a0a44064802123820cd481d843500920cbc39b801300fa4dcc4f6807500d101f616b818b04c6238ca008ea080eb22e426e80d11ac901a64108335003e52b4a5c84c50522032401091c1009201a436e89ed0a0240ec21a832f0e6e004c38d86cb0ef601d4355852d07564ad203ac01f297213141488021238252b44f685010dba208419a80c9009201a481d832f0e6e148c2128a5f1f4101a60c5864517ce1c348e94049803e52e426282910042470400d833510424dcc06494ad13da40ec21a842503d6012400994090c76198c32a9353038e28e403480750dba27c47d0839d0b4240f405a40758316238c0fa8e9680d327b438d86ab04c62f9c10c86dd00d251cc336877925fa27ca034c52d13c501264f69581009201a4355826317ce14b49bf86dd0c8a2dfc584406985ae062c02e83cd27ea05bc24d8eb880bb062c01e404985ae062c58b82bb006e00f69bf8ea0806f27b4355814901ea012473d4021803e03242628291295a148c41085471a361d043ad401f803601a450a83450192007c01089ed066a148c41094fd00ea0244480891f006e40444318819007a198c1f7839d255a306201ed4fd12024044430880f10ca218c62a803d123e1b6c4f6871b119e01743478c191fe61e7203ad3e511be0024010882100d2151c00d8a15068a0324291803d006e0a62034c0690e6e198c32a857480d30cd471f86d500360a5c149403783e60d14131401f8192008419a80370986007c11286630027032c291959b002650541cf4037806e285201ec131154d00de00d882129fa0d14010803d031e0f8437f803704c621ac3c3818f188a407c499403d80260f02010c01b004247dc0bb8a14806f032401b8a148043336426188210a46008200dc01b0cc60cd44108523007a22ea01fc72b051a24b201ec01b0cc6234c03280090a460cd40e790b3104247dc01e813900d2131401f406988c201d47ef403f8a8e030c4f68453109e43ec23382e5058614cc146818b03e6098c35583ad074a01ac2cd812101ba218a01ec01b0cc61c8421990d303310086219938118ee103c05e401b807a0cd40108feb014e52b421987210122032414680cb018609840c5801b109e1a0c302861e807b008402c88df066a3fac05388210192432c841824e804301a4010803d11be2ebc03e83c4807b01a401e865f066a148c2648ca9160900f60348fdf051e01a401e8a81014e208414685470192062c1c68a3913e2281c03b80d2807b0634010803d007d063605a802110420dbc03ec0810319008601080691fbe2eba010c0210cbe01f2054cfdf07dd0086054908b051e00f403480a706b2181414682610192008430f40a980d20cd47ef83f0807b01a419a8523007a52e481d84c50de61b5480983ef0e6e0cbc341403d815201a401e88df0bf2032484d903c807b02a403483350a46065c469803d07e21ccc302840d1a060f120cbccff031b032481e40a980d20cd441080a90736114c7ef8baf016a5324016887f109e1a0a054c029001200ec46f8cfe80d319540548069066a148c32a83ef076e234c00488210dae3424229819680d3195403480a989260632034c65511a600b419a852307de18bc31688210da210dc7c5844b033a032401680692196469414680a8832f04641cd418d866a148c41088ba814f203400f40398dae39b2007c18f091a1bf4007843109064224053856d0389003e1c8818f007206341ab835f0716065c82080090066164400781a11fc2384c1078822801f003c0088590832f2084a5981288327561c302418d871600a47d980090e6a1ccc1fc87350e421c8c0948fa71a66443409d41878a3227b2028c05102ed060601a82e882ef0d1450041678c8a2ae20b1c6010ca616aa0aec5e5136103ee07d9444829f12c44d84071805601c2080cd2b054a0a9c0f081010111051ea8685270b1a0bec1324145882e26c209ec6510e3e43ac73681db042e0fa440041398056130c812833500ea3f7c0e74137850e236a009c58f0026078ca849425243d04c6136813f140104be32e82a927f2084410a825b02623b4c02c9452823310443fd41178bda27fa087c19310e219ca085c401009d041611180670cc614847ab8a9f010e0214699950d0ce245cc03387210e621c7c087839302ed040e38a86f103fd01b62bd806c81f7016c0308c691a5632946c08105058103e60c7812c81e7087c8e840e38a421632070c809214d037638d85070d1d02ee7f4855c80bb22fc02e8897294d02d619a83f0800b0a4408b80b5000a17f49269175107d02d62fe86590e7e1ae2002c3410cc216b406e80b50e7e0d0433085810afe001407082270b6602ec72b40e181ba)))) (q (q (ReplayFast.packedGroup 6 0x60fd80b9001e28bc0fd80b9147e164c044834503f602e402b83c70ca21c7c0458805013e00044f680210192018c41186c114ca041c2ea400180d621b43cb886b0f0e00cc3468501096631fc836926102ea157415e852f0001027e01986d10d9e1be42df8a6b08d627b203fca4100fe1a3a045c86300d60d1203dc015144e0324035886d0f2e21a43b088632afa01ec59e82f9165501eeabe807b17a60be4604407b80420dc402080ab14a9010617c89d6807b18fc3268645152214845d88a8e802b010401080b5113e04fc0358863001e00f400a89dd036650aa00ac13f002a01ec2888a6480f7003c312806b10c602242c986db0d1e18fc5328a41151e32e45358b931fd500f659e8511147e01ac431800f22162bc200ac015001e464409f806b10c602243eb9283116d00564ce89ed0a0e003c8c88021027e01ac431881910ca02242c9942b00a201dc5178a411522299407a851f0e8a10a456284e5073a14ac43c823f2b3d003e00783450172005401e86c100f6022c455851301a6292a045c00f068a02e400a803d0d821ca4035886501121b6c04589ed01a6028203dc6c10a16140428689ed00f6022e06d80c1018e1be447d407b81a6229201ec34500d621b43cb886b0f0e00cc2c98089007a192c322807b013e022c37a8a3724c212cc80f8c7f20da0ffc0a88001800203ca045c089001e0d1405c803d013e022c4f6864b00b22952045c06b10da1e5c4358787006609b414a808a813f164c007805680f7003c2c98057007a01ec4f6800f068a01ac436879710d61e1c019826d01720a54044808b947e12cc63f906d24c205d404f821f0176054429781cc80f7003c1a280330112052c8618a512a92287a01ec015001e0d140358863006602e404486db217e1a3c18c871b13da00f48618a7f2a9228fa01ec71b13da3fac0944015801e0d14035886d0f2e21ac3c38863006609b42c980b901121b6c01e80a50396005414a88b1147629e417582ef096620a463f821f02a201ec045403d801e072c05e86c0801f1c8c04485930db600f4053855b13da003c1f08a2702f601ac5df886310ca20c418b809b264a26ca007c03d0a422ec4abe80dd0e5200f40538723068a01ac37c886310620c5c05880f9061a031400792f281f3195480e84a9020102c601e80a70ab614845d880dd068a1ca4391806b10c620c418b89ed0a0614142a880b081bb00f4053855b13da1c6c04480dd0bd2191419188e1085a44ac43183190dce01acaae89be81bb0d14053803d0a422ec42c980c90ab627b438d808900d6045c431942b1521029e01e852101f22ec4044834500d6218c06e89ed0e36029c19192831521029e044803d014e148407c8bb1068a164c06e89ed022e0084035886d0f2e15442818505016219543488063063a0ae40c040b1948e02c45ce4117946e026c59e40dd821219f406ad50925e5029e064803d827e01ac431883100661c8c2c980a70df200f4aae8317061a05f49e1403d81aa27b438d813f00d6218c40280890b261b6c06e803d0d1e170c18a90c081bb03544f6871b027e01ac4318805011203742838d6906464a0c1d48a6081bb0f1c06a85511ad227b409f80890dea01dc04d88a70162244a06ac0a701aa04a402c8cb9113e022409f803300d6218c2c98a8101ba144459e813f00d621b43cb84d881bb1b6c34786bb0d8a24340b581a481ab30a409440d380260082053c0a7017b008405ac0130251029e09480a7027e01ac4318805110625247dd894a814f35a409f806b10c600cc2a880890c9a029c9418077085a0c647f59574814f284c1e3813f014e02c6010837100d621b43cb88690ec200cc59e80ab9d924ce47c490e3045a100404e841d02861d72053c727011204fc326806b10c64e5c44f40a181564c94525409b89a6140c03b4089909627c43918a270112031405f800f0032026c140887a813702fc0628089144e003c00c806b10c6201401086fd218627b41ab809b21822cf41588a648137081452b400f8e46005c00782a5063a3fbc096818f0342024632190e52081003e23e80170042164c37e827d07aa04b40e5817b001e12340c78e810a6e0d6c1af81928113008400980c9026d01fe52a850f14c901868a48c850fa201ca02dc4b50385015618f89b0809b1cd4399871f0e4644f4985813a8053060c3a48521003a0134004813b108e00a425e8fe1007645f4579807f01020a34209404d844601548be804d0a7a00740c482910a42060c0488af300b60f943a486c90bb62d641118c5702e23fd42f68c0b25023192026c01d03120a44290818322fa0244579805b07ca1d2436494b115ba0134a51860502ca2d649d0822322d6153c41280a10112458c11e81f900aa011c0308c5718ba153436890831b560e742f68c0b17aa143c1ef844e80b70074148822300b62b742618055022d016e00e82910a4202440c1804d2946088c02d8b5907c2270c8be8af313f60d74295818915ba52c424684c3014227541ed850f2002278202dc09115e645f40c190db15ba2a843fa404d95e6060c1d2804d20b2108c02d8751102645f2048c22316b202448be872114860d82048c52115a2083412b8251030604ec04889d904120bc41528c9d22f9024604d84ef22f901f67dd84950f1901d628d8109196a430caaf8c9703aa02c429e8c731872) (q (ReplayFast.packedGroup 6 0x201443280330dfa0054a36801b051a00e46b4801f13da4b1449c8507006d00e60068345051a0084009806b10c62014432803900b227b415f90c1180900e601080130d82000437e874b29964b1449c803798c601445ad401f802613f400c8111248e24e46028fbb1841006e37e8001068a00cc0358863100a008400680150026198c36d91cb003e006c342955911ca00dc3948628806f23948e5886510c6164c01c866a8037008400f851f0002004c37e8345006601ac4318805001a005401b80650cc602a44f6806b10c6201418c801b031e43cc602401f8002008400986fd068a00cc0358863100a003400a946d006e019400c80470f36164c360803d00360f9c0c784cb051a007c4728fff016e2ff405d8077007e1aaa01ec6fd001a00040108013068a00cc0358863100a0054a36803700ca0064004886d0f2e164c01e804113da0a34472818b1ffe0e947ef81cf0e72013412282ef169653a459e404d8436466c2fc8d63023101060108345001a1bf4000803300d6218c4028015006e004ca368065003200f436080472396219436d851904aa23943358fff0d8201ac435878710c61e6c2c9939d007e14ac49594e52156244201ec0010042004c37e803d29960a343a5403d8d82472c03588630b260a34472807700730c8ca6b4037801a000401080130dfa0d14019806b10c6201400a946d0cc644f200ac37104da198c1e381ef0b2604742938067018a0a3400a8fb7007204143908685017e00640c88217179a46b47f08097267a44bc0d0813b223e06fc9558605139600f401b939100a61dbc3d081a680734a648f54015835a0a340628067179a54348978fe1002a1c84026888124264b0200ac015179a019c331913d034244bc293933d2a1a0474009837104da0f1c65583d90d1a0fd401e803907f60f145a382fc807b38d46f19391011900e601b9391009d00de7138d7f1c1e08a404c810e802b54340338527023a0dc433183c7075a32ac1ec85c90d1a38347778ee52722042a006c037002a0034010801300021c7c7ca86fd099638747f589ed21661b041a2806b10c6201443680330cc60a343c990c1003e2cf4159846b120d00de010800d002a3fac4f6800121661c7c7ca8013068a01ac436879710c620141af828d006e0ecc01e8039167a2cc4860403d80261be438f81fd04ee18bc68640398df2091412d825309ae044c06c803905722b7c145403985d20bb415588cc806f00040108345001a0054146835f0df23fac4f690b3002601ac436879710c6201433183ef07e2019401b8039048a094c103812f28da20040e080d721820a2c59e88dd246900e639c835f0df21c7c7ca8663233604f435a86d70b1e0b0481480d7201646f201bc0210e3e3e5400982be802b00840068001068a005419483390026006c29380670e3e3ebc97992711c79006e0b980cc802b0084194833900021c7c0068f9500260d149d6801b00b214641dc8255002a06a4086803c803727b4010831900260d140358863100a43cc00d828d1679006e010800d00020d1418c806b10c620144f690f300360e747ab871f1f2a004c5fb886b0f0e2f8465d891680371c7c7ca802100262fdc4f6806b10c620647c28be0801b00840098001068a01ac431883100661bf4006801b051a00e401b804100ae077402d8319067201841dc807923d6018a03ccbdb23be1ef2031d19113da0084009834500d6218c40290f311ba1f5c47081ec80c30004331802100260d140358863100a20c401985bb0dae15dc3b38d49028e2ff40f6405b8b2618149c08c91212a004c0c58e1d0996049202bc66300721862020d40f0073446c1d7823a803700040108013068a00dc146801a806f051ca36401b800203a41a280010cc600841ab800d0036006406b871f00721be42c986fd0c0a00dc0338c5905160ab4030816502ae1f9404b93ff097a0e5201bc66306ae006c00c80d70df23164a0b80790aa60a2a00dc71f0cc6019419c944518b2505c10a8079012e0b6c59b8090801b000438f802100260d14035886d0f2e218c40286f70b0e1b640a6804100360034008828d018a019427e8443288a505c360824500b6175459e88dd26fe0bba00dc001068a1bdc2c3871f0db20534121828d003600042c380210cc600dc00986f70e3e1b640a680411f7100de28f83b72af1006e38f83450dee161c36c80010cc61bf4655801b18d250a401b8ca480371c7c00086630dfa32ac01083450dee161c36c814d0082151c00986c113da1c6c0198e1d0996006c237937f11c22f9c05d404187ee392a01ec5190e3e11049ba8c990b7e0a744f290150d9e021ca0c828a802b076c3ca400f89ea27b2000c1d70002256c4ce957d144e01ac4348761002a4ce40074015944e01ac436879710d21d844ad80b90aa2000403d83c700420dc4abe899d011200d49db82ef045a050c0078f89080202743ae841c801f284c000c001002a154405c895a80030104064800f0002472c04580890db600f436093110d1d00f602b865b008203241a28089007a10144f6809b14c9015e02080c9001e00048e5808b0112015a020c0c900020d1404588310112018c01980411389018e05c864d0066196c7ca840513da018c653809b13a1018e05c8319222a025443c400183f602e400786250002022c04480c90172015e2c986db00fd) (ReplayFast.packedGroup 6 0x3352023c0472545013600092f303460f540ef81d9039614840a08c732b4900ee01d8f2d00ba3cca01dc01d0069009600e8d7729ba00d46e6401180021c2c0388019000a1c8c43d85f718060094019843d0e1e0074015803b002204bc0ec92b325e61e9c028401180021c2c03880190e4621ec2fb8c03006610f4387801119a2120ca7983690396021ca3681e70045004600e873b00220da201dc019241203340169044802f1ce40268019002e013c22f839a802f000439c804d0e2a1b442928077002e147414880190dde098403881af0076502c036407780021ce40268103009a1cec39c86b9035e3f840008739009a1c5437780190e761abc20894ae809b01341c880010e161ce4026832f00321cd403b91a5010a3cc203bc0010a465134292804d0c06115c00b93b90522098438587350a3a062c39c832f00320a3c06180cb1e622e14042867b1a7a4e3415382d4802f117c00084610e721cec00c80770e2a1bbc00b80070735005e81f801680ef0064038800108c2408c1d387350e720064197807728a602041b7831300eb01d400040778002180c2308739065e1cd400c829124d219c41b7831300eb1c2c36c404f80021c543778016809b0064038404980921954027804d0dae0bfa039c7590d3501b60c5839480d7262464f8184808f232c9c6402782a64e3200cc0190001008e9fc938d0551006625d803f0de20a4400c801300d610c403680c90196030c0398c710c66008c130804725a21ce436c8357058216440d08683297a0e449dc818b14264dfc01391bd035604cc16a40278f960dfc01340478522062c31986f1071207a4509937f0d061afa00cc073097600fc378843100320c1c02387da803312ec148803f00e61bc4667808f0186032c064806d08624b44811873b0e7252f4303887b1f9e0064008c549002101ce218835f06c60d9403992d10e721cd47e794bc80e700fc37883650862030c065829125760b5c9d38d6680db1a7c3788291007e10c406580c300d6048a023c08520be300a00cc5e7003100fe1478000807b00fc06a803d008e0132033c66300ce031405f929925dd003e01b8041006648a4007406b8e3e48a4047406591c6014c3864063800a2802030c0e515c5017e0ae8a12806300c4a41404f830e0124027405d86ee26c202dc3831361016625589b080af106c4d840538bd626c2028c4d30a51013e27c89ec809b13ec4f64049877227b2023c3bb13d9010629d89ec807f04244f6403d887e27b201cc51b13d900de28a89ec806710e44f640298ca603aa012c30b009100862c08162803f1774036401b864226c200bc3b11361005620a89b08023104435a400180022852006c52b02f1002e21989ec8013212c0e589f0800700bc0d94001872e002410983450002002403588630016000c0eb8129001a201425690c113da01d457b4003851a1c74005800300d6218c00486db01460044155881b0d1d004600580330012479c595400d80d6218c4028831006606e2005c009174200340088001001627b41638074801700340088015052a01ac4318843103220c4019800103de005c602857b194e0e8407b80250636071c00582a9085e4b4a00bc00d002200540358863106200cc85e8c04802b03ec000401180220a348318b3c802300340629385000600240b3806b10c6210c418886500661b6ca91868f13da00448b18c05194e0f3c5728203038e178c150859c80230034000859300d6218c00193850c6a2fdc01480c50042195c00885b5017e037c16087d506aa4bca008c00d00d61b6c432952313da2ffc3908001018a02fc2ce814d109d003600481288007008400080090252075c0358863100a219401986db018a02fc00186c1001a01d4205801105f240249278449089e10942c98ba9032a2bdc37c82ab03d2536c335401180120004094803303ae000c360800d00ea102c0358863167a2fdc58182ab0c6a2e82006c001001200cc0eb800300d6218c402883113da00340dc89d6801b01ac4318805249e43045d04007a22e0c9a001c1290cba328c342874507d6003416285f900223a1400184d52a2641e4003401181c6290c1e19007002e04d489f400da112448c0bf4009800200840048011002e004c257859480130d1400680210026000403588631086201441880330cc6164c00a863f0af6329c18c862328da006c89e8065003202dc0598009003e2ff44f68037038e44bc85791c3278e000c2f18d63031e430201bc0b30cc644f4146827700e6550c338823100064f1c6b1836e803f02cc331863f0af6188c009946d227a0a342c9839d15ca071c13b80732a8619c41189309278e358c9c04009868a0004019806b10c620c400a88430c7e15ec65383190c460084009946d001a198c00d913d00ca006405b800900be0a3437e801f073a0fa457281c704ee094c7ef94cb080a4e7424c86ad0a8a2ba200fc87917fa1b04237807680370d14019806b10c620c465383191086000400d812f038e470c5728667073a260410d401b8dfa0d14019806b10c620c414680010c7e1c6436d80210026210c653831900361b04347857b0c4620143a594cb13da007ca74844c803f0d14019806b10c620c414688430c7e00042bd8ca70632188c0108013088d006e14686630a3e35a41f7826b00b900561a2800d0042004c000806b10c6))) (q (ReplayFast.packedGroup 6 0x283c38d8cef007a062a004c0270dba267400189f902ea00fc4ba83c70a16192c1bc898d291a05840059575001a00244ad81cb0f6e227c0c593b90096380c13a8dee801b009c000800b2aea267400189f90a1600fc4ba86dd02ea192c1bc898d0e464f9c5098419001a03244eb84a7064a15843c88826801b009c4ce800313f2142c01f897502ea0de44c6806b113d002e013899d000627e4285803f12ea1b740ba864b06f226341e38b6f0002009c4ce800313f205d44ad82b100161cfc509803504c2106487187e91a7618d2005c027000226744ad82b1000627e4285803f12ea1b740ba864b06f226340b0801119a2284c01a82610832438c42b87e90fde176c31a878704de32f463f855f08ca278a001c001006627140018a01001a1c6c36186c52aea00dc00589d7001e1e0400d8a091426177411b400f801a00440d9400b801a06cc008800d0e36002caba81b3004e00fc666948d07a900360138033138a000c500864b0dba2674006803f003e003c4eb8019008601c43ab80c9113e05b43db82b92a624a2a00dc0010ca2033a007c001001a007c019803f0006280402289c5088a0c94007801b092a1e044f18a0902b647fa00fc001004e1d044ce9107056214842c6895a801f003c0018033060e3a02007c001004e00fc4ba8033008a000c4eb8a01138a0c9400d878114121bac2bc850f001e52540b08efb1cd2034413a827313c63d0431c859f19ae10a4020856c801f009c16b800e8037009c008801d00b20d24007d28b1e8100360008027000628040228033138a00fc006801b03fe004400e80192516275c1a480591e8100360008027141e00cc4e280031402192c36e8781141200344eb8043019200c48838a13004a007a006c001007e25d43c08a090dd600cc0018a01141e15ec02289c50a1e0c9400789e3084e1254068951b12be038440185db1426203c006846c801f00043c091ff0c66003c2ed80250d31000e0008027008a1d0400280af1412000c0f5815f13ae278c02380290d0641ec01684950075011e00087410e3606ccaba8037023d00a60138001000607ac4eb815f13c6109c01989c50a1e02b436680051426191c4ce80210ca60c640168d15092a55bc6a34003800200cc4e2800514261d0402280af1412051402f800313ae006428e89e30dd200a438f952a808700cc14240299426283c83d857d00e5000e01380010e8201140578a09000a017c5098033138a05144ce86df0a1e000c507957520f615f440386690085000e00080270066271402a850f0dbe1d0402280af1412001402f8a13028a191c4ce871f008e0e741ee877d10aa3e244ad8d4f000600a423786ca808f00042c086530e8202bc0028ca105fe0552022c001097e0562021c95b033600dc854403b806a098479c4033804e000428f8741133a00fc009803313ae2ee43c0905700761b7c50081690086413c022898d03660b5c94582ab05c61edc68a93588087009c504899d0cb6198c32a8a1312b600943f640338002009c00989d7007e147c3a08059207e07fc008801d097e4a2c2708f970066196c9a980351e4d00ce0008027007e004494581ff097e007401940138002006400981fe8077000431d851f1772033c1658a00806700043a0884705c632fa015c0010c9a18fc322895b141e00ac50940318002009c26285690c06005c5188bab22ad00b600086610e8201c426383ca80571c7c9f340278522000200ec01d00220b5a012d07b1411008ea2889e2802300440008071004a11d43918e4d0de221ec00e802b25e651a469e82a50cf60da2008c00100e21c8c0128e4d0de221ec0088023004e4b842e786b2804f0004011801100e2007400c946d0de21c8c01680251c9a1c4443d802b0ec6009c000801d00561d8c0388723004a393438880110ca218ac35740278b224b8c2e782090d5d008e000801100e247fc00e937f0de21c8c00c802d1d860094726802310f640fc01580270b0e00c43b192f904c2507c4cf8ead1b3a016c7534031800201c439180251c9a007400891ff0de221ec01385cf00d900b600080710e46009472686f110f600448ff801d000a15fc522802786d24284338806c804b0004011872300e21bc443d801123fe006481f802b003a05847cf80250ec64be404b867104c207649798cd506d24ed40498ec307e20e14032803a804b000400881030e6e01c43788f9f00461c8c43d903f005600740b08a1300860e14349805300c242847398a0080470004008807123fe007401587a50256062a008c0010e260074015816100020074015948d0e4640fc038870f0e16006443d8011004a181c2aa8c0300464bcc96392ed07aa03fc0ef81cb0a4205046398026804700cc3918d0d00320074015946d019a008c027938b0062020ca1881e6804b0004008872300e21c2c43d80190e1e40fc00e802b291a17cc2e08ec31d9e01d402680cd005a013c9648025012e07f4934856b03164dfc01dc99f01cd0096012801d00561e94008903f004f098401a8042804b000439180710b823b3c387807500660074015948d0e1621ec008804d003251b40238261009e449c066802d00461c6c21285f31d8640fc0778027004a1cec27f8a99073a139c40b804303ea284c4f881d0804b007413092c9207e1c8c39e83e30ade189c012803b29ba35e46fc404f877e) (q (ReplayFast.packedGroup 4 0xe842ed8d3704de278a004c0270002267400189f9000e13fc01f89750a4a275c36f817506f2263400880390852129c38d8527138a1ce4034882d004629245004007804e00044ce800313f205d40048a01000a284c003895b0562438c32487e90fde1e1c00780c913ae1b0436f84a700de03f463f8319141e008402b400f8002009c4ce800313f205d40048a01000a284c003895b21c61fa432482b104c200d444f818b0a1a33b442440078002009c0048a01000a284c01f8975000627e44ce82dd0016227c0c58007131a003412386470c7a03bc07a89c50092283a003c02700020b743308005007e00bc827816101e20094388800700c10036013800313f2227c286818b133a05d401f8975131a0b5c9458cf306f1002e0008027007e000c4fc811b06123b444e2814f002a004400e871325163d2a004c027133a000c4fc8175007e25d436e8009138a004c360800b001a00ac1bc8067131900360138001001600244e28663000627e400989d7094e1b044ce8175007e25d444f9107031601f44f1800d001e284c319877f074a332a007c0270dba05d401f86450f6e01ac945400d80021c5c67d87111f5d002e0008027000600244e280130d821b744ce89f902ea00fc4ba895b056219341bc898d0e46475c509803504c2438c3f480fd2856) (ReplayFast.packedGroup 3 0x3800113ae1b7c001400180020dec00b4003804e00040048005001a0044001818b113e26744fc8175007e25d4253807d13c601ac2608cfa800b009c0008009113e001c01f800313f20014500864b0c8a193431f89c51426256c5078013030e045400540058002002444f8007000627e40028a130c8e18f432489c5141e256c0098187024e002e07689d6801300040038527138a0024323864b00c6284a004c0270002001c01c852513ae10a400189f9094e1b7c29389c509fe1ce44ce8175007e25d41bc898d00220024158895b001608d45008a0f152a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40511 : (runProg 6 (evenMask 217) (s40511,get4 s40511 0) p40511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h89 h90 h94 h99 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s40511 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1089,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),Z1089,Z1089⟩,⟨(R u7 Z1987 7),Z5783,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2706,Z6915,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1374 92),Z5299,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u99 Z2224 99),Z5980,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2864,Z7375,Z2864,Z2864⟩⟩,⟨⟨Z628,Z5009,Z628,Z628⟩,⟨(R Z1656 u94 94),Z5549,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2351 62),Z6344,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7625 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z799,(R (R Z5108 u20 20) u84 84),Z799,Z799⟩,⟨Z1836,(R (R Z5686 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u121 Z2538 121),Z6748,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3390,Z7849,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5225,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R (R Z5813 u63 63) u127 127),Z2054,Z2054⟩,⟨Z2741,Z7003,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),Z4923,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1472,Z5428,Z1472,Z1472⟩,⟨(R u12 Z2252 12),(R Z6048 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2905,Z7458,Z2905,Z2905⟩⟩,⟨⟨Z655,Z5032,Z655,Z655⟩,⟨Z1724,(R (R Z5583 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u126 Z2390 126),Z6440,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7687,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5128 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5716 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2585,(R Z6788 u104 104),Z2585,Z2585⟩,Z3458⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3801,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R (R Z5837 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z2780 62),Z7191,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4965 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R Z1577 u63 63),(R (R Z5480 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2276,Z6200,Z2276,Z2276⟩,⟨(R u57 Z2941 57),Z7488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5059 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5624 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2432,Z6524,Z2432,Z2432⟩,⟨(R u126 Z3302 126),Z7772,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5145 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1921 u69 69),Z5740,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u99 Z2642 99),(R Z6824 u104 104),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3522⟩⟩,⟨⟨⟨Z290,Z3858,Z290,Z290⟩,⟨(R Z1230 u84 84),Z5274,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2183 u122 122),Z5869,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z2816 126),Z7262,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4983,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨Z2313,Z6284,Z2313,Z2313⟩,⟨Z3018,(R Z7544 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5090 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1803 99),Z5653,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2480 u64 64),(R Z6675 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3335,(R Z7811 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1064,(R (R Z5163 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1950,(R (R Z5760 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2669,(R Z6874 u104 104),Z2669,Z2669⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),Z1106,Z1106⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5787 u63 63) u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2716 u84 84),(R Z6953 u82 82),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4908 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1384,(R (R Z5306 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u99 Z2233 99),Z6000,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2876 u127 127),(R Z7408 u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z635,Z5013,Z635,Z635⟩,⟨(R u65 Z1692 65),(R (R Z5558 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),(R Z6360 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u92 Z3104 92),Z7634,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5112 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 Z1847 99),(R (R Z5701 u63 63) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u121 Z2547 121),(R Z6759 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1146 7),Z5231,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2757,(R Z7011 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z366 71),Z4929,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1498 u89 89) u94 94),(R (R Z5442 u63 63) u127 127),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2256,Z6068,Z2256,Z2256⟩,⟨Z2913,Z7464,Z2913,Z2913⟩⟩,⟨⟨(R Z678 u10 10),Z5036,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1739,Z5601,Z1739,Z1739⟩,⟨Z2396,Z6460,Z2396,Z2396⟩,⟨(R u62 Z3191 62),Z7703,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5133 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1894 u5 5),(R (R Z5724 u63 63) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2598,Z6792,Z2598,Z2598⟩,Z3473⟩⟩,⟨⟨⟨Z259,Z3823,Z259,Z259⟩,⟨(R Z1203 u20 20),Z5260,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2159 u10 10),(R (R Z5849 u63 63) u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z2787 62),Z7201,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4970,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨(R Z2290 u76 76),Z6224,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u57 Z2947 57),(R Z7510 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5063 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z5632,Z1759,Z1759⟩,⟨(R Z2450 u127 127),(R Z6584 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨(R u126 Z3306 126),(R Z7782 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1032,(R (R Z5149 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1925,Z5744,Z1925,Z1925⟩,⟨Z2646,Z6831,Z2646,Z2646⟩,Z3534⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3862,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1234 u84 84),Z5283,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2208,Z5874,Z2208,Z2208⟩,⟨Z2826,Z7268,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z564 12),Z4989,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5516,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2325,Z6300,Z2325,Z2325⟩,⟨(R u57 Z3032 57),(R Z7562 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z758,(R (R Z5095 u20 20) u84 84),Z758,Z758⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5658,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2499,Z6692,Z2499,Z2499⟩,⟨Z3357,Z7815,Z3357,Z3357⟩⟩,⟨⟨(R Z1073 u69 69),(R (R Z5169 u20 20) u84 84),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1959,Z5766,Z1959,Z1959⟩,⟨Z2677,Z6880,Z2677,Z2677⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5190 u20 20) u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5796,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2722,Z6978,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4913 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5311 u63 63) u127 127),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2244,Z6020,Z2244,Z2244⟩,⟨Z2884,Z7435,Z2884,Z2884⟩⟩,⟨⟨Z644,Z5017,Z644,Z644⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5564,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u62 Z2367 62),(R Z6392 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u92 Z3116 92),Z7652,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z811,(R (R Z5117 u20 20) u84 84),Z811,Z811⟩,⟨(R u99 Z1854 99),(R (R Z5707 u63 63) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2556,Z6764,Z2556,Z2556⟩,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3776,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1161 71),Z5236,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R (R Z5822 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2766,Z7026,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z398 1),Z4933,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5463 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2260 12),Z6100,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2926,Z7475,Z2926,Z2926⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5041 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1744,Z5610,Z1744,Z1744⟩,⟨Z2405,Z6484,Z2405,Z2405⟩,⟨(R u126 Z3195 126),Z7719,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1899,Z5729,Z1899,Z1899⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6798 u82 82),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3495⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3829,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1210,Z5265,Z1210,Z1210⟩,⟨Z2164,Z5858,Z2164,Z2164⟩,⟨(R u126 Z2800 126),(R Z7211 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4974,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1590,Z5499,Z1590,Z1590⟩,⟨(R Z2294 u76 76),(R Z6240 u82 82),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u121 Z2956 121),(R Z7518 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5067 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R (R Z5637 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2454,Z6596,Z2454,Z2454⟩,⟨Z3320,Z7791,Z3320,Z3320⟩⟩,⟨⟨(R Z1049 u5 5),(R (R Z5153 u20 20) u84 84),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1930,(R (R Z5749 u63 63) u127 127),Z1930,Z1930⟩,⟨(R u99 Z2655 99),Z6852,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3550⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨(R Z2214 u35 35),Z5910,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z2849 u63 63),(R Z7285 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z603,(R (R Z5001 u63 63) u127 127),Z603,Z603⟩,⟨(R u92 Z1637 92),(R (R Z5520 u63 63) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2336,Z6308,Z2336,Z2336⟩,⟨(R u121 Z3047 121),Z7572,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z774,(R (R Z5099 u20 20) u84 84),Z774,Z774⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨(R Z2504 u104 104),(R Z6717 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3376,Z7838,Z3376,Z3376⟩⟩,⟨⟨Z1077,(R (R Z5173 u20 20) u84 84),Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z5770,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2693,(R Z6903 u82 82),Z2693,Z2693⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3735,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2044,(R (R Z5806 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2732,(R Z6987 u104 104),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4917 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1459,Z5420,Z1459,Z1459⟩,⟨Z2248,Z6040,Z2248,Z2248⟩,⟨Z2897,Z7442,Z2897,Z2897⟩⟩,⟨⟨(R Z650 u69 69),Z5027,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1712,(R (R Z5576 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2382 126),Z6416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7677,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5123 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1864,Z5712,Z1864,Z1864⟩,⟨Z2576,Z6782,Z2576,Z2576⟩,Z3451⟩⟩,⟨⟨⟨Z180,Z3783,Z180,Z180⟩,⟨(R u71 Z1169 71),Z5242,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5832,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2771,Z7032,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z424 65),Z4952,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2270,Z6184,Z2270,Z2270⟩,⟨(R Z2930 u104 104),Z7483,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z5053 u63 63) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1751,Z5614,Z1751,Z1751⟩,⟨(R Z2427 u63 63),Z6512,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R u126 Z3202 126),Z7729,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z956,(R (R Z5141 u20 20) u84 84),Z956,Z956⟩,⟨Z1905,Z5734,Z1905,Z1905⟩,⟨Z2626,(R Z6813 u104 104),Z2626,Z2626⟩,Z3503⟩⟩,⟨⟨⟨Z286,Z3833,Z286,Z286⟩,⟨Z1223,Z5269,Z1223,Z1223⟩,⟨(R u74 Z2171 74),Z5863,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z2809 126),Z7239,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z538,(R (R Z4978 u63 63) u127 127),Z538,Z538⟩,⟨(R Z1602 u127 127),(R (R Z5507 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2304,Z6260,Z2304,Z2304⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u122 122),(R Z7535 u82 82),(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5071 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1794 99),Z5648,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2472,Z6660,Z2472,Z2472⟩,⟨Z3325,Z7806,Z3325,Z3325⟩⟩,⟨⟨Z1054,(R (R Z5157 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1936,Z5755,Z1936,Z1936⟩,⟨Z2661,Z6859,Z2661,Z2661⟩,Z3595⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨(R u99 Z2220 99),Z5964,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2855,Z7292,Z2855,Z2855⟩⟩,⟨⟨(R Z620 u5 5),Z5005,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u92 Z1649 92),Z5542,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2345,(R Z6332 u104 104),Z2345,Z2345⟩,⟨(R u121 Z3060 121),(R Z7607 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z787,(R (R Z5104 u20 20) u84 84),Z787,Z787⟩,⟨Z1832,Z5678,Z1832,Z1832⟩,⟨(R u57 Z2509 57),Z6725,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3384,(R Z7845 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z1081,(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),Z1081,Z1081⟩,⟨(R Z1976 u104 104),Z5777,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2698,Z6909,Z2698,Z2698⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,(R (R Z5183 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1992 7),Z5784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2709,Z6933,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4904 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1375 92),Z5300,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u99 Z2226 99),Z5984,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z2872 u127 127),(R Z7383 u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨Z1659,(R (R Z5550 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u62 Z2354 62),Z6348,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7628,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z800,(R (R Z5109 u20 20) u84 84),Z800,Z800⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3424,Z7851,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3755,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z5814,Z2055,Z2055⟩,⟨Z2744,(R Z7004 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z362 71),Z4924,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,(R (R Z5430 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z2908,Z7459,Z2908,Z2908⟩⟩,⟨⟨Z661,Z5033,Z661,Z661⟩,⟨Z1726,(R (R Z5585 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z6444,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7697,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R (R Z5129 u20 20) u84 84),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1885,Z5717,Z1885,Z1885⟩,⟨Z2587,Z6789,Z2587,Z2587⟩,Z3469⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3803,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1177,Z5254,Z1177,Z1177⟩,⟨Z2131,Z5840,Z2131,Z2131⟩,⟨(R u62 Z2781 62),Z7193,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4966,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1578 u63 63),Z5482,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2279,Z6212,Z2279,Z2279⟩,⟨(R u57 Z2942 57),(R Z7503 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5060 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z5625,Z1756,Z1756⟩,⟨Z2438,Z6532,Z2438,Z2438⟩,⟨(R u126 Z3303 126),Z7773,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5146 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1922 u69 69),Z5741,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2643,Z6825,Z2643,Z2643⟩,Z3524⟩⟩,⟨⟨⟨Z291,Z3859,Z291,Z291⟩,⟨(R Z1231 u84 84),Z5275,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2189,(R (R Z5870 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u126 Z2818 126),Z7263,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4985,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1608,Z5512,Z1608,Z1608⟩,⟨Z2316,Z6288,Z2316,Z2316⟩,⟨(R u57 Z3020 57),(R (R Z7557 u82 82) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5091 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1805 99),Z5654,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2487,(R Z6676 u104 104),Z2487,Z2487⟩,⟨Z3337,Z7812,Z3337,Z3337⟩⟩,⟨⟨Z1067,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),Z1067,Z1067⟩,⟨Z1955,Z5761,Z1955,Z1955⟩,⟨Z2671,(R Z6876 u104 104),Z2671,Z2671⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3713,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1112,(R (R Z5187 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2018 71),(R (R Z5788 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2717 u84 84),(R Z6955 u82 82),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z334,(R (R Z4910 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1393 u89 89),Z5307,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2238,Z6008,Z2238,Z2238⟩,⟨(R Z2877 u127 127),(R Z7409 u82 82),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z637,Z5014,Z637,Z637⟩,⟨(R u65 Z1694 65),Z5559,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),(R Z6368 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u92 Z3106 92),Z7635,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5113 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1848 99),Z5703,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2548 121),Z6760,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),Z5232,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),Z5819,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2758,Z7012,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z368 71),Z4930,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1504 62),(R (R Z5453 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2257 12),Z6080,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2917,Z7465,Z2917,Z2917⟩⟩,⟨⟨(R u74 Z679 74),Z5038,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1740,(R (R Z5607 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2401,Z6472,Z2401,Z2401⟩,⟨(R u62 Z3192 62),(R Z7707 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5134 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1895 u5 5),Z5725,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R Z2607 u122 122),(R Z6794 u82 82),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3488⟩⟩,⟨⟨⟨Z267,Z3824,Z267,Z267⟩,⟨(R Z1205 u20 20),Z5261,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2160 u10 10),(R (R Z5851 u63 63) u127 127),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u62 Z2789 62),(R Z7203 u82 82),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4971,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1582,Z5492,Z1582,Z1582⟩,⟨(R Z2291 u76 76),Z6228,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u57 Z2948 57),(R Z7513 u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5064 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z5634,Z1760,Z1760⟩,⟨(R Z2451 u127 127),Z6588,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z3315 u127 127),(R Z7787 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z1044 u5 5),(R (R Z5150 u20 20) u84 84),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1927,(R (R Z5746 u63 63) u127 127),Z1927,Z1927⟩,⟨(R u99 Z2647 99),(R Z6834 u104 104),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3545⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3863,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5284 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u35 35),Z5886,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2828,Z7270,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R Z4990 u63 63) u127 127),(R (R u12 (R Z569 u10 10) 12) u28 28),(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5517,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2328,Z6304,Z2328,Z2328⟩,⟨(R u57 Z3033 57),(R Z7563 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5096 u20 20) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5661,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2501 u104 104),Z6704,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3372,Z7817,Z3372,Z3372⟩⟩,⟨⟨(R Z1074 u69 69),(R (R Z5170 u20 20) u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1960,(R (R Z5767 u63 63) u127 127),Z1960,Z1960⟩,⟨Z2678,Z6881,Z2678,Z2678⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z5799,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2723,Z6980,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4914 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R Z5312 u63 63) u127 127),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2245,Z6024,Z2245,Z2245⟩,⟨Z2885,(R Z7439 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R Z646 u69 69),Z5018,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5565 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u62 Z2368 62),(R Z6400 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u92 Z3117 92),Z7654,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5119 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1858,Z5709,Z1858,Z1858⟩,⟨Z2560,(R Z6774 u104 104),Z2560,Z2560⟩,Z3445⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R u71 Z1163 71),Z5237,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),Z5826,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2767,(R Z7027 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4934,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u62 Z1516 62),Z5467,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2261 12),Z6172,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2927 u104 104),(R Z7479 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u74 Z685 74),(R (R Z5046 u63 63) u127 127),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1746,Z5611,Z1746,Z1746⟩,⟨Z2423,Z6488,Z2423,Z2423⟩,⟨(R u126 Z3197 126),(R Z7723 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z5138 u20 20) u84 84),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z6802 u82 82),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3498⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3830,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨(R u74 Z2166 74),(R (R Z5859 u63 63) u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u126 Z2803 126),(R Z7213 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z519 u3 3),Z4975,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1591,Z5501,Z1591,Z1591⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨(R u121 Z2958 121),(R Z7520 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5068 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,Z5640,Z1764,Z1764⟩,⟨Z2459,Z6600,Z2459,Z2459⟩,⟨Z3321,Z7792,Z3321,Z3321⟩⟩,⟨⟨Z1050,(R (R Z5154 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1931,(R (R Z5751 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u99 Z2656 99),Z6854,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3873,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨Z2216,Z5930,Z2216,Z2216⟩,⟨(R Z2850 u63 63),Z7287,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z606,Z5002,Z606,Z606⟩,⟨(R u92 Z1638 92),(R (R Z5531 u63 63) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2339,Z6313,Z2339,Z2339⟩,⟨(R u121 Z3048 121),Z7597,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5100 u20 20) u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨(R Z2505 u104 104),Z6719,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3378,Z7841,Z3378,Z3378⟩⟩,⟨⟨Z1078,(R (R Z5174 u20 20) u84 84),Z1078,Z1078⟩,⟨(R Z1973 u104 104),Z5771,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2694,Z6905,Z2694,Z2694⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u7 Z1132 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨Z2735,Z6988,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4918 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z5423,Z1461,Z1461⟩,⟨(R u12 Z2249 12),Z6041,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2899 u64 64),Z7443,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5028 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1718,(R (R Z5580 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7680 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5125 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1870 u104 104),Z5713,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2579,Z6784,Z2579,Z2579⟩,Z3452⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3784,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5243,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5833,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2772,Z7173,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z428 65),Z4953,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z5476,Z1554,Z1554⟩,⟨Z2271,Z6188,Z2271,Z2271⟩,⟨(R u57 Z2938 57),Z7484,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5055 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1752,Z5615,Z1752,Z1752⟩,⟨Z2428,(R Z6515 u104 104),Z2428,Z2428⟩,⟨(R u126 Z3207 126),Z7731,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z958,(R (R Z5142 u20 20) u84 84),Z958,Z958⟩,⟨Z1914,Z5735,Z1914,Z1914⟩,⟨Z2631,Z6814,Z2631,Z2631⟩,Z3505⟩⟩,⟨⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1224,Z5270,Z1224,Z1224⟩,⟨(R u74 Z2175 74),(R (R Z5865 u63 63) u127 127),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z2812 126),Z7244,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4980,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1603 u127 127),(R (R Z5508 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2306,Z6272,Z2306,Z2306⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7536 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1796 99),(R (R Z5649 u63 63) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3326,(R Z7808 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1056,(R (R Z5158 u20 20) u84 84),Z1056,Z1056⟩,⟨Z1937,Z5756,Z1937,Z1937⟩,⟨Z2666,Z6861,Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3877,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1364 u28 28),Z5295,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2221,Z5968,Z2221,Z2221⟩,⟨Z2857,Z7298,Z2857,Z2857⟩⟩,⟨⟨(R Z621 u5 5),Z5006,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u92 Z1650 92),Z5543,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2346,Z6335,Z2346,Z2346⟩,⟨(R Z3069 u127 127),Z7608,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z788,(R (R Z5105 u20 20) u84 84),Z788,Z788⟩,⟨Z1833,(R (R Z5679 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u57 Z2512 57),(R Z6726 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3385,(R Z7846 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z1082,(R (R Z5178 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,(R (R Z5778 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2700,Z6911,Z2700,Z2700⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1100,(R (R Z5184 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1993 7),(R (R Z5785 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2714 u84 84),Z6942,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4906 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1376 92),Z5301,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u99 Z2230 99),Z5988,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2873 u127 127),Z7393,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z631,(R (R Z5011 u63 63) u127 127),Z631,Z631⟩,⟨(R u1 Z1666 1),Z5551,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2356 62),(R Z6352 u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7629,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z804,(R (R Z5110 u20 20) u84 84),Z804,Z804⟩,⟨Z1838,(R (R Z5692 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z5229,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R (R Z5815 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2752,Z7005,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z363 71),Z4926,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5431,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2254,Z6056,Z2254,Z2254⟩,⟨Z2909,Z7460,Z2909,Z2909⟩⟩,⟨⟨(R Z673 u10 10),Z5034,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1729,(R (R Z5586 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2393 126),Z6448,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u62 Z3181 62),(R Z7700 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z883,(R (R Z5131 u20 20) u84 84),Z883,Z883⟩,⟨Z1888,Z5718,Z1888,Z1888⟩,⟨Z2589,Z6790,Z2589,Z2589⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3805,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,(R (R Z5257 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2136,(R (R Z5842 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u62 Z2783 62),Z7194,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4968,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1579 u63 63),Z5483,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2282,(R Z6216 u104 104),Z2282,Z2282⟩,⟨(R u57 Z2943 57),(R Z7506 u82 82),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5061 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z5630,Z1757,Z1757⟩,⟨Z2440,Z6572,Z2440,Z2440⟩,⟨(R u126 Z3304 126),Z7774,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1923 u69 69),(R (R Z5742 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2644,Z6827,Z2644,Z2644⟩,Z3527⟩⟩,⟨⟨⟨Z292,Z3860,Z292,Z292⟩,⟨Z1232,(R (R Z5276 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2196,(R (R Z5871 u63 63) u127 127),Z2196,Z2196⟩,⟨Z2821,Z7266,Z2821,Z2821⟩⟩,⟨⟨(R u12 Z553 12),Z4987,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1609,Z5513,Z1609,Z1609⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,⟨(R u57 Z3021 57),(R (R Z7559 u82 82) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5092 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1808 99),Z5655,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2490,(R Z6680 u104 104),Z2490,Z2490⟩,⟨Z3351,Z7813,Z3351,Z3351⟩⟩,⟨⟨(R Z1070 u69 69),(R (R Z5165 u20 20) u84 84),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1956,Z5764,Z1956,Z1956⟩,⟨Z2672,Z6878,Z2672,Z2672⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z5188 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z5794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2718 u84 84),(R Z6957 u82 82),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4911 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5308,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2242,(R Z6012 u104 104),Z2242,Z2242⟩,⟨Z2878,Z7419,Z2878,Z2878⟩⟩,⟨⟨Z638,Z5015,Z638,Z638⟩,⟨(R u65 Z1695 65),Z5560,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2364 62),(R Z6380 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u92 Z3107 92),Z7639,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 Z1852 99),(R (R Z5704 u63 63) u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u121 Z2550 121),Z6762,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3439⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3763,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1149 7),Z5233,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5820,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2761,Z7014,Z2761,Z2761⟩⟩,⟨⟨(R Z386 u104 104),Z4931,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 Z1509 62),Z5456,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2258 12),(R Z6084 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2922,Z7466,Z2922,Z2922⟩⟩,⟨⟨Z680,Z5039,Z680,Z680⟩,⟨Z1741,Z5608,Z1741,Z1741⟩,⟨Z2402,(R Z6476 u104 104),Z2402,Z2402⟩,⟨(R u62 Z3193 62),Z7708,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z917,(R (R Z5135 u20 20) u84 84),Z917,Z917⟩,⟨(R Z1897 u5 5),Z5726,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z6795 u82 82),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3489⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3826,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1206,Z5262,Z1206,Z1206⟩,⟨(R Z2161 u10 10),(R (R Z5852 u63 63) u127 127),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z2790 62),(R Z7204 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4972,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1584,(R (R Z5493 u63 63) u127 127),Z1584,Z1584⟩,⟨(R Z2292 u76 76),Z6232,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u121 Z2954 121),(R Z7514 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5065 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z5635,Z1761,Z1761⟩,⟨(R Z2452 u127 127),Z6589,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3318,(R Z7788 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z1046 u5 5),(R (R Z5151 u20 20) u84 84),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1928,Z5747,Z1928,Z1928⟩,⟨(R u99 Z2649 99),Z6835,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3546⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨Z2212,Z5890,Z2212,Z2212⟩,⟨Z2829,(R Z7278 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R (R u12 (R Z572 u10 10) 12) u28 28),Z4991,(R (R u12 (R Z572 u10 10) 12) u28 28),(R (R u12 (R Z572 u10 10) 12) u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5518,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2332,Z6305,Z2332,Z2332⟩,⟨(R u57 Z3034 57),(R Z7565 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5097 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5662 u63 63) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2502 u104 104),Z6708,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3373,(R Z7834 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z1075 u69 69),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1968,Z5768,Z1968,Z1968⟩,⟨Z2680,Z6883,Z2680,Z2680⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨Z2729,Z6983,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4915 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,Z5418,Z1447,Z1447⟩,⟨(R u12 Z2246 12),Z6028,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2888,Z7440,Z2888,Z2888⟩⟩,⟨⟨(R Z647 u69 69),Z5019,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2377 126),Z6404,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3118 u122 122),Z7663,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5120 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨Z2563,Z6775,Z2563,Z2563⟩,Z3446⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3780,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1165 71),Z5240,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5827 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2769,(R Z7029 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4935,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 Z1520 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2262 12),Z6176,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2928 u104 104),(R Z7481 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z5050 u63 63) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1749,Z5612,Z1749,Z1749⟩,⟨(R Z2425 u63 63),Z6492,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R u126 Z3198 126),(R Z7725 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z943 u3 3),(R (R Z5139 u20 20) u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1902,(R (R Z5731 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2613,(R Z6804 u82 82),Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨Z273,Z3831,Z273,Z273⟩,⟨Z1217,(R (R Z5267 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2167,(R (R Z5861 u63 63) u127 127),Z2167,Z2167⟩,⟨(R u126 Z2806 126),Z7227,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z531,Z4976,Z531,Z531⟩,⟨Z1600,(R (R Z5502 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2297,Z6248,Z2297,Z2297⟩,⟨(R u121 Z2959 121),(R Z7531 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5069 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1792 99),(R (R Z5642 u63 63) u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2461,Z6608,Z2461,Z2461⟩,⟨Z3322,Z7794,Z3322,Z3322⟩⟩,⟨⟨Z1051,(R (R Z5155 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1933,(R (R Z5752 u63 63) u127 127),Z1933,Z1933⟩,⟨(R u99 Z2658 99),Z6857,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3589⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3874,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R (R Z5291 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u99 Z2217 99),Z5942,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2852,Z7288,Z2852,Z2852⟩⟩,⟨⟨Z609,Z5003,Z609,Z609⟩,⟨(R u92 Z1639 92),Z5534,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2342,Z6316,Z2342,Z2342⟩,⟨(R u121 Z3058 121),Z7601,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1830,(R (R Z5671 u63 63) u127 127),Z1830,Z1830⟩,⟨(R Z2506 u104 104),Z6720,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3380,Z7842,Z3380,Z3380⟩⟩,⟨⟨Z1079,(R (R Z5175 u20 20) u84 84),Z1079,Z1079⟩,⟨(R Z1974 u104 104),Z5772,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2695,Z6906,Z2695,Z2695⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z5222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5810 u63 63) u127 127),Z2052,Z2052⟩,⟨Z2738,Z6990,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4919 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1469,Z5426,Z1469,Z1469⟩,⟨Z2250,Z6043,Z2250,Z2250⟩,⟨(R Z2900 u64 64),(R Z7456 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z652,Z5029,Z652,Z652⟩,⟨Z1720,Z5581,Z1720,Z1720⟩,⟨(R u126 Z2386 126),(R Z6432 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7683,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5714,Z1871,Z1871⟩,⟨Z2581,Z6785,Z2581,Z2581⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3786,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1172 71),Z5244,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R (R Z5834 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2774 62),Z7179,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,Z5478,Z1556,Z1556⟩,⟨Z2273,Z6191,Z2273,Z2273⟩,⟨(R u57 Z2939 57),Z7485,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,(R (R Z5056 u63 63) u127 127),Z705,Z705⟩,⟨Z1753,(R (R Z5616 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2429,(R Z6516 u104 104),Z2429,Z2429⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7732,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z961,(R (R Z5143 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1919 u69 69),(R (R Z5737 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2634 u35 35),Z6816,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3519⟩⟩,⟨⟨⟨Z288,Z3840,Z288,Z288⟩,⟨Z1228,Z5271,Z1228,Z1228⟩,⟨(R u74 Z2177 74),(R (R Z5867 u63 63) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 Z2813 126),Z7246,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4981,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),Z5509,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2308,(R Z6276 u104 104),Z2308,Z2308⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7537 u82 82),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5088 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1797 99),(R (R Z5651 u63 63) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2477 u64 64),Z6668,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3328,(R Z7809 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1058,(R (R Z5160 u20 20) u84 84),Z1058,Z1058⟩,⟨Z1945,Z5758,Z1945,Z1945⟩,⟨Z2667,(R Z6869 u104 104),Z2667,Z2667⟩,Z3598⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1372 92),Z5296,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2222,Z5972,Z2222,Z2222⟩,⟨Z2858,Z7305,Z2858,Z2858⟩⟩,⟨⟨(R Z623 u5 5),Z5007,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u92 Z1651 92),Z5547,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨Z3071,Z7610,Z3071,Z3071⟩⟩,⟨⟨Z794,(R (R Z5106 u20 20) u84 84),Z794,Z794⟩,⟨Z1834,Z5680,Z1834,Z1834⟩,⟨(R u57 Z2518 57),Z6727,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3386,(R Z7847 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z1087,(R (R Z5180 u20 20) u84 84),Z1087,Z1087⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2703,(R Z6912 u104 104),Z2703,Z2703⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R Z5185 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z5786,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2715 u84 84),(R Z6950 u82 82),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4907 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1377 92),(R (R Z5302 u63 63) u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u99 Z2232 99),Z5996,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z2875 u127 127),(R Z7407 u82 82),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z632,Z5012,Z632,Z632⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5557,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u62 Z2358 62),(R Z6356 u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3102,Z7632,Z3102,Z3102⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5111 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1846 99),Z5696,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2544 121),Z6755,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),Z5230,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R (R Z5816 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2755,Z7007,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z365 71),Z4927,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u89 89) u94 94),Z5437,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u12 Z2255 12),Z6060,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2911,(R Z7463 u104 104),Z2911,Z2911⟩⟩,⟨⟨(R Z675 u10 10),(R (R Z5035 u63 63) u127 127),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1734,(R (R Z5597 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u126 Z2394 126),Z6452,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u62 Z3182 62),Z7701,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5132 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1893 u5 5),Z5719,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2592,Z6791,Z2592,Z2592⟩,Z3472⟩⟩,⟨⟨⟨Z247,Z3806,Z247,Z247⟩,⟨Z1197,Z5258,Z1197,Z1197⟩,⟨Z2157,(R (R Z5846 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u62 Z2786 62),Z7200,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u74 Z484 74),Z4969,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1580,(R (R Z5487 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2285,Z6220,Z2285,Z2285⟩,⟨(R u57 Z2945 57),(R Z7508 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5062 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5631 u63 63) u127 127),Z1758,Z1758⟩,⟨(R Z2448 u127 127),Z6580,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨(R u126 Z3305 126),Z7775,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z1023,(R (R Z5148 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1924,Z5743,Z1924,Z1924⟩,⟨(R u99 Z2645 99),Z6828,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3531⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R Z1233 u84 84),Z5278,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2202,(R (R Z5872 u63 63) u127 127),Z2202,Z2202⟩,⟨Z2825,(R Z7267 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z555 12),Z4988,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨Z2320,(R Z6296 u82 82),Z2320,Z2320⟩,⟨(R u57 Z3022 57),(R Z7561 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z754,(R (R Z5093 u20 20) u84 84),Z754,Z754⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5656,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2493,(R Z6688 u104 104),Z2493,Z2493⟩,⟨Z3353,Z7814,Z3353,Z3353⟩⟩,⟨⟨(R Z1072 u69 69),(R (R Z5167 u20 20) u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1957,Z5765,Z1957,Z1957⟩,⟨Z2674,Z6879,Z2674,Z2674⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5795 u63 63) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2719,Z6969,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4912 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5309 u63 63) u127 127),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z2882,Z7421,Z2882,Z2882⟩⟩,⟨⟨Z641,Z5016,Z641,Z641⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5562,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u62 Z2365 62),(R (R Z6384 u82 82) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u92 Z3115 92),Z7641,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5115 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 Z1853 99),(R (R Z5706 u63 63) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2551 121),Z6763,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2102 57),Z5821,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2764,(R Z7022 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z387,Z4932,Z387,Z387⟩,⟨(R u62 Z1510 62),Z5459,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨(R Z2925 u104 104),(R Z7474 u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨Z682,Z5040,Z682,Z682⟩,⟨Z1743,Z5609,Z1743,Z1743⟩,⟨Z2403,Z6480,Z2403,Z2403⟩,⟨(R (R u62 Z3194 62) u64 64),Z7710,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z5136 u20 20) u84 84),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1898,Z5728,Z1898,Z1898⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6797 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3491⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1207 u20 20),Z5264,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2162 u10 10),Z5857,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z2792 62),(R Z7206 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z493,Z4973,Z493,Z493⟩,⟨Z1585,(R (R Z5498 u63 63) u127 127),Z1585,Z1585⟩,⟨(R Z2293 u76 76),Z6236,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u121 Z2955 121),(R Z7516 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5066 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨(R Z2453 u127 127),Z6592,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3319,(R Z7789 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z1047 u5 5),(R (R Z5152 u20 20) u84 84),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1929,Z5748,Z1929,Z1929⟩,⟨(R u99 Z2651 99),Z6837,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3547⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3866,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1352,Z5288,Z1352,Z1352⟩,⟨(R Z2213 u35 35),Z5906,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2837,(R Z7283 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z599,Z4992,Z599,Z599⟩,⟨(R (R Z1632 u28 28) u64 64),Z5519,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2334,Z6307,Z2334,Z2334⟩,⟨(R u121 Z3046 121),(R Z7566 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5098 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5663,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2503,Z6712,Z2503,Z2503⟩,⟨Z3375,(R Z7836 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z1076,(R (R Z5172 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1971 u104 104),Z5769,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2683,Z6902,Z2683,Z2683⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5216,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2042,(R (R Z5801 u63 63) u127 127),Z2042,Z2042⟩,⟨Z2731,Z6984,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4916 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1450,Z5419,Z1450,Z1450⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨Z2890,Z7441,Z2890,Z2890⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5020 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u65 Z1704 65),(R (R Z5571 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2380 126),Z6408,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3124,Z7665,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5121 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1860,Z5711,Z1860,Z1860⟩,⟨Z2572,Z6777,Z2572,Z2572⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3782,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R Z5831 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2770,(R Z7030 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4936 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1521 u26 26),Z5474,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2269,(R Z6180 u82 82),Z2269,Z2269⟩,⟨(R Z2929 u104 104),(R Z7482 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u74 Z691 74),Z5051,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1750,Z5613,Z1750,Z1750⟩,⟨(R Z2426 u63 63),Z6500,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨(R u126 Z3201 126),Z7728,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z954,(R (R Z5140 u20 20) u84 84),Z954,Z954⟩,⟨Z1903,Z5732,Z1903,Z1903⟩,⟨Z2620,Z6810,Z2620,Z2620⟩,Z3501⟩⟩,⟨⟨⟨Z285,Z3832,Z285,Z285⟩,⟨Z1222,Z5268,Z1222,Z1222⟩,⟨(R u74 Z2169 74),(R (R Z5862 u63 63) u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u126 Z2807 126),Z7232,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z535,Z4977,Z535,Z535⟩,⟨(R Z1601 u127 127),(R (R Z5505 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2299,Z6252,Z2299,Z2299⟩,⟨(R u121 Z2961 121),(R (R Z7534 u82 82) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5070 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1793 99),(R (R Z5646 u63 63) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2463,(R Z6656 u104 104),Z2463,Z2463⟩,⟨Z3323,Z7804,Z3323,Z3323⟩⟩,⟨⟨Z1053,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z1053,Z1053⟩,⟨Z1934,Z5754,Z1934,Z1934⟩,⟨(R u99 Z2659 99),(R Z6858 u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3593⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨Z2219,Z5956,Z2219,Z2219⟩,⟨Z2854,Z7289,Z2854,Z2854⟩⟩,⟨⟨Z615,Z5004,Z615,Z615⟩,⟨Z1640,(R (R Z5541 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨(R u121 Z3059 121),Z7603,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z782,(R (R Z5103 u20 20) u84 84),Z782,Z782⟩,⟨Z1831,Z5673,Z1831,Z1831⟩,⟨Z2507,Z6723,Z2507,Z2507⟩,⟨Z3382,(R Z7844 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z1080,(R (R Z5176 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1975,(R (R Z5773 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2697,Z6908,Z2697,Z2697⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3750,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5224,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z5812,Z2053,Z2053⟩,⟨Z2740,Z7001,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1470,Z5427,Z1470,Z1470⟩,⟨(R u12 Z2251 12),Z6044,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2904 u64 64),Z7457,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z654,Z5030,Z654,Z654⟩,⟨Z1723,Z5582,Z1723,Z1723⟩,⟨(R u126 Z2388 126),Z6436,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7686,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5127 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z5715,Z1876,Z1876⟩,⟨Z2582,Z6787,Z2582,Z2582⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3789,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R (R Z5836 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2777 62),Z7185,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4960,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1574,Z5479,Z1574,Z1574⟩,⟨Z2274,Z6192,Z2274,Z2274⟩,⟨(R u57 Z2940 57),Z7486,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5058 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z5623,Z1754,Z1754⟩,⟨Z2431,Z6520,Z2431,Z2431⟩,⟨(R u126 Z3301 126),(R Z7771 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5144 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1920 u69 69),Z5739,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2640,Z6818,Z2640,Z2640⟩,Z3521⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R Z1229 u84 84),Z5273,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u74 Z2180 74),(R (R Z5868 u63 63) u127 127),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4982,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1605 u127 127),Z5510,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2310,Z6280,Z2310,Z2310⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7542 u82 82),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5089 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1799 99),(R (R Z5652 u63 63) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2478 u64 64),Z6672,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3333,(R Z7810 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1060,(R (R Z5162 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1949,Z5759,Z1949,Z1949⟩,⟨Z2668,Z6870,Z2668,Z2668⟩,Z3609⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1373 92),(R (R Z5297 u63 63) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u99 Z2223 99),(R Z5976 u82 82),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2863,Z7367,Z2863,Z2863⟩⟩,⟨⟨(R Z625 u5 5),Z5008,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1652,Z5548,Z1652,Z1652⟩,⟨Z2348,Z6340,Z2348,Z2348⟩,⟨(R Z3092 u64 64),(R Z7623 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z798,(R (R Z5107 u20 20) u84 84),Z798,Z798⟩,⟨Z1835,Z5684,Z1835,Z1835⟩,⟨(R u121 Z2535 121),Z6729,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3388,(R Z7848 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z1088,(R (R Z5181 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2704,Z6913,Z2704,Z2704⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40511 ok40511)
