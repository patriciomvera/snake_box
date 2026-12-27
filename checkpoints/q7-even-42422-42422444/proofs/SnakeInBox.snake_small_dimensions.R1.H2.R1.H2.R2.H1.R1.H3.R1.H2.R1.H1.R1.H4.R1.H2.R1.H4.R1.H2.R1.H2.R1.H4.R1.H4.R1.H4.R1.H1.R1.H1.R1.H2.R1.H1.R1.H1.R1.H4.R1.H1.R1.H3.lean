import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s11591 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 13758980237) (lf 3244303) (lf 91270202834976)) (node (lf 6107144219) (lf 8120901719) (lf 8264916049926136627228) (lf 6107144219)) (node (lf 129754184654988) (lf 123710025179297) (lf 125359358771296) (lf 129754184654988)) (node (lf 111063963566275) (lf 15906726117) (lf 123158993305676) (lf 111063963566275))) (node (node (lf 9887652997286160605188) (lf 13893198023) (lf 3211591) (lf 107763280150566)) (node (lf 10805829787) (lf 136903762043081) (lf 8412679153700431380508) (lf 10805829787)) (node (lf 1450033) (lf 15839592677) (lf 8633995055385167888428) (lf 1450033)) (node (lf 125908377247941) (lf 202317388120112) (lf 8265123247394833252438) (lf 125908377247941))) (node (node (lf 113261375897744) (lf 5839151123) (lf 3441003) (lf 127556100358206)) (node (lf 106113677893777) (lf 122060489179290) (lf 126455380754476) (lf 106113677893777)) (node (lf 532541) (lf 66527500755045) (lf 109964048269376) (lf 532541)) (node (lf 1646665) (lf 1693419988264583256) (lf 82472499068936) (lf 1646665))) (node (node (lf 1286277) (lf 122610110881943) (lf 3391869) (lf 8560262135479863541828)) (node (lf 7181000739) (lf 15101305045) (lf 116561923440716) (lf 7181000739)) (node (lf 106115691323553) (lf 131407546245323) (lf 9150548940839411433544) (lf 106115691323553)) (node (lf 15638012041) (lf 17249018049) (lf 104463000387596) (lf 15638012041)))) (node (node (node (lf 2483134469) (lf 14832738445) (lf 3195173) (lf 118757993938976)) (node (lf 14631010459) (lf 66526426865737) (lf 7822284264148849655836) (lf 14631010459)) (node (lf 4228243495) (lf 15101272225) (lf 1867876) (lf 4228243495)) (node (lf 55531042054213) (lf 15906676909) (lf 128656551526476) (lf 55531042054213))) (node (node (lf 112711552966797) (lf 16040845519) (lf 3195211) (lf 122056931524646)) (node (lf 10671579287) (lf 1008925627905638600) (lf 8412724189696705167388) (lf 10671579287)) (node (lf 106114751766673) (lf 1892455) (lf 8265105209906579554348) (lf 106114751766673)) (node (lf 12027664488512367419458) (lf 1666396741098553426) (lf 123159664394326) (lf 12027664488512367419458))) (node (node (lf 3288473609) (lf 12544308438262711230546) (lf 3424627) (lf 122059079008326)) (node (lf 864779649745649808) (lf 6241869901) (lf 112163071557696) (lf 864779649745649808)) (node (lf 4362575901) (lf 7047258185) (lf 116561118134336) (lf 4362575901)) (node (lf 57729259986953) (lf 17181909208) (lf 104462731952136) (lf 57729259986953))) (node (node (lf 712727) (lf 999917878962077846) (lf 94568469331996) (lf 712727)) (node (lf 15704899755) (lf 14832803997) (lf 117661971955796) (lf 15704899755)) (node (lf 140750441922736) (lf 129758144315562) (lf 123158724870216) (lf 140750441922736)) (node (lf 12175256455500821782594) (lf 3219847) (lf 87970996813846) (lf 12175256455500821782594)))) (node (node (node (lf 1155205) (lf 6375989323) (lf 3359035) (lf 8560262115688654241824)) (node (lf 10805813389) (lf 6510288969) (lf 8412580074508629049372) (lf 10805813389)) (node (lf 12819243183) (lf 7181475939) (lf 2031736) (lf 12819243183)) (node (lf 125907571876035) (lf 7449960551) (lf 117661971955796) (lf 125907571876035))) (node (node (lf 918828892453732493) (lf 113263389507728) (lf 3490133) (lf 104465416306736)) (node (lf 14966579351) (lf 1117015867454554312) (lf 126454307012636) (lf 14966579351)) (node (lf 105564995960976) (lf 61029808136231) (lf 8412724198492798189612) (lf 105564995960976)) (node (lf 118211393151171) (lf 8121147495) (lf 125358956118106) (lf 118211393151171))) (node (node (lf 1187981) (lf 14832804037) (lf 3424633) (lf 122060286967896)) (node (lf 1008911880453062800) (lf 6510321693) (lf 123158187999296) (lf 1008911880453062800)) (node (lf 12886466734) (lf 136904835915977) (lf 123158187999296) (lf 12886466734)) (node (lf 13490512069) (lf 892989) (lf 7969876220142187741192) (lf 13490512069))) (node (node (lf 14362591383) (lf 48934106603593) (lf 117658213859356) (lf 14362591383)) (node (lf 59926672416811) (lf 123710025195727) (lf 126458065109076) (lf 59926672416811)) (node (lf 1597507) (lf 7315742797) (lf 9150620998433449492552) (lf 1597507)) (node (lf 129206375243971) (lf 3514795) (lf 108861718052886) (lf 129206375243971)))) (node (node (node (lf 1188989885118226436) (lf 1695947) (lf 3440961) (lf 1044953867785797668)) (node (lf 1302559) (lf 119311441764553) (lf 112160655638556) (lf 1302559)) (node (lf 16040452267) (lf 107598678076773038304280644) (lf 8412580083304722071596) (lf 16040452267)) (node (lf 117111747322053) (lf 131407344877742) (lf 123159530176596) (lf 117111747322053))) (node (node (lf 1695889) (lf 5839167571) (lf 3514795) (lf 108864402407486)) (node (lf 6509830173) (lf 122610245001371) (lf 112161729380396) (lf 6509830173)) (node (lf 4228210715) (lf 127558852591782) (lf 125355869110316) (lf 4228210715)) (node (lf 963883583378350274) (lf 974935) (lf 136354475212896) (lf 963883583378350274))) (node (node (lf 1319057) (lf 52232775720983) (lf 3539321) (lf 130856782774366)) (node (lf 1425575) (lf 15101305051) (lf 116561655005256) (lf 1425575)) (node (lf 1581121) (lf 136355080077512) (lf 8265096218100487585864) (lf 1581121)) (node (lf 128106595147913) (lf 2105565) (lf 1044912086343516172) (lf 128106595147913))) (node (node (lf 5972877321) (lf 66526963769431) (lf 7084324429206577840156) (lf 5972877321)) (node (lf 130304007577741) (lf 1008928926708908190) (lf 128657222615126) (lf 130304007577741)) (node (lf 5033746499) (lf 892973) (lf 116561923440716) (lf 5033746499)) (node (lf 1053955576194228418) (lf 3178765) (lf 130851950936086) (lf 1053955576194228418))))) (node (node (node (node (lf 1597573) (lf 14832738501) (lf 3490073) (lf 104464342564896)) (node (lf 10404368998033204142098) (lf 53332287332425) (lf 8412490002516081475612) (lf 10404368998033204142098)) (node (lf 1433647) (lf 123709890961569) (lf 126458870415456) (lf 1433647)) (node (lf 1613893) (lf 15906726093) (lf 8634103159368411021388) (lf 1613893))) (node (node (lf 9887797112474236461060) (lf 14966972619) (lf 3227975) (lf 108862791794726)) (node (lf 10805829783) (lf 123709622493385) (lf 117658213859356) (lf 10805829783)) (node (lf 4362477613) (lf 15571132612) (lf 7896161321232462676012) (lf 4362477613)) (node (lf 8412670172896167502018) (lf 974947) (lf 119861129461846) (lf 8412670172896167502018))) (node (node (lf 1140957193) (lf 102157552558725185994768402) (lf 3457393) (lf 130854635290686)) (node (lf 123705863938193) (lf 1810525) (lf 128654404042796) (lf 123705863938193)) (node (lf 499757) (lf 8121032807) (lf 8043699256020504772672) (lf 499757)) (node (lf 57729259987013) (lf 1693419988130267224) (lf 84671522357256) (lf 57729259987013))) (node (node (lf 1745053) (lf 119311441649815) (lf 3416479) (lf 8560262136579375169606)) (node (lf 11678351531) (lf 15101305037) (lf 125358016593996) (lf 11678351531)) (node (lf 141300197744801) (lf 131407411765419) (lf 117661166649416) (lf 141300197744801)) (node (lf 128107668906121) (lf 17248821441) (lf 118756651761676) (lf 128107668906121)))) (node (node (node (lf 4630814725) (lf 15906480269) (lf 3211559) (lf 122056528871456)) (node (lf 1286173) (lf 5973385289) (lf 7896071240443822080028) (lf 1286173)) (node (lf 7449600047) (lf 17248821409) (lf 128658296356966) (lf 7449600047)) (node (lf 55531042086981) (lf 15906480301) (lf 8265105231896812109908) (lf 55531042086981))) (node (node (lf 774704907479523460) (lf 15101173961) (lf 3342675) (lf 127554489745446)) (node (lf 12819095707) (lf 1117015867454570708) (lf 8634085118581622439964) (lf 12819095707)) (node (lf 864788446912544912) (lf 61029942616135) (lf 8412679162496524402732) (lf 864788446912544912)) (node (lf 12027736546106405347394) (lf 991349) (lf 125358687682646) (lf 12027736546106405347394))) (node (node (lf 9731940489) (lf 12544308438262711230532) (lf 3252619) (lf 127556637229126)) (node (lf 1008894837821505680) (lf 6241869853) (lf 116561118134336) (lf 1008894837821505680)) (node (lf 4094009373) (lf 8121032777) (lf 8043744292016778559552) (lf 4094009373)) (node (lf 48933166948361) (lf 16712007896) (lf 118756383326216) (lf 48933166948361))) (node (node (lf 1294487) (lf 122060220711062) (lf 105563585773596) (lf 1294487)) (node (lf 1417261) (lf 14832738461) (lf 119860995244116) (lf 1417261)) (node (lf 140750441922720) (lf 130857655943338) (lf 8486529204579442917448) (lf 140750441922720)) (node (lf 12175328513094859710530) (lf 3326211) (lf 91269531746326) (lf 12175328513094859710530)))) (node (node (node (lf 13221601413) (lf 6375989319) (lf 3391803) (lf 1044928579017981988)) (node (lf 14832378013) (lf 8120967257) (lf 105563585773596) (lf 14832378013)) (node (lf 16040468655) (lf 7181492323) (lf 7822284272944942678060) (lf 16040468655)) (node (lf 117111747289283) (lf 131407411994831) (lf 8412724220483030745172) (lf 117111747289283))) (node (node (lf 1216014783430770704) (lf 123159128408208) (lf 3539285) (lf 118759067680816)) (node (lf 14966841503) (lf 1794139) (lf 128653330300956) (lf 14966841503)) (node (lf 105564995944592) (lf 131407277777095) (lf 9150593961442522431532) (lf 105564995944592)) (node (lf 127007486173379) (lf 8121147479) (lf 128657491050586) (lf 127007486173379))) (node (node (lf 10805715081) (lf 120960776315076) (lf 3449251) (lf 127557845188696)) (node (lf 2617548835) (lf 6241820749) (lf 125357211287616) (lf 2617548835)) (node (lf 12886466718) (lf 1117020816129425608) (lf 125357211287616) (lf 12886466718)) (node (lf 14564270279) (lf 761917) (lf 7969885227341442498568) (lf 14564270279))) (node (node (lf 14362591383) (lf 66526426882133) (lf 119857237147676) (lf 14362591383)) (node (lf 24741897609229) (lf 122610245099679) (lf 128657088397396) (lf 24741897609229)) (node (lf 4765294659) (lf 7315742765) (lf 126457259802696) (lf 4765294659)) (node (lf 129207314784459) (lf 3178761) (lf 118757322850326) (lf 129207314784459)))) (node (node (node (lf 9664798852) (lf 1695943) (lf 3522881) (lf 93469628776486)) (node (lf 6375612447) (lf 136903762043093) (lf 8412670146501176623132) (lf 6375612447)) (node (lf 12819226791) (lf 107598678076773038304280612) (lf 7822320301741961707564) (lf 12819226791)) (node (lf 125907840344261) (lf 131407344681134) (lf 125358553464916) (lf 125907840344261))) (node (node (lf 1433759) (lf 6107603027) (lf 3391845) (lf 111063425695806)) (node (lf 6510092321) (lf 122060556427466) (lf 116559775957036) (lf 6510092321)) (node (lf 172627486801962) (lf 130857387475110) (lf 128654404042796) (lf 172627486801962)) (node (lf 1035941177416278210) (lf 2039929) (lf 9150621013826612281444) (lf 1035941177416278210))) (node (node (lf 1450129) (lf 52232641372183) (lf 3187075) (lf 130857453863016)) (node (lf 15436464295) (lf 14832853205) (lf 125357748158536) (lf 15436464295)) (node (lf 1441187619047702576) (lf 1925227) (lf 9150539933640156676168) (lf 1441187619047702576)) (node (lf 14564270277) (lf 1941725) (lf 91268860657676) (lf 14564270277))) (node (node (lf 5972959241) (lf 6510288983) (lf 7527046286976412385308) (lf 5972959241)) (node (lf 96768634470540) (lf 1008928926440472734) (lf 136353804124246) (lf 96768634470540)) (node (lf 13356277955) (lf 7315693645) (lf 8412697194487219961932) (lf 13356277955)) (node (lf 1053962173398221003) (lf 3195149) (lf 8560262110191096102934) (lf 1053962173398221003))))) (node (node (node (node (lf 1589380) (lf 15906480325) (lf 3522841) (lf 107762877497376)) (node (lf 120407194837147) (lf 66526963769429) (lf 94568469331996) (lf 120407194837147)) (node (lf 3288719399) (lf 15101304993) (lf 1835104) (lf 3288719399)) (node (lf 46734412161093) (lf 15906726061) (lf 125358016593996) (lf 46734412161093))) (node (node (lf 112710479126669) (lf 14966972615) (lf 3342663) (lf 111061815083046)) (node (lf 12819112095) (lf 136904298930389) (lf 8412697168098940895260) (lf 12819112095)) (node (lf 11215908654132681342992) (lf 15839568068) (lf 8265096202707324796972) (lf 11215908654132681342992)) (node (lf 8412634141899923931268) (lf 974931) (lf 8412724221582542372950) (lf 8412634141899923931268))) (node (node (lf 3288473613) (lf 51132995625029) (lf 3359091) (lf 127556503011396)) (node (lf 123708011454621) (lf 6510321755) (lf 136350985551916) (lf 123708011454621)) (node (lf 499741) (lf 7047274569) (lf 8265060184905422045248) (lf 499741)) (node (lf 40136939708425) (lf 141303956185305) (lf 87970057289736) (lf 40136939708425))) (node (node (lf 1745029) (lf 122060287959238) (lf 3441021) (lf 8560289168072744091736)) (node (lf 128654538801323) (lf 15101304989) (lf 128656551526476) (lf 128654538801323)) (node (lf 141300197630113) (lf 130857723322570) (lf 119860189937736) (lf 141300197630113)) (node (lf 1663051) (lf 141303889002688) (lf 8560262104693537964044) (lf 1663051)))) (node (node (node (lf 9463472261) (lf 8707854107422429315212) (lf 3211569) (lf 127554087092256)) (node (lf 18143888236557) (lf 8120901717) (lf 8043645193033766928412) (lf 18143888236557)) (node (lf 11879702699) (lf 9445746397716005191840) (lf 1884262) (lf 11879702699)) (node (lf 112713432342723) (lf 1067481769849749676) (lf 8412679184486756958292) (lf 112713432342723))) (node (node (lf 918820095555379332) (lf 13758963857) (lf 3391829) (lf 130853024677926)) (node (lf 14966579355) (lf 1117012018962530504) (lf 123155772080156) (lf 14966579355)) (node (lf 105564995961004) (lf 61029942616103) (lf 117659287601196) (lf 105564995961004)) (node (lf 118210990497987) (lf 958565) (lf 128657222615126) (lf 118210990497987))) (node (node (lf 10805715085) (lf 14832836821) (lf 3375481) (lf 130855172161606)) (node (lf 1008911880453079196) (lf 6510321749) (lf 117660629778496) (lf 1008911880453079196)) (node (lf 1564735) (lf 136904835916005) (lf 8265105220901695832128) (lf 1564735)) (node (lf 57729259970569) (lf 140754200363224) (lf 122054918258696) (lf 57729259970569))) (node (node (lf 14362591383) (lf 1777753) (lf 112160655638556) (lf 14362591383)) (node (lf 26941055131685) (lf 53332690034775) (lf 123159530176596) (lf 26941055131685)) (node (lf 1153027620231053472) (lf 893035) (lf 9150611991234194735176) (lf 1153027620231053472)) (node (lf 12175328519692063694914) (lf 3449251) (lf 104463671476246) (lf 12175328519692063694914)))) (node (node (node (lf 1613957) (lf 7449731143) (lf 3440955) (lf 1044931877552914468)) (node (lf 14832345229) (lf 8120901705) (lf 8412634117704157593628) (lf 14832345229)) (node (lf 11745452199) (lf 7181459523) (lf 7896071249239915102252) (lf 11745452199)) (node (lf 125907840311491) (lf 131407411994799) (lf 8486511196778003169364) (lf 125907840311491))) (node (node (lf 1302673) (lf 123159128375440) (lf 3359063) (lf 8560262124484747264048)) (node (lf 1318945) (lf 51133398278171) (lf 136349911810076) (lf 1318945)) (node (lf 170432221659158) (lf 130857454854342) (lf 123156845821996) (lf 170432221659158)) (node (lf 127008023044291) (lf 991351) (lf 125359358771296) (lf 127008023044291))) (node (node (lf 1187977) (lf 1761367) (lf 3473785) (lf 130856380121176)) (node (lf 1315075282931302404) (lf 6241820701) (lf 1572928) (lf 1315075282931302404)) (node (lf 105565935485086) (lf 128108541542600) (lf 112163608428616) (lf 105565935485086)) (node (lf 15638012103) (lf 1711431637323710524) (lf 8560262102494514708488) (lf 15638012103))) (node (node (lf 2214780937) (lf 5973401685) (lf 126454307012636) (lf 2214780937)) (node (lf 26941055082509) (lf 1008928926708973774) (lf 1736788) (lf 26941055082509)) (node (lf 5033730115) (lf 893029) (lf 128656283091016) (lf 5033730115)) (node (lf 129207314768067) (lf 3211529) (lf 122055857782806) (lf 129207314768067)))) (node (node (node (lf 13422895236) (lf 1827023) (lf 3547567) (lf 96768163708966)) (node (lf 2080595991) (lf 123709622509769) (lf 116558702215196) (lf 2080595991)) (node (lf 16040452263) (lf 130307766132933) (lf 8043699245025388494892) (lf 16040452263)) (node (lf 125908377215173) (lf 131407076245678) (lf 128657088397396) (lf 125908377215173))) (node (node (lf 1695903) (lf 6107619411) (lf 3506533) (lf 118760007204926)) (node (lf 106113677910173) (lf 122060556427418) (lf 117659287601196) (lf 106113677910173)) (node (lf 172627486801946) (lf 1908841) (lf 7896107289032050409536) (lf 172627486801946)) (node (lf 1035945575865450695) (lf 13872496543863466164312) (lf 128658162139236) (lf 1035945575865450695))) (node (node (lf 1812127763) (lf 103367511432038939215151126) (lf 3219847) (lf 7969885260326791331908)) (node (lf 1400875) (lf 14832853197) (lf 136352864600136) (lf 1400875)) (node (lf 1441187619047702560) (lf 61030076604459) (lf 116561655005256) (lf 1441187619047702560)) (node (lf 15638012101) (lf 17181802716) (lf 8560054939110678544396) (lf 15638012101))) (node (node (lf 153937533730838) (lf 66526426882121) (lf 7895981168451274506268) (lf 153937533730838)) (node (lf 129754184655018) (lf 53332690018337) (lf 1753174) (lf 129754184655018)) (node (lf 13624713411) (lf 7315693613) (lf 8412724216084984234060) (lf 13624713411)) (node (lf 1679437) (lf 3244301) (lf 91269800181786) (lf 1679437))))) (node (node (node (node (lf 872488965) (lf 13758931085) (lf 3195163) (lf 108862389141536)) (node (lf 10604478619) (lf 6510288981) (lf 7527136358968959959068) (lf 10604478619)) (node (lf 4228259887) (lf 17248821465) (lf 136354743648356) (lf 4228259887)) (node (lf 55530505183301) (lf 15906676941) (lf 8634112166567665778764) (lf 55530505183301))) (node (node (lf 112711552835717) (lf 16040714439) (lf 3162443) (lf 118758396592166)) (node (lf 14966595743) (lf 136904298930377) (lf 119857237147676) (lf 14966595743)) (node (lf 106114751783085) (lf 129757943210180) (lf 9150539918246993887276) (lf 106114751783085)) (node (lf 8412670172896167501956) (lf 811091) (lf 9150593984532266614870) (lf 8412670172896167501956))) (node (node (lf 2214731785) (lf 102762974726248130400632900) (lf 3391859) (lf 118760544075846)) (node (lf 123708011454609) (lf 6241869909) (lf 1409068) (lf 123708011454609)) (node (lf 4362575917) (lf 8121032805) (lf 8412634137495366893632) (lf 4362575917)) (node (lf 48933166964745) (lf 17181909224) (lf 91268592222216) (lf 48933166964745))) (node (node (lf 14228357252) (lf 118761685827734) (lf 3383707) (lf 14228357252)) (node (lf 128654538801323) (lf 14832804045) (lf 1671244) (lf 128654538801323)) (node (lf 106115624206496) (lf 130857723322538) (lf 9150593976835685220424) (lf 106115624206496)) (node (lf 58829979623499) (lf 3195139) (lf 84672461881366) (lf 58829979623499)))) (node (node (node (lf 1122437) (lf 1695823) (lf 3359031) (lf 130852622024736)) (node (lf 10805813403) (lf 66526963769417) (lf 8265006121918684200988) (lf 10805813403)) (node (lf 11879702695) (lf 6913040483) (lf 1917034) (lf 11879702695)) (node (lf 117111478853827) (lf 1957999) (lf 9150548947436481200212) (lf 117111478853827))) (node (node (lf 918828891648401540) (lf 123159128408264) (lf 3424597) (lf 8560081977201117233194)) (node (lf 12819095703) (lf 1117015867454570696) (lf 125354795368476) (lf 12819095703)) (node (lf 97318457409680) (lf 57731273252903) (lf 119858310889516) (lf 97318457409680)) (node (lf 127008023060679) (lf 958549) (lf 123159932829786) (lf 127008023060679))) (node (node (lf 11879456909) (lf 14564368581) (lf 3408249) (lf 122059347443786)) (node (lf 1008911880453079184) (lf 6510321741) (lf 119859653066816) (lf 1008911880453079184)) (node (lf 532543) (lf 128108608659657) (lf 8412679173491640680512) (lf 532543)) (node (lf 57730333745161) (lf 893021) (lf 127552476479496) (lf 57730333745161))) (node (node (lf 1753239) (lf 53332287348821) (lf 116558702215196) (lf 1753239)) (node (lf 26941055131661) (lf 123710025195735) (lf 125358553464916) (lf 26941055131661)) (node (lf 140750441808032) (lf 7315742821) (lf 125357748158536) (lf 140750441808032)) (node (lf 120410282221763) (lf 3482023) (lf 107762206408726) (lf 120410282221763)))) (node (node (node (lf 1122313) (lf 7449862223) (lf 3350935) (lf 12751192100)) (node (lf 990879889489084556) (lf 123709622509781) (lf 8633995046589074866204) (lf 990879889489084556)) (node (lf 12819226795) (lf 1876069) (lf 8265006130714777223212) (lf 12819226795)) (node (lf 125908377182403) (lf 131407344877774) (lf 9150593983432754987092) (lf 125908377182403))) (node (node (lf 1433745) (lf 123158994157712) (lf 3490145) (lf 107764890763326)) (node (lf 4362346525) (lf 52232909840411) (lf 105564659515436) (lf 4362346525)) (node (lf 170432221462550) (lf 130857454854310) (lf 8634103141776224976940) (lf 170432221462550)) (node (lf 127008023109831) (lf 974951) (lf 128657893703776) (lf 127008023109831))) (node (node (lf 11879587985) (lf 52232775721031) (lf 3506553) (lf 127558247841886)) (node (lf 1324114368627269666) (lf 6241755165) (lf 112163608428616) (lf 1324114368627269666)) (node (lf 12819218590) (lf 136355080093896) (lf 7896161336625625464904) (lf 12819218590)) (node (lf 128107668906183) (lf 2105581) (lf 82472767504396) (lf 128107668906183))) (node (node (lf 5972959255) (lf 53332287348809) (lf 1277980) (lf 5972959255)) (node (lf 97318390292621) (lf 1008928926708973726) (lf 126458199326806) (lf 97318390292621)) (node (lf 5570601027) (lf 893005) (lf 136352864600136) (lf 5570601027)) (node (lf 981897982156300482) (lf 3326217) (lf 127553416003606) (lf 981897982156300482)))) (node (node (node (lf 13422952585) (lf 1958095) (lf 3162439) (lf 104464745218086)) (node (lf 6375596055) (lf 136904298930391) (lf 8265105201110486532124) (lf 6375596055)) (node (lf 16040583343) (lf 129757943210180) (lf 8412634126500250615852) (lf 16040583343)) (node (lf 125907571875973) (lf 202317522370664) (lf 136353669906516) (lf 125907571875973))) (node (node (lf 1695919) (lf 5839151171) (lf 3391851) (lf 122058542137406)) (node (lf 123708011454623) (lf 120960977551514) (lf 119858310889516) (lf 123708011454623)) (node (lf 172627352436762) (lf 7047274597) (lf 8265042170506912530496) (lf 172627352436762)) (node (lf 1035945575865442498) (lf 1693419988264583272) (lf 128658296356966) (lf 1035945575865442498))) (node (node (lf 5570256915) (lf 122610110881991) (lf 3375485) (lf 8560181070686570725444)) (node (lf 7181017131) (lf 14832853149) (lf 1638472) (lf 7181017131)) (node (lf 1441187618913386528) (lf 13355929156955920744490) (lf 8265105225299742343240) (lf 1441187618913386528)) (node (lf 15638143177) (lf 17249018081) (lf 8560081960708442816524) (lf 15638143177))) (node (node (lf 1269787) (lf 5973401673) (lf 8043555121041219354652) (lf 1269787)) (node (lf 129753983303820) (lf 1585320401323098144) (lf 1785946) (lf 129753983303820)) (node (lf 13624729795) (lf 7315497005) (lf 8634085144969901506636) (lf 13624729795)) (node (lf 13758980293) (lf 3211535) (lf 104463939911706) (lf 13758980293))))))
set_option maxRecDepth 524288 in
private def p11591 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a361d5868c8cdf19bc1de457d8afa0b3c16884948def1bdc2a282d7091d1bde16782d1090d15f62be82d709511bd637a858105ae12b237ac2cf05a212621f6c3ed077d1ace1b786b30d891bce1be83d4887b1b14123c24708791bc60c583a68ddf01a42964417882e10f22c1c36f0ddd14de29b837d06f6148229bc53706fe160a377c37306e2147a376c12101f9105e20b824a86830dec1a046eb82fe08840fc46e9807a0552373c08f06191b8e1ba86e2803b0d0c00e431f83360c7a372c05904691b8e1a386e187aa1b7e22783c28db309e4147855688830e9c22740cf8076033a213c42708820d7a365c33b066e0d440dc466383360c922b0c44f077909be141828504de1582092c2930d950116022812486830d0433141cd8db20732363c36f0d8d1b0e16e86c28d730b8435c4223815a088a339c3ab0ce51b761c08364853f0f7c14f45bb8532094a1b3c381064107de0fb8366891305040a284888ae70514251450786da0ddc1ba858286930d24283434586920d141a585ba8ae315cc1c885748adb136c283c34b0a0d135e0c5818909ad0cfe19f8349068e15c22b5c56d068615aa15cc0ad010d014e0bd8438803f014c00f40c981460322111c22305711b6e1c181f106c90e660578154872f0e5c01f83988d9309d413d82810b2d0c661bd83188cc70ec418786c9077d197e1f683c28cbb0e1c338415f8246051c0af41cf81be04ea0e6c1cd0cba073c32f41cd8396073433146d9838a07240e3866084930b1c1244307860e19c236bc3bd0dab0ea4226431b86220dbc18d46d3864a0d62302c5ef00ea1812368c1cd038a192a15cc2b905f11b3e1c483dc8b83172c03b85c08c931924198865883c70e24192401f83c6007a366c03d0072033a365c0bb02ba0f0a364c44f08760c6200ec3b10779003e007801c8d8f0624362c31106311b0e0f9820c833f06440cf80048d830d541e346b78b8e18840e2862286bb186c312835d0c590f1e1f083c688970b5435b443185c60f8c218431f869e0c7a1dbc3b70626112a35fc2a107911af6097816e853f0a7c1e44247882e091a35dc2cd05fd1ae615182528d4b02e414982fe8cf71a941f54249847609221dcc3b90cf51ade11c8275049113661ed809687e30fc4124418789de13840c384d8805f004402780f7005d1ad605280408d6719bc1df421582a611520fbc36b070607da0f4c2b703d106ae10a832b0355069e0548072826708840d340f981f2013c017412d826600dc09646b18222055a025c04b02dd1abe1f083dc8d5b0b8435146ab85c2094a0d3c17f0375068e0d18003034d1aa61ef83dc8d4f07cc34443a7885a10ec18c83a7048d06860d08324885f10bc20a441987c603140b5415d88320572346c68d07791a96228867c8d470f8c1ee46a185ba0afa009c01300591a7e1c5820c8d3702a4035468985b20bbc15d408f8142023c0434467825e00fc118446581660bea182c05b025d04c608981308413107c048801101f2082418280cd08c705941ee446183a606f2058c0b100d511761c183688257044c095445b822604ba229c05b0261012e08880b30095112614c8678888b05cc0d44439843606e2104c051012b0254104802c886f02bc035443187060f72125c3af049509261d78248877f0eac1df43c387560f0a123c3af048d0c661d6831886370eb418d442788a611221eac46307a9107622d84268837107420d4405883a1012215c439086d105e21c84308753119c1d44243882e090a1f3c45d07cd102622e840887ab11841ea43eb88ca0f521d4c4450751090e215824280030fac00043e787ce00021e6c17f079919ae1f1866a8603029c18080ca823b047434440c9809a0322025c05b0d350036006804a87ff0c04133403180a200c2019c03307fe10a622e84288d3b015c065469b843a010234cc39109611a5e01d812e8d2b048c26a444788c6111c1d4468b82221a2a130c0a300d501b6058826100d9109620b84248d27040407f810d01d1104e23184128833114420c4691822a03a2087c10f01b11a3e1df868d87aa113c231846087830eac11d828d058e0f021f8c3f1086111462298450885b118c216468b8156055a20fc04d083d1a2610f839a8d0f02cc020468580a61a02341c00f00aa006a025c04b0035117e01e815687f711741fd444b87520f5422f8444884703140b74401880200ca206c44b08450496010812507f611742064681801e006a221c2190081107e048802a81930244064440788b6107a1f4c40707d20ffc019443f88c610fa015c01100550fbe01b815682a70fbc221415182a600ec0a8467983320b9e173825285370a6c1e443c1849210c41e083f187e2115a208c67908210fb622883ed0832056a207c467081d19fe01f82fa8cfb0eac1e0467b80d204d2224c449075110be229842e88070fc4201467988ce113221ac4670869030e17580250186025a12ec3b904f601a412e4237822e038a117c22f007208da33bc039007a032a1e6c221037103461f083cc819b034401a80cc86170e2c1ee430586160c141ee467582fa19d217bc21b03a205ec0dd42f585ee00f417a467583fe08640fb4673876a0a4c1e0467185d60f7222fc46708bd19be227843b88c610ea336c38b0cd70b8c1ee4669823a0362333c3ab076a0f0209dc14f028204ea1dec3ab0779) (ReplayFast.packedGroup 6 0x18561a385088953126c16a84a8874305241d04561814a0fbc06543e583060e5614b86aa8727050c379424387ca19c2025c0c50096090a020c393072a0102213c0df084d0e9616882e2874702dc0af43198692194a167c38b0d5d091e169818b059e0e8c1d2824706310ae615c8560885f0a3430a413d85d61c42040c081049210bc09e4645871600a407f462f876a0b8a30ac2b90dbd100e14084028c270e1c33545f18c8e189c19886548bd30dec382442387c6108a2f3c239088d0ad60a283a080030ad4000456d80520e2c08044e386e60eda00ec27300390b3e1bd82ce873f0504271436986da0e7a1b2c2cb0e1d0cd619c8669066904661b283690232038a26ec03f02ad0d261a483470ad90d261a484dc88b7095c2f842e387561a3a098c05b08b6087c17181308bbf0bb42b145dd830a19121a9c33f06a6194a2ecc65b0c9618aa2c8c05b0469162e1d683750e1d1566256828509390ebe1bb83ae89c7053c09e43af86ea138a178c58105de1b9a15fc691075e0cda044c089057d06fe16d81be85730dec2ac411f80b2047a0f7c1ef05710b6616c82f081ab016c06a424387c6090a00cc00700310aee16d82ba805b0244016443d86de10f2132c27504c90e9e1f083c8859f0b3c0c58285074d110622083c28aef053c1dc440380d2100a17dc21d006a0bea292c0a70a49012e1f1804b0831156616986f084870b9412141bf8e0e06fc15d43eb82960de41f5411f843e047a179c71d0b91035610f82348013034c07a800901a90216179808487bb07cc15c43b1851a164213dc27b0762156413f858a80eb18042f580750b8d0f161e283dc89b70e0419243f187c21afa13cc5770ad209e42b143b384720ecc1f844d787c205aa23cc19b064d0d160a1814108f1061e0a581490a2d02260438089015a0aea0c2c34509c6061c1a2818509b50d1626b818683d308440f4404d870a1aba016c04d002200b219fc345067d175e0a2870283ef053c05b815c822b0cec06c8115007e07da201c3c300fa100c22b4595835e0ce2143c6c9050e0a34149858a81df0a342ca40ed81de177c2ec80ed0bb9163e1eb8168850f1b242d386c9050e163a292c67705f5097e12f822508c9020e04185248b8b0ba4380456b828e1bca22ec1f308b902560088094823f047c35a40f38bce02342eb40ef81de18bc079861481df03d40778612867f0cfc2b5453387060d92171c23105c608d41c586a287230e4428742e384620b8c11a41ff839206aa0dfc1ff037d0ffe1ff826a8a4b18242e280790bd10b7e2928532810b0b7c04244118cce104409d4721833a16ea38fc38b0ce11c7630180750bd9011600380448e370e1c190471986e20b5c1ea466f8cde1b1224dc2d1059a126a2d7c4a705a216ba027c04f00591c5e1b687028ddb052c16883d484870314186400184860002082c10501ad004e0288207002505761da815c8b2b0a4c2ca46a1866e0cec0d78358873f0e441cf415b8282053c09d815b01ba1bb215cc6a105720aea1d3c3a70ac117ce08d833a871f0e3c1cf411b823603622e0c389064110261708297002a094a06ac40b08120352193c387064d00660218018875f046407441bd843606f21d0c3af05aa0f5210ac2150741020e2e0807b00ea17ca02ec05d01051bee1dd835883a3055c01b823080a707440294221806a00f411841bf84321bea08ac11501b105fe110817f037d154638b85510172124a38bc0bb016e12b238ac1f30d411c4e057807085e30bc410c82ba8a67149c14385328a4b0a4c14685248e230e0c357470f828a0f52325c331065a192a386c37709c9058e0b183dc857b0b6c15e470b8bda096c31c47098c860cc431c4215842a0efa2d1c0290b451b161b786c483430e1c0d046c387061b0a2c0c2d90b011c1e16d82528de70eb4379470585920faa2e8c01500cd05760ae83be839b040407f812701d1070e0e685d103861752067c037019d160617782bc8af315e42cc82d30b011bfe16684f48dc704340714117822e03a2370c0750bf51b6603080048ba70eac37041c38386174a042c08505790dfe1bf84e68d5305ec002469f829e135233dc2930dfd17de1d583b50cf5167e10e82fa85ff0b3c17f4579859a0b3c2bc42838c1a173c03a85f684ef0a0c1468276850715dc2cf82830b7109ee143827a8b630b9435445a5814e0bea2d1c2eb0d3d156e17286a28a370a3427a435f851a0a5428d4275852a0a342ae426584ea0992133c26704eb0a2c13a856284cf157413f859084cb163c13f855a8163099c058826483cb03740f2835e8b2f0eb4371458385a6139a2b3c2390b450fb614085a48783166c1e085b082470d1c09183ec87e30fc41de430582220c12150c2a107950df61b6837c8abf00d401e82348a6f160c29b455780d2163221ec18b087909ee148827b0aad0ec614582750abd0a3e0d6818084bb08f4176825c84fb06bc19a401d87560ec418986d5003909de2cc828f0ab909c6149859884df09c413786d904ed09c613e856704e109f62c5859704fa15622b3c2730512157a138c56704e2169a13bc58f04ee156a381c3ab0cf51c0615782528dff0a0414a855e8dfb00fc01c812e8df705f40fc452186da14820dcc339066e089c0dc431f870e0c7a24bc2d1059e125a290c37706f2148237cc06b04d50df629d837d0b79)) (q (ReplayFast.packedGroup 6 0x1b940b74135807e117a092c4dd04690486070835881e719dc37240e1849e078a06fc16f060a05aa06bc2810b55033606682d7059211fa066c47b0596147205dc0bb0a860b2c24340bb85ae0b242464077870e1b4c193400180ee0004146859d01760004149829500ee16dc2ba839503060b8422480f30e4216242df83410b7902ee00082810b5a01de077812100020a342a4800101de01dc05d800105260a5414080df076a09b407780cd05c2035c390854081af0ed41d585150a7a0674383854b077e1144031848b05960faa066c0ef0a2e035c1b982c305d2061c17140bb80020a5406f83b504da03bc1d583bf089e10ec03180e101760e540c186c509be120c2248537037e09f41ea40bb8002018c1da80ef019a0efc22c841b052a0a0406f81250176137a092c52b0746128205dc0e1076a03bc05d40e18002018c1da80ef019a0efc2278293052a0a0406f80e109be03bc2248537024a120c2be862e824b0ed41df844f0d66060c2dd82c30ad618bc0a4848081c3000413685290cf6042424f814706e615ac16581990e0e168206fc0ef000201dc07080df00010386077812100020a5406681350a810336000829509be03bc1da80e100020a0409280cd077e113c21d83ab02ba1c640af83950892060c362854682bf04940008281076a03bc05d854e82bb03bc0a280cd891603342484125800204941468270824b0004077807700020a4c14a828101c20ed4077854d024a14fa09ac19d03c5049622486f70a8a0dc41a582e281c30384077812180ee0002070c00100c6037e146854880ef0ed41df844d081e05040a7813500ee057206bc54d0e4214fa066c3e50d6502ee35981830d710006000850e80bf17440f140018002135407783b5077a113c20981cf098d000626a800101de017a05bc2b105b20d5a02fc3b5077a116420d844f08260e240ad400b856202c2000c509001603bc1da836f0002017c0668717076a0ef422c841b089e11b405d80d7016e0e840af40d781be11a202fc00b01de0ed41de844f06de000402f40cd85b6085405dc12100cd017e23582b50995002e05d80ef076a0ef4227843b0d8a060c1ca800100160ed41de844d081e15dc0fb847080170ed41de844f08761b140c18395076a0ef4227843b0d8a0c6c0058311089a0eac26682dd01ad0006284805f01de0ed400081410e2d00061da83bd089e10ec36283ab0622111c0bb831b0016113420782450aee000202fc55301de0ed403183bd089e10ec362818306220dbc21f844d00be132c0f2824505a102ee1dd80ef017603342a8860d0c12077c1ac40bb80c60c5407783b5077a113c21d844d01760df4092814106220c6c362862f00161b64070824502e2095400040bb876a0ef422b842b068a140427780bb0d750d161de844f087e0dbc1b4857902821c0a18ac0ef076a0ef4227843f09a6134403184cb00be0b341b482d1872612da092c0ef068a0492070c667089a103c2278413076a0dbc18a862f048a073c168405f89960ae426440018cce113c20983b507560e7c20880e1088e017c000412581be053c092853086d30dbc188866f0306079216ec3bd08aa054c1b4428586e61bb2123c285048d07be16e81ee87530b741ee41f7828207da1b6c2d30879079632281e50b45051e0a3828106d9061e0c3848e86db14540a5848a8697051424743438172100a18ac3b5077a1134207844f05b60c44031814102860eac16885e70a29051e0a38149050211f210ac2150572122210ac141028a121a090c38b004e0404090821485df1a2437582ee831f063c35c424587560c44359824507510b162db82cd0b3909062d782c5059612b206bc4470482035a16cc1b501610b4628985770a4506660778183033218bc2be83b50d66125c25282d70afd063e0c7840881df185432d859301dd08fe12e8472826f11bc0a584ba823b08e436a410985260fb206bc40f00d20ee409b80d30212035c20583e7062a08fc1d440ef8c2a03bc1a5833d033a0c8a077c34b01de0c7c08e857906960d0c16c811d07560f5422785f7051a19cc27640ef86860d2c16c811d0a060ed414980ef0e060b44031847485b30db4285831f0de1047616c834b023a067435c411d8af60d2c19e83b1023a0a3435f457b869617dc334831f092b160c27a40ef8d1e03bc38142ef85de021223cc30508310b661a5833d05b211e42c342d9863e170429041bf85de06fa151c0710e26028c0b541f985461c1c33c82d90112063c0fc4475868611d213ec49505ae15ea0afc4bb02be132a08ec27d023a1652378c36d0e191ad62f680790b910d160a083448b27050c2634519851a166a241c4830a321242255c00300cd12a6055808681e706bc14c80b0810b021437c407d81e601f2252c497095511b635a82d508d9126e24d84a90b25065e0cb8408892b129416484948a33052c28c457b859615ea373c6a906691b7e16a82cd09591b260a2814308d1037e06f84108b0f0d0c1b683770b0d0d2e1a584de8d7f0d0c27846b589c20b5c237446d85a611b2348c389020103be1a180ee8d1f0d0c28182cd09e119a61a1850c86ff0dfc263465b867a1702325c477029213522c6c281051a1632241c1470292120a1a2c1430a310b6e0a2834481130b6c044440980ca00120d2c409034a1aaa1d8c2810761191e14082930b51) (ReplayFast.packedGroup 6 0x9403180b68097000c012804b009e0f1c005822f00a206d436c404f80ca000c1ac83e1047205a405e80c10249012e03180028083135c21b826b016601da001c04107c6000c336804b02de00b4080838501f5012e02083e3000619b4012829f0096058402d805f06b20d240d185dc8097000c02083e300961b3c02f825103c5012e02083e302d6009413083ff000619b414f83590692012c2e885dc80970a5c1ca817b0349000e02083e3004a0a7c001816902de0534254823704c2107c063858107fe01a41ca804b0c26057a025c35909be0d24076804b009d000e02083e30312043c37e804107c6009414f816b04c2015c1ff812f00d2044c1ca8067000606ec350861302b9016e14b82e100b501de03b8238808308bc020807d0716021c01381cd01fe0404086812901a9021e01283e10536019a03ec3e100fa061c06f4041808208bc04380518266086c17b8147046a0f5c1ec80510419021e0208087012902061ac8080812b00940db86e50379021e0f2804081030d2415882770ca50106020800b004901060208025081206c4079859103790106117808106ae1c6c117808109be0d24079855f00d601041278082808303cc1ab80410b9d02060d08359066901f608f80de80ef1ac426b4069802a1aa2032c6fd0b21016e186805b043a08c2027c4bf097611a4364808080970d7c14585268063094c1ed8324804b003c01880250096013c03182a90832108c08882eb0e22045c322868b018604ba027c03100c2012c1178419084603142d880f90d161362025c03100ca00961d38031004a013c0438031009601dc03e8318809f00c4012806900fa1704027822e80fb0094018807d06b2021e0ca86d880fb00c41ac8025063a156c11740258062012c012404f85ca03140b64025804a08bc1c38324804b00c4031804f07c609bc1ac83d707b200940e184de804b08bc1e6821b041a009411a404f8062012c2af807d0062018c132867104160d64175830b09be01c40e1821b0b220d24027407d8062018c132835906920614330406980c6068a032c0630559013e2f286350c3217ec07a86ee806f01a427e4031801e00c4032804f006e0f1c1b384df00fa093c354833501a20d4a03ec04f006e0f1c1b384df069200c403e86ab029101f603e804f006e0f1c157843107c6073a03ec04f006e0f1c1b384df069200c41c286ad037e052201bc031006e0d64026c19709b500de01883e1074e0254152824f049a136c02686af06aa102403e83cd06660dac0718237006e135a03ec18106c20cea027c031009e021c0cb807d05c21a8c20481930719021e018807d0d56013c0434095821e046c0b4407d80621024070807d00620b9c1174077826209e2027c031009e01dc1f182e10d5a19b43678355078e137c06880fb012a0d4a07dc58f01fa05ba04ac3e302ae0c240b54077881202541d383570b8201dc070c193045d025607086c1055d013e0188065009e0f8c170866d0d9e02541528121057e049c0b7802d01f5049e093810f036606e2027c03100ca013c1ed838900fa025207ec02d022e03ea04ac3a704a60d64373407d855e01f4018404f839a013c07e811701d200dc0b3404f80ca10240938129021e013c04a81b3034205de167835881a30a540bb407781a20cfc3838199026201da0ccc27903320bd433241bf855e0934357414983a204c633d814880f3189c03c85ea81ab08bc2af80d5088614ca05fc0bf065a0cbc32640bf8c460cac31640418da21812018c0bf00820994156803106ce0c6205fc04100620d642e884da808300c41f083a7078e1744154806709b6000c1aa81310606031c05f804d008209140df83cd02d21b8c1b5424587c20cec2f9810f02d104c61e380310ba2136c1aa80670006135c11c8131037d08e61f0816e823b047426183130981047626284bd09760eac1da811d077908560a584b2837b08e40b340318a1e003c0184077837a070a018c077006217441914031842a00c40d182050cd500c601883bb055a099403b824509bd085601883bb04ca03bc156807709be0ed410a8245838612ac21c4215877a113c21681830cde126c037824b0aae17ea0e8c5d50abe03cc03886e10c2105b61f1830d02ba088410e81d102d901de01886fb077601dc1ab4037806e085211cc1350abe0fbc11a42158076032a0abc1110442055a0fbc71b045d06ce19b833903660e6a0f2c21b0b21047e02b8697019501de033805f0006005421c832500ee0f5c0ae816f02d2047c2f941cf82ba0c240b741bf823604d436541998aca177c2b4418982c2037a0c3c56102d105de13f84fa82bf04d4118415d80b6119a0a4c29104fe169a01cc03f007101f60a4807c807300e433b86bc82930a941d3407d87c201f426b81690cee164203ec3e1026a051a018c267029214441e380310ac60f8c018815d069a157411c833d00fa19b42aa836d0add01f61f1807d0791057601883e3072e15c432a835500be01f2018c3c707c613d4018834d07920cf4037815f0b560574251415f87c6021c336806902bd021e1f1807d8612037a018c3e309ea01bc1cb835500be037c05f80870c2613f403480310d3217e2018c44b08661014018807c82bb0b540ae415f834606142f7415d8312105c3634149829209ec15480f30c1216e405c84b482930aa41d341478b22))) (q (q (ReplayFast.packedGroup 6 0x41c085861d0c5a00bc07b812b01ca04f420c8363012a0ac4026839c80b3070435b82070441015609c861a806b015402c803500c901a6036807480cb01ac03a402980520e243488645064a04340cd800308a5018e1f8800280c318fc31c82570c79017e10e86868013034c004810480a3098c037404f80360002026c193030206d42e2404b8b9a0adc2e140458d9a1b92020c21f073900e631182130c5100ae0b5869d02d1009e37f8504804b0094013822b052a137a00ec0630039009e012802704560eec18b8359068e194a013c01b004a00041c183070039009600d8001070600741dd824280370d1c01283bb003a00ac01c8063004e006c1434027804e006e00d871f02ca15b200dc03900520bac001809700c21a6c36c818d035a168c1168223003609a40ef8282804f00e4001806300520e2c07582eb02b2022c155865303c2010423181630bc6172c31980270c79010603780828057000c115801d00c6002c22784f50a0a131c1668392804f041c022401d862e185400e80270c960eb41da83bf089e0dd405e83d4803b009c000801d08ba03741da83bf089e104c325813f00fe1c52013c3170c2a0ed402f801d00060eb41df844f089a10d4020836f004e1124028824105c6090402685730e1e08fa013c041003a00ac1ad838b0d26009c0334041877e113421a844f00be007400180410892012c2db84b3068616b2025c01d0006112432383ad009609042cb83750ae601342c5823e80830efc227805f008212cc162858a8083007402f806907a20f4c1d48003075a0efc227804d0e1e113421a845502a6007424e84a7010e097418784a309620e3c0d786db022900e611580028057017c1da802b000600741d683bf089e11dc01c844900820a14282403986de1b24040402b80be000c00e802b0d9200e4025850e8073090403b402b80d200e400e83bb00be0efc227842d00d20f4c09b83d1009e11040c1802b00ca052c23b402b8056000a034c05f00d20202015c6c3045a00aa040c2e30dbe12741d2859880d30f3c03b406585be0924297405f800608ac00e405183de1022025c1f308920aec38a80ad0b3d00e610a853a803b00742848039028200e401280808073139c1a3803905ae11da01cc37b0c5d009600e8615004a012c03180388097009400e83ab0dea0ed41df844f009612641d7870e8097007401283b5077e115c215804b089e1bd41d5837b009a0a4c17f80b908ed013638784ac80971bd425786a50b690096273801d0c2a0094031804b085e13d2025c003003a185401282e500c60f8c2c285190b360ed416983b3078201442d540258006009400e8031009a012c28381f9076a0eac1df844f00be1acc0c183950185017e2d9836509650136018801d09ea11b40268499076a0ebc14685d6809b11b41bd818b0a361102025c3850d59009601283470061010629a8485068614b201cc03109ea141412384e6806300742844025877600940318030804b0ed400e850909ea0104273401d803a17040f1802503ba000a012c01d004a078c031819f04ea00741c4803900960f0a012c01d004a078a025c4590836113c209815b09a9009600e819700bd007600e804d09b60c8c000834f000500760258063077602cc28d804d09b6012c191806300720c941eb8521003a009417785790b26174a012c3bb0a42000405880c501bd007627a85210002000c27f82c7004a0072028c29d05e10136025804d0006064436c404d8096024c000404b877600c40258003063e02ca025c039077600c40d0800109b6066c16d84d5098e11dc27a84df05aa0ed40a782890d1a197c078841080830a3415c403180621b24025850908ee139c16b806480730cf41b380ee806300c423686c909ea0dfc14685f6806300e40268003033a0a6401840398a2200e4020803900a2000c0c783b500d1014601c80c100020b6c01c83b500a202ec044827c80730134001819f09b602dc001819f064a0f5c19184db0062063c20481d70072037c0c08525011e0af40fd404d8002136c02685d08083012c1da846d07620eac33e844f00820f52060c2db00960ed423683b10e0502ee16d804b017501a602586f50c8e01a4060867c818711dc27e80bd0502175a060c44f00830f4c0a18040817b11dc16584fe81770ed41718703068e035a05bc521076a03bc23686c905c502ce1c383210cc60d5a058c57901de0a1c2e981430239007607783ab0166007427084b909ca02c40a184e2816713dc26084f104e6050c2e9401d876a0eac05980b1003a050c05b401d897a007426140b781de0eac2e983b704e613e2059c4f3097613ac274831303ce08f421340b18476159a04ac1f1031a0a3a049c3810db205f408c405180a2102203ec07d0275022605d80cd029e048a034c0690e05021e1d5828d04761b5a040c145092501f606e845c80ef0dd41714069821201961a3862e80af015c18482f280b700fc37440578d6a18f2028c1f50111013e16f814b0ab1012e1bc837706ea147a020c4850b1614e2012c1df03aa02c2005c3b5077d000e00780030016106421183e3004a19b40ab402588f2108a005c003004a012c02780630712078c36c817b00161abc0498040809f012c001805107c2013a028c00300c60202027c71f045d012e0258003009e0f8432e822e809f012c0fb80030db2) (ReplayFast.packedGroup 5 0x6c01a80310001006e0018150801b0004019802d0072009c31f803b00e217b404f801b020600941f0816b0056007c0b4808b0b92044c32182170122023c2f085ff00860fa40064025805a00ec06780248037006c01680390051006e000803b007e00b400d8045019e0f8403182a3006e17d2022c001006618fc088823902a100e60008063006b00b4067803b02a2009601986830049007e00083a7003e0f1a019c0010d3e000c018c3a703be0f1a017c3910a1900b600083df005a0a9c1e4402d80061a7c000829f00de000c0a8800f00ad00a627e82ed0a09009e01d867e804b01ac1794023838a137a010c1c909bd00760e584de80370acc17c4017858213fa005c21b08c100062888031003a0d1c00080250036132400b804f070a0ed41df844f08b2104c20d815a800300041a3842e80030d1c00d854902820dec1d5800b089e11441ea85e9000213fa00bc01b02a21a7c09680170c6100060108001092a009c1da807d0d4e105422883bf0cfa0cf438d858c8043009424a40198d3e0bca00bc695098d005602d84648027071c26f4011840a08ba006c09d00b9001e05f85d8800b001430080110b8e001c1308078800f00342ed80110b8e001430080350612001c0658301014618a42f580130382074c0ed86230072188412d804c80270014300830901e6001e0028601061200342ed80110b8e001c02180350116004c0228235045e00fc107821b0432087c0fe82eb0c461894316802302f20ff41fc840d083a07fc0f5862b06b60d74073802902ed004e0ed862103a6188c0b981df0c56070404580050c020c2400685db0022171c00c800d0bb600442e38007008600d41f983f5080e0fec0d580230c5a07f410f8232802300143428600801b00143008091000a180401a800d0b8e004c065830900f200b41158010802700342e380130c42001430080990142029c05285fd0c52187c104802d0c3a07f41008049020e18940ba8211006607a2008c0030191001601a80050d02171a002c0110bb6005c05a807b0c4e01a4314809b00ea011c03284370d3601bc028803b0c3e17f412a8623007202340178085000a070435b86750c4a0adc001814f099d00162fe861f0c5200843108015000a05c40be81390352189430d8421056e03a4214835b03d9008630f8007006a1114210840d07f61004010810701d604bc30e402f8c46005c01786210d6e01360b981a9084a0fdc00c402f849e1742008c017016a01ec31380690c52026c03a80470022019405780a90bfa01bc028802f00ce093c14c86b709bd00be01c862304aa187c01e803b002200d402a800502e201640d4840d0802)) (q (ReplayFast.packedGroup 4 0x2c1ce805b0452089c030400b8002001c1d38025001a0ca406d8005006600b40058017002a08942d286430c7a180c196807b0c8207642e4401780020ca40128007001605fc1d3800d0066007c0d383990bfe18ec31f82b7002d007e01280070016003419480db000a00cc00f832d005218f42f682590c7d00a6000800d02fe0e9c01681550156029400b80290ca2195c327860b03b201ec025401f8bf2196412c8654801700041d3800d0652036c0028033005a1c241cc8015003d001e006832901b600c40058006806300940068329006600c41ce803d0452089c038870b0c7d00c60068329026a0e72012c329004e0092015c3290081009e0068040804b003419480db006600b401282fb004e00ac02f864280570014196802b000f077c003402b806600b412f81d70c81009e000800d0652036c0028033005a0e9c00a86430e120cb40ea8640804b003419480db000a00b4012800b0b52009c015832d0062075432b403185fa0754329402b8caa0bf432c402780020e9c00680330056190c013860e805700041d3800d0652036c002832d03aa003401986410c1a009e052815480170ca40054025801a0ca406d8005006600b400386490b521c240ef8001000a0e9c2f882fd02aa029430383310c1d007e00285f10c92096422d400d801a) (ReplayFast.packedGroup 3 0x5800100060d4400680d90796074c19c4003800a006c01980030c6e0004019800f0b9200b4029822f002218e41018013004218f41e286408007001400d8033001e1724001802d004618e410d855f0dca01cc00c4005801a00cc00d80150c6e03640028003000e00b4229822f040e00cc2f086310012185a00ac00b003600cc00785c9000600b400e80230c7a18e413181b70dca0062005c50d000f001c00d800d0652036c00280330056190c384832d026619041aa86dd005d001e000800700c605440008329000e009c150800d01b6001401981d50e11001e0008329001a00cc0128007074e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11591 : (runProg 5 (evenMask 217) (s11591,get4 s11591 0) p11591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h89 h90 h94 h104 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u73 := (R u89 (R u74 (R u65 Z421 65) 74) 89)
  have u10 := (R u74 Z440 74)
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u89 (R u74 Z1317 74) 89) 90)
  have u82 := (R u90 (R u89 (R u74 Z1322 74) 89) 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u56 := (R (R (R (R (R Z5191 u20 20) u63 63) u84 84) u120 120) u127 127)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u27 := (R (R (R (R (R Z5101 u20 20) u63 63) u84 84) u91 91) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s11591 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u104 Z1954 104),Z3385,(R (R Z7413 u28 28) u92 92)⟩,⟨(R u29 Z609 29),(R u12 Z2252 12),Z4930,(R u29 Z609 29)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2487,(R (R Z5172 u20 20) u84 84),(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R Z1706 u105 105) u113 113),(R u126 Z2803 126),(R (R Z5737 u63 63) u127 127),(R (R Z1706 u105 105) u113 113)⟩⟩,⟨⟨(R Z268 u5 5),(R u71 Z2016 71),Z3644,(R (R Z7589 u28 28) u92 92)⟩,⟨(R u71 Z733 71),Z2276,Z5023,(R u71 Z733 71)⟩,⟨Z1182,(R (R (R Z2608 u82 82) u113 113) u122 122),Z5264,Z1182⟩,⟨Z1755,(R (R u56 (R Z2904 u40 40) 56) u64 64),Z5789,Z1755⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u57 Z2099 57),Z3805,(R (R Z7739 u28 28) u92 92)⟩,⟨Z798,(R (R Z2347 u105 105) u125 125),(R (R Z5068 u20 20) u84 84),Z798⟩,⟨(R u62 (R u29 Z1504 29) 62),Z2668,(R (R Z5597 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z1818,(R (R Z3094 u28 28) u64 64),(R (R Z6754 u28 28) u92 92),Z1818⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z2222,Z3874,Z7813⟩,⟨(R u29 Z1041 29),(R u126 Z2386 126),(R (R Z5138 u20 20) u84 84),(R u29 Z1041 29)⟩,⟨Z1640,Z2748,Z5678,Z1640⟩,⟨(R u104 Z1863 104),(R u126 Z3303 126),(R (R Z6992 u28 28) u92 92),(R u104 Z1863 104)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u104 Z1965 104),Z3489,(R (R Z7449 u28 28) u92 92)⟩,⟨(R (R (R Z650 u69 69) u73 73) u93 93),Z2256,Z4981,(R (R (R Z650 u69 69) u73 73) u93 93)⟩,⟨(R u7 Z1146 7),(R u104 Z2498 104),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),(R u7 Z1146 7)⟩,⟨Z1726,(R u126 Z2816 126),(R (R Z5749 u63 63) u127 127),Z1726⟩⟩,⟨⟨Z293,(R u71 Z2023 71),Z3663,(R (R Z7594 u28 28) u92 92)⟩,⟨(R u71 Z742 71),(R Z2290 u76 76),Z5036,(R u71 Z742 71)⟩,⟨Z1222,Z2613,Z5278,Z1222⟩,⟨(R Z1787 u3 3),(R (R u57 (R Z2948 u25 25) 57) u61 61),(R (R Z5801 u63 63) u127 127),(R Z1787 u3 3)⟩⟩,⟨⟨(R u7 Z340 7),(R Z2159 u10 10),Z3837,(R (R Z7751 u28 28) u92 92)⟩,⟨(R Z805 u76 76),(R u62 Z2356 62),(R (R Z5116 u20 20) u84 84),(R Z805 u76 76)⟩,⟨(R u62 Z1516 62),(R u56 Z2678 56),(R (R Z5616 u63 63) u127 127),(R u62 Z1516 62)⟩,⟨Z1828,(R (R (R Z3120 u92 92) u122 122) u123 123),(R (R Z6839 u28 28) u92 92),Z1828⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z2240 u123 123),(R (R Z4904 u20 20) u84 84),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R u126 Z2393 126),(R (R Z5148 u20 20) u84 84),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z2770 u113 113) u125 125),(R (R Z5692 u63 63) u127 127),(R (R Z1654 u92 92) u94 94)⟩,⟨(R Z1893 u5 5),Z3320,(R (R Z7192 u28 28) u92 92),(R Z1893 u5 5)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u7 Z1992 7),Z3589,Z7484⟩,⟨(R u74 Z689 74),(R u12 Z2260 12),Z4985,(R u74 Z689 74)⟩,⟨(R u71 Z1163 71),(R u57 Z2512 57),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R u71 Z1163 71)⟩,⟨Z1741,(R u56 Z2826 56),(R (R Z5760 u63 63) u127 127),Z1741⟩⟩,⟨⟨(R Z297 u69 69),(R (R u104 Z2079 104) u120 120),Z3713,(R (R Z7688 u28 28) u92 92)⟩,⟨(R u71 Z749 71),(R Z2294 u76 76),(R (R Z5050 u63 63) u127 127),(R u71 Z749 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2632,Z5292,(R (R Z1233 u84 84) u120 120)⟩,⟨Z1802,(R u57 Z3020 57),(R (R Z5827 u63 63) u127 127),Z1802⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R u74 Z2180 74),Z3860,(R (R Z7763 u28 28) u92 92)⟩,⟨(R Z810 u76 76),(R u62 Z2364 62),(R (R Z5120 u20 20) u84 84),(R Z810 u76 76)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z2700,(R (R Z5637 u63 63) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u104 Z1845 104),(R u62 Z3192 62),Z6859,(R u104 Z1845 104)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z2244,(R (R Z4912 u20 20) u84 84),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨Z1080,Z2429,(R (R Z5152 u20 20) u84 84),Z1080⟩,⟨Z1659,(R u62 Z2780 62),Z5700,Z1659⟩,⟨Z1903,Z3337,(R (R Z7250 u28 28) u92 92),Z1903⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u104 (R u71 Z2007 71) 104),Z3616,(R Z7562 u82 82)⟩,⟨Z705,Z2270,(R (R Z5011 u63 63) u127 127),Z705⟩,⟨(R u71 Z1171 71),Z2581,Z5241,(R u71 Z1171 71)⟩,⟨Z1749,(R (R Z2873 u120 120) u127 127),(R (R Z5773 u63 63) u127 127),Z1749⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z2086 57),Z3763,(R (R Z7734 u28 28) u92 92)⟩,⟨(R u12 Z771 12),Z2336,(R (R Z5062 u20 20) u84 84),(R u12 Z771 12)⟩,⟨(R u29 Z1461 29),(R (R Z2663 u113 113) u123 123),(R (R Z5302 u63 63) u127 127),(R u29 Z1461 29)⟩,⟨(R Z1813 u67 67),(R u57 (R u27 Z3034 27) 57),(R (R Z5852 u63 63) u127 127),(R Z1813 u67 67)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z2196,Z3864,(R (R Z7767 u28 28) u92 92)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),(R u126 Z2377 126),(R (R Z5128 u20 20) u84 84),(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91)⟩,⟨Z1606,(R (R Z2718 u84 84) u120 120),Z5665,Z1606⟩,⟨Z1854,(R u126 Z3202 126),(R Z6957 u82 82),Z1854⟩⟩,⟨⟨(R u12 Z555 12),Z2248,Z4924,(R u12 Z555 12)⟩,⟨Z1118,(R Z2451 u127 127),(R (R Z5161 u20 20) u84 84),Z1118⟩,⟨(R u1 Z1672 1),(R u62 (R u56 Z2787 56) 62),(R (R Z5716 u63 63) u127 127),(R u1 Z1672 1)⟩,⟨(R Z1920 u69 69),Z3372,(R (R Z7256 u28 28) u92 92),(R Z1920 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u104 Z1961 104),Z3437,(R (R Z7444 u28 28) u92 92)⟩,⟨(R Z621 u5 5),Z2253,Z4931,(R Z621 u5 5)⟩,⟨Z1129,Z2493,(R (R Z5173 u20 20) u84 84),Z1129⟩,⟨Z1712,(R u126 Z2806 126),Z5739,Z1712⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z2018 71),Z3645,(R (R Z7590 u28 28) u92 92)⟩,⟨(R u71 Z736 71),Z2279,(R (R Z5028 u63 63) u127 127),(R u71 Z736 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z2610 u82 82) u113 113) u122 122),Z5268,(R u56 Z1197 56)⟩,⟨Z1759,(R u57 Z2939 57),(R (R Z5795 u63 63) u127 127),Z1759⟩⟩,⟨⟨(R u7 Z335 7),Z2105,Z3829,(R (R Z7740 u28 28) u92 92)⟩,⟨Z799,Z2348,(R (R Z5069 u20 20) u84 84),Z799⟩,⟨(R u62 (R u29 Z1509 29) 62),(R u56 Z2671 56),Z5600,(R u62 (R u29 Z1509 29) 62)⟩,⟨Z1821,(R (R Z3097 u28 28) u64 64),(R (R Z6769 u28 28) u92 92),Z1821⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z2224,Z3875,Z7828⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R u126 Z2388 126),(R (R Z5142 u20 20) u84 84),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨Z1642,Z2761,(R (R Z5679 u63 63) u127 127),Z1642⟩,⟨Z1864,(R u126 Z3306 126),(R (R Z6997 u28 28) u92 92),Z1864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u104 Z1966 104),Z3500,(R (R Z7450 u28 28) u92 92)⟩,⟨Z652,(R u12 Z2257 12),Z4982,Z652⟩,⟨(R u7 Z1149 7),(R u104 Z2500 104),(R (R Z5183 u20 20) u84 84),(R u7 Z1149 7)⟩,⟨Z1729,(R u126 Z2818 126),Z5754,Z1729⟩⟩,⟨⟨(R Z294 u69 69),(R u104 Z2067 104),Z3706,(R (R Z7595 u28 28) u92 92)⟩,⟨(R u71 Z745 71),(R Z2291 u76 76),Z5038,(R u71 Z745 71)⟩,⟨(R Z1229 u84 84),Z2619,Z5279,(R Z1229 u84 84)⟩,⟨(R Z1788 u3 3),(R u62 (R u57 Z2966 57) 62),(R (R Z5806 u63 63) u127 127),(R Z1788 u3 3)⟩⟩,⟨⟨(R u71 Z361 71),(R Z2162 u10 10),Z3854,(R (R Z7752 u28 28) u92 92)⟩,⟨(R Z806 u76 76),(R u62 Z2358 62),(R (R Z5117 u20 20) u84 84),(R Z806 u76 76)⟩,⟨(R u62 Z1520 62),(R u56 Z2683 56),Z5617,(R u62 Z1520 62)⟩,⟨Z1833,(R (R (R Z3121 u92 92) u122 122) u123 123),(R (R Z6844 u28 28) u92 92),Z1833⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91),(R (R Z2241 u105 105) u123 123),(R (R Z4908 u20 20) u84 84),(R (R (R (R Z540 u67 67) u73 73) u76 76) u91 91)⟩,⟨Z1076,(R u126 Z2394 126),(R (R Z5149 u20 20) u84 84),Z1076⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z2771 u113 113) u125 125),Z5693,(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z1894 u5 5),Z3327,(R (R Z7217 u28 28) u92 92),(R Z1894 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u7 Z1995 7),Z3591,(R Z7510 u82 82)⟩,⟨(R u74 Z691 74),(R u12 Z2261 12),(R (R Z4990 u63 63) u127 127),(R u74 Z691 74)⟩,⟨(R u71 Z1165 71),(R u57 Z2518 57),Z5237,(R u71 Z1165 71)⟩,⟨Z1743,Z2863,Z5768,Z1743⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R u104 Z2080 104) u120 120),Z3715,(R (R Z7693 u28 28) u92 92)⟩,⟨(R u71 Z751 71),Z2295,(R (R Z5053 u63 63) u127 127),(R u71 Z751 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z2645,Z5296,(R (R Z1234 u84 84) u120 120)⟩,⟨Z1803,(R u57 Z3021 57),(R (R Z5834 u63 63) u127 127),Z1803⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z2183 u105 105) u122 122),Z3861,(R (R Z7764 u28 28) u92 92)⟩,⟨(R u1 Z814 1),(R u62 Z2365 62),(R (R Z5121 u20 20) u84 84),(R u1 Z814 1)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z2713 u120 120),(R (R Z5642 u63 63) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u104 Z1849 104),(R u62 Z3193 62),Z6865,(R u104 Z1849 104)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u91 91),Z2245,(R (R Z4913 u20 20) u84 84),(R (R (R Z545 u67 67) u73 73) u91 91)⟩,⟨Z1082,Z2440,(R (R Z5153 u20 20) u84 84),Z1082⟩,⟨(R u1 Z1663 1),(R u62 Z2781 62),(R (R Z5701 u63 63) u127 127),(R u1 Z1663 1)⟩,⟨Z1905,Z3351,(R (R Z7253 u28 28) u92 92),Z1905⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u104 (R u71 Z2010 71) 104),Z3619,(R (R Z7568 u28 28) u92 92)⟩,⟨(R u7 Z714 7),Z2271,Z5015,(R u7 Z714 7)⟩,⟨(R u71 Z1172 71),Z2582,Z5248,(R u71 Z1172 71)⟩,⟨Z1750,(R (R Z2875 u120 120) u127 127),(R (R Z5778 u63 63) u127 127),Z1750⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z2089 57),Z3776,(R (R Z7735 u28 28) u92 92)⟩,⟨(R u12 Z777 12),(R (R Z2342 u105 105) u125 125),(R (R Z5063 u20 20) u84 84),(R u12 Z777 12)⟩,⟨(R (R u29 (R Z1469 u25 25) 29) u61 61),(R (R Z2665 u113 113) u123 123),(R (R Z5309 u63 63) u127 127),(R (R u29 (R Z1469 u25 25) 29) u61 61)⟩,⟨(R Z1814 u67 67),Z3071,Z5855,(R Z1814 u67 67)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z2207,Z3866,(R (R Z7768 u28 28) u92 92)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 Z2380 126),(R (R Z5132 u20 20) u84 84),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1628 u28 28) u64 64),Z2719,Z5670,(R (R Z1628 u28 28) u64 64)⟩,⟨(R u104 Z1855 104),(R u126 Z3207 126),(R (R Z6961 u28 28) u92 92),(R u104 Z1855 104)⟩⟩,⟨⟨(R u12 Z564 12),(R u12 Z2249 12),Z4926,(R u12 Z564 12)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z2452 u127 127),(R (R Z5163 u20 20) u84 84),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u65 Z1689 65),(R u62 Z2789 62),Z5726,(R u65 Z1689 65)⟩,⟨(R Z1921 u69 69),Z3373,Z7288,(R Z1921 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R u104 Z1962 104),Z3439,(R (R Z7445 u28 28) u92 92)⟩,⟨Z629,Z2254,(R (R Z4936 u63 63) u127 127),Z629⟩,⟨(R u7 Z1135 7),(R u104 Z2495 104),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u7 Z1135 7)⟩,⟨Z1723,(R u126 Z2807 126),(R (R Z5742 u63 63) u127 127),Z1723⟩⟩,⟨⟨Z288,(R u71 Z2021 71),Z3651,(R (R Z7591 u28 28) u92 92)⟩,⟨(R u71 Z739 71),Z2280,Z5030,(R u71 Z739 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z2611 u82 82) u113 113) u122 122),Z5270,(R Z1203 u20 20)⟩,⟨Z1761,(R u57 Z2940 57),Z5796,Z1761⟩⟩,⟨⟨(R u7 Z337 7),Z2141,Z3833,(R (R Z7746 u28 28) u92 92)⟩,⟨Z800,(R u62 Z2351 62),(R (R Z5071 u20 20) u84 84),Z800⟩,⟨(R u62 (R u29 Z1510 29) 62),(R u56 Z2672 56),Z5601,(R u62 (R u29 Z1510 29) 62)⟩,⟨Z1822,Z3114,(R (R Z6783 u28 28) u92 92),Z1822⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z2236 u105 105) u123 123),Z3876,Z7849⟩,⟨(R (R Z1072 u69 69) u81 81),(R u126 Z2390 126),(R (R Z5144 u20 20) u84 84),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1652,(R (R Z2766 u113 113) u125 125),(R (R Z5686 u63 63) u127 127),Z1652⟩,⟨Z1871,(R (R Z3315 u120 120) u127 127),Z7032,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1975,Z3546,(R (R Z7451 u28 28) u92 92)⟩,⟨Z654,(R u12 Z2258 12),Z4983,Z654⟩,⟨(R u71 Z1158 71),Z2503,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u71 Z1158 71)⟩,⟨Z1739,(R Z2821 u120 120),Z5755,Z1739⟩⟩,⟨⟨(R Z295 u69 69),(R u104 Z2069 104),Z3708,(R (R Z7596 u28 28) u92 92)⟩,⟨(R u71 Z746 71),(R Z2292 u76 76),(R (R Z5041 u63 63) u127 127),(R u71 Z746 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2620,(R (R Z5284 u63 63) u127 127),(R (R Z1230 u84 84) u120 120)⟩,⟨Z1793,(R u62 (R u57 Z2970 57) 62),(R (R Z5813 u63 63) u127 127),Z1793⟩⟩,⟨⟨(R u71 Z362 71),(R u74 Z2175 74),Z3858,(R (R Z7753 u28 28) u92 92)⟩,⟨(R Z807 u76 76),(R u62 Z2360 62),(R (R Z5118 u20 20) u84 84),(R Z807 u76 76)⟩,⟨Z1553,Z2694,Z5618,Z1553⟩,⟨Z1834,(R (R Z3123 u92 92) u122 122),(R (R Z6845 u28 28) u92 92),Z1834⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z2242,(R (R Z4910 u20 20) u84 84),(R (R (R Z541 u67 67) u73 73) u76 76)⟩,⟨Z1077,Z2402,(R (R Z5150 u20 20) u84 84),Z1077⟩,⟨(R Z1656 u94 94),(R u62 (R u56 Z2774 56) 62),Z5696,(R Z1656 u94 94)⟩,⟨(R Z1897 u5 5),Z3333,(R (R Z7248 u28 28) u92 92),(R Z1897 u5 5)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u7 Z1996 7),Z3593,(R Z7520 u82 82)⟩,⟨(R u74 Z696 74),(R u12 Z2262 12),Z5006,(R u74 Z696 74)⟩,⟨(R u71 Z1167 71),(R u57 Z2524 57),Z5238,(R u71 Z1167 71)⟩,⟨Z1744,Z2864,Z5769,Z1744⟩⟩,⟨⟨(R u71 Z320 71),(R (R u104 Z2081 104) u120 120),Z3716,Z7728⟩,⟨Z758,Z2302,(R (R Z5056 u63 63) u127 127),Z758⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z2660 u113 113) u123 123),(R (R Z5297 u63 63) u127 127),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z1805,(R u57 (R u27 Z3022 27) 57),(R (R Z5842 u63 63) u127 127),Z1805⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z2189,Z3862,(R (R Z7765 u28 28) u92 92)⟩,⟨(R (R Z885 u20 20) u26 26),(R u62 Z2367 62),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z2715 u84 84) u120 120),(R (R Z5662 u63 63) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u104 Z1850 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6879,(R u104 Z1850 104)⟩⟩,⟨⟨(R u12 Z551 12),(R u12 Z2246 12),(R (R Z4916 u20 20) u84 84),(R u12 Z551 12)⟩,⟨Z1088,(R Z2448 u127 127),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),Z1088⟩,⟨(R u1 Z1666 1),(R u62 (R u56 Z2783 56) 62),(R (R Z5704 u63 63) u127 127),(R u1 Z1666 1)⟩,⟨Z1914,Z3352,(R (R Z7254 u28 28) u92 92),Z1914⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u104 (R u71 Z2012 71) 104),Z3620,(R (R Z7578 u28 28) u92 92)⟩,⟨(R u7 Z716 7),Z2273,(R (R Z5020 u63 63) u127 127),(R u7 Z716 7)⟩,⟨(R u71 Z1174 71),Z2598,Z5260,(R u71 Z1174 71)⟩,⟨Z1752,(R (R Z2876 u120 120) u127 127),(R (R Z5785 u63 63) u127 127),Z1752⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z2095 57),Z3782,(R (R Z7737 u28 28) u92 92)⟩,⟨Z787,(R (R Z2344 u105 105) u125 125),(R (R Z5064 u20 20) u84 84),Z787⟩,⟨(R (R u29 (R Z1470 u25 25) 29) u61 61),Z2666,Z5589,(R (R u29 (R Z1470 u25 25) 29) u61 61)⟩,⟨(R Z1816 u67 67),(R Z3092 u64 64),(R (R Z5859 u63 63) u127 127),(R Z1816 u67 67)⟩⟩,⟨⟨(R u1 Z398 1),Z2212,Z3868,Z7799⟩,⟨Z1023,(R u126 Z2382 126),(R (R Z5136 u20 20) u84 84),Z1023⟩,⟨(R (R Z1629 u28 28) u64 64),Z2735,(R (R Z5671 u63 63) u127 127),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u104 Z1856 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6980,(R u104 Z1856 104)⟩⟩,⟨⟨(R (R u12 (R Z569 u10 10) 12) u28 28),Z2250,Z4928,(R (R u12 (R Z569 u10 10) 12) u28 28)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2461,(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u65 Z1692 65),(R u62 Z2790 62),Z5732,(R u65 Z1692 65)⟩,⟨Z1924,Z3375,(R (R Z7322 u28 28) u92 92),Z1924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u104 Z1963 104),Z3443,(R (R Z7446 u28 28) u92 92)⟩,⟨(R (R (R Z646 u69 69) u73 73) u93 93),(R u12 Z2255 12),Z4980,(R (R (R Z646 u69 69) u73 73) u93 93)⟩,⟨(R u7 Z1137 7),(R u104 Z2497 104),(R (R Z5181 u20 20) u84 84),(R u7 Z1137 7)⟩,⟨Z1724,(R u126 Z2815 126),Z5743,Z1724⟩⟩,⟨⟨Z292,(R u71 Z2022 71),Z3661,(R (R Z7593 u28 28) u92 92)⟩,⟨(R u71 Z740 71),Z2285,(R (R Z5035 u63 63) u127 127),(R u71 Z740 71)⟩,⟨Z1210,(R (R Z2612 u82 82) u122 122),Z5275,Z1210⟩,⟨Z1764,(R u57 Z2945 57),Z5800,Z1764⟩⟩,⟨⟨(R u7 Z339 7),Z2157,Z3835,(R (R Z7750 u28 28) u92 92)⟩,⟨Z804,(R u62 Z2354 62),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),Z804⟩,⟨(R u62 Z1515 62),(R u56 Z2677 56),Z5602,(R u62 Z1515 62)⟩,⟨Z1827,(R (R (R Z3119 u92 92) u122 122) u123 123),(R (R Z6808 u28 28) u92 92),Z1827⟩⟩,⟨⟨(R (R u74 (R Z488 u73 73) 74) u76 76),(R (R Z2239 u105 105) u123 123),Z3881,(R (R u74 (R Z488 u73 73) 74) u76 76)⟩,⟨(R (R Z1073 u69 69) u93 93),(R u126 Z2391 126),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z2767 u113 113) u125 125),Z5691,(R (R Z1653 u92 92) u94 94)⟩,⟨Z1879,Z3319,(R (R Z7178 u28 28) u92 92),Z1879⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1977,Z3572,(R (R Z7452 u28 28) u92 92)⟩,⟨(R u74 Z679 74),Z2259,Z4984,(R u74 Z679 74)⟩,⟨(R u71 Z1161 71),(R u57 Z2509 57),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R u71 Z1161 71)⟩,⟨Z1740,Z2825,Z5759,Z1740⟩⟩,⟨⟨(R Z296 u69 69),(R (R u104 Z2077 104) u120 120),Z3710,Z7641⟩,⟨(R u71 Z748 71),(R Z2293 u76 76),(R (R Z5046 u63 63) u127 127),(R u71 Z748 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2623,(R (R Z5291 u63 63) u127 127),(R (R Z1231 u84 84) u120 120)⟩,⟨Z1799,(R u62 (R u57 Z2971 57) 62),(R (R Z5822 u63 63) u127 127),Z1799⟩⟩,⟨⟨(R u71 Z363 71),(R u74 Z2177 74),Z3859,(R (R Z7756 u28 28) u92 92)⟩,⟨(R Z809 u76 76),(R u62 Z2362 62),(R (R Z5119 u20 20) u84 84),(R Z809 u76 76)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z2695,Z5619,(R u29 (R u27 Z1554 27) 29)⟩,⟨Z1838,(R u62 Z3191 62),(R (R Z6846 u28 28) u92 92),Z1838⟩⟩,⟨⟨(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91),Z2243,(R (R Z4911 u20 20) u84 84),(R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91)⟩,⟨Z1079,Z2428,(R (R Z5151 u20 20) u84 84),Z1079⟩,⟨(R (R Z1658 u92 92) u94 94),(R u62 Z2777 62),(R (R Z5697 u63 63) u127 127),(R (R Z1658 u92 92) u94 94)⟩,⟨Z1902,Z3335,(R (R Z7249 u28 28) u92 92),Z1902⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1997 7),Z3613,(R (R (R Z7522 u28 28) u82 82) u92 92)⟩,⟨(R Z702 u94 94),Z2269,Z5008,(R Z702 u94 94)⟩,⟨(R u71 Z1169 71),Z2560,Z5240,(R u71 Z1169 71)⟩,⟨Z1746,(R (R Z2872 u120 120) u127 127),Z5772,Z1746⟩⟩,⟨⟨(R u71 Z321 71),(R (R u104 Z2082 104) u120 120),Z3762,(R (R Z7733 u28 28) u92 92)⟩,⟨(R u12 Z770 12),Z2310,(R (R Z5060 u20 20) u84 84),(R u12 Z770 12)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z2661 u113 113) u123 123),Z5299,(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z1808,(R u57 (R u27 Z3033 27) 57),(R (R Z5849 u63 63) u127 127),Z1808⟩⟩,⟨⟨(R u71 Z368 71),Z2194,Z3863,(R (R Z7766 u28 28) u92 92)⟩,⟨(R (R Z940 u3 3) u20 20),(R u62 Z2368 62),(R (R Z5127 u20 20) u84 84),(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R Z2717 u84 84) u120 120),Z5663,(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z1852,(R u126 Z3201 126),(R (R Z6907 u28 28) u92 92),Z1852⟩⟩,⟨⟨(R u12 Z553 12),Z2247,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u12 Z553 12)⟩,⟨Z1105,(R Z2450 u127 127),(R (R Z5160 u20 20) u84 84),Z1105⟩,⟨(R u1 Z1668 1),(R u62 (R u56 Z2786 56) 62),(R (R Z5707 u63 63) u127 127),(R u1 Z1668 1)⟩,⟨(R Z1919 u69 69),Z3359,(R (R Z7255 u28 28) u92 92),(R Z1919 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u104 (R u71 Z2013 71) 104),Z3642,(R (R Z7588 u28 28) u92 92)⟩,⟨(R u7 Z723 7),Z2274,Z5022,(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),(R (R Z2607 u113 113) u122 122),Z5262,(R u71 Z1175 71)⟩,⟨Z1754,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R Z5788 u63 63) u127 127),Z1754⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z2097 57),Z3803,(R (R Z7738 u28 28) u92 92)⟩,⟨Z794,(R (R Z2346 u105 105) u125 125),(R (R Z5065 u20 20) u84 84),Z794⟩,⟨(R (R u29 (R Z1472 u25 25) 29) u61 61),(R u56 Z2667 56),Z5591,(R (R u29 (R Z1472 u25 25) 29) u61 61)⟩,⟨(R Z1817 u67 67),(R (R Z3093 u28 28) u64 64),(R (R Z5865 u63 63) u127 127),(R Z1817 u67 67)⟩⟩,⟨⟨(R u1 Z405 1),Z2220,Z3873,Z7801⟩,⟨(R u29 Z1032 29),(R u126 Z2384 126),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127),(R u29 Z1032 29)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z2744 u61 61),Z5673,(R (R Z1632 u28 28) u64 64)⟩,⟨(R u104 Z1861 104),(R u126 Z3302 126),Z6990,(R u104 Z1861 104)⟩⟩,⟨⟨Z599,(R u12 Z2251 12),Z4929,Z599⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z2480 u40 40) u64 64),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u65 Z1698 65),(R u62 Z2792 62),Z5734,(R u65 Z1698 65)⟩,⟨(R u104 Z1951 104),Z3384,(R (R Z7353 u28 28) u92 92),(R u104 Z1951 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11591 ok11591)
