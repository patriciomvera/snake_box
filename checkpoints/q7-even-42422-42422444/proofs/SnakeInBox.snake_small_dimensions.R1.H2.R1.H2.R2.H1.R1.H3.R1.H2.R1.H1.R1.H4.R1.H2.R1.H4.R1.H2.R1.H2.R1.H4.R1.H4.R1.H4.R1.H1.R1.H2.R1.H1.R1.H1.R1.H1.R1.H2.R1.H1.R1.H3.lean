import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s42415 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8121147497) (lf 7969759128750899150860) (lf 155653)) (node (lf 4362346527) (lf 819754097288069172) (lf 8560262136579375169606) (lf 4362346527)) (node (lf 1107989974220161174) (lf 7527082324569524437036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 1035933474257322048) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 614411) (lf 3277089) (lf 7674539171474529533974) (lf 614411)) (node (lf 88859811120685952419553286) (lf 14228185172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12953575607) (lf 1008900881242652716) (lf 12953575607) (lf 12953575607)) (node (lf 123710025212121) (lf 8265105227498765598796) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1204243) (lf 3490133) (lf 7453340374375221149722) (lf 1204243)) (node (lf 8633913991695816810634) (lf 136348770959450) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 98962758123572) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905372803303) (lf 1103463281961631756) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1269787) (lf 3539325) (lf 7969876236634862157862) (lf 1269787)) (node (lf 106114751783085) (lf 116558702215196) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192721) (lf 1080963973643976758) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138928) (lf 8781325793804024987656) (lf 1657386792662138928) (lf 1657386792662138928)))) (node (node (node (lf 1597579) (lf 16510730462) (lf 6272568606372032331796) (lf 1597579)) (node (lf 864779649745649808) (lf 1008905281637974068) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8120705077) (lf 819749696892747820) (lf 8120705077) (lf 8120705077)) (node (lf 123709622509781) (lf 117661435084876) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112710479093893) (lf 3522861) (lf 7969732112650693017622) (lf 112710479093893)) (node (lf 26940786663433) (lf 15704612970) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953567408) (lf 819754094939258932) (lf 12953567408) (lf 12953567408)) (node (lf 7181475939) (lf 1008922871475208276) (lf 7181475939) (lf 7181475939))) (node (node (lf 5704491029) (lf 3514795) (lf 8560036935707285307424) (lf 5704491029)) (node (lf 97318390292645) (lf 1117024658043895920) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 9150666023434607001652) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245347) (lf 1103492970520854566) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 8560081977201117233194) (lf 1286173)) (node (lf 8855301943827497320592) (lf 1053928081826021404) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898653840) (lf 117660227125306) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367650955440) (lf 6494001586253917896712) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7305631310497920057364) (lf 9463472261)) (node (lf 15235080355) (lf 1116992772206690358) (lf 15235080355) (lf 15235080355)) (node (lf 11584834534455804051482) (lf 112161729380396) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 14362034262) (lf 15101305045) (lf 15101305045))) (node (node (lf 1302667) (lf 3211583) (lf 7453367393773962166294) (lf 1302667)) (node (lf 97318121824393) (lf 1117004867103031372) (lf 97318121824393) (lf 97318121824393)) (node (lf 14161633475) (lf 864790091213045812) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1053959967663226966) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957683957892) (lf 3539307) (lf 7969903254934091546656) (lf 7822230220957683957892)) (node (lf 3288719403) (lf 98966515908636) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 117659958689846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 6124949611188743929864) (lf 16175177901) (lf 16175177901))) (node (node (lf 121506572230805) (lf 11275427880) (lf 7453367408067613327408) (lf 121506572230805)) (node (lf 12282388643) (lf 7896026211044618059816) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 9150639005135377612858) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1237127) (lf 3326223) (lf 7453367392674450538516) (lf 1237127)) (node (lf 99517413499043) (lf 954868683447631936) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575925) (lf 954857685043019820) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 131956428636256) (lf 15101321431) (lf 15101321431))) (node (node (lf 3288473609) (lf 3227975) (lf 8560262110191096102934) (lf 3288473609)) (node (lf 58827831877675) (lf 117657073123414) (lf 58827831877675) (lf 58827831877675)) (node (lf 116561454579844) (lf 9150503893848021368884) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394310) (lf 1117019159478976602) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5972877333) (lf 3539315) (lf 7969876235535350530084) (lf 5972877333)) (node (lf 16040452267) (lf 7084387479601361141788) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 954863183272247350) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 7969660047360073564168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 4228112411) (lf 11543085067) (lf 8560226103384309628990) (lf 4228112411)) (node (lf 134152566636692) (lf 11275108392) (lf 134152566636692) (lf 134152566636692)) (node (lf 65427317907527) (lf 7896161332227578953792) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 7231799293808627335180) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905708437720) (lf 8560081960708442816524) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 864790093830291508) (lf 8560262138778398425162) (lf 53330676293661)) (node (lf 4362526773) (lf 8264952087519248678956) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 1008911876358930496) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1663115) (lf 3211559) (lf 7231844335302459260950) (lf 1663115)) (node (lf 127005875298467) (lf 14362435670) (lf 127005875298467) (lf 127005875298467)) (node (lf 12819325103) (lf 8634112148975479734316) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 9150593979034708475980) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403094675) (lf 3424599) (lf 7969885237237047148570) (lf 10403094675)) (node (lf 33538393350187) (lf 126453166162020) (lf 33538393350187) (lf 33538393350187)) (node (lf 58829979607107) (lf 1116991671688183860) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355549880550) (lf 1103489670777962516) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 50031738740763) (lf 756690508633669660) (lf 7674755353052736733222) (lf 50031738740763)) (node (lf 132504104607919) (lf 10469802012) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085573325) (lf 8855446061760190873654) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107217) (lf 6125039683181291503624) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 7158066364012550996100) (lf 135255903944894) (lf 7674521155976508391444) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 1053941278180196404) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 532521) (lf 102266124582956) (lf 532521) (lf 532521)) (node (lf 1117015867454570708) (lf 126457528238156) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 7526974222789667537028) (lf 3309873) (lf 7674593214670058078230) (lf 7526974222789667537028)) (node (lf 57727112241161) (lf 16644104312) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 9150404814656219037748) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 1117009263874310228) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980840616371454885892) (lf 3457381) (lf 7453277327278972731424) (lf 83418980840616371454885892)) (node (lf 130303739125925) (lf 92369446043676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061920104460) (lf 7527136373262611120182) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 1103492971191943216) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 15944730714125) (lf 1080949681536499740) (lf 8560172049193664806954) (lf 15944730714125)) (node (lf 3959857203) (lf 9150620974244193681436) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 126456320278586) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 7674593206973476683784) (lf 974947) (lf 974947)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 8191075026037589147668) (lf 10000375941)) (node (lf 1351717) (lf 12483387450) (lf 1351717) (lf 1351717)) (node (lf 105015911276699) (lf 123156845821996) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832803997) (lf 128657222615126) (lf 14832803997) (lf 14832803997))) (node (node (lf 1433735) (lf 3350935) (lf 8560172038198548529174) (lf 1433735)) (node (lf 128104984289445) (lf 1035944471856726100) (lf 128104984289445) (lf 128104984289445)) (node (lf 55530505150531) (lf 9150449850652492824628) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365639) (lf 9150639020528540401750) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3691241495) (lf 3342703) (lf 8560262115688654241824) (lf 3691241495)) (node (lf 3154468903) (lf 810733700873879580) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 126456051843126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 7453115184498247565320) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 121506840682637) (lf 1035920282600914984) (lf 7969903263730184568880) (lf 121506840682637)) (node (lf 6863008549520194945170) (lf 105564391079976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486509076) (lf 12885639232) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 8781559980984648679432) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2751602697) (lf 3162395) (lf 7969903248337021779988) (lf 2751602697)) (node (lf 810742502202319010) (lf 105562445217856) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4094074909) (lf 9150539918246993887276) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 16107044964) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219409) (lf 3162443) (lf 6125039693076896153626) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 1080981567642140758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664488512300269574) (lf 954862083760619572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 1053965465221365856) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972877321) (lf 3424633) (lf 8781559996377811468324) (lf 5972877321)) (node (lf 1450033) (lf 837755299309240348) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 16040943847) (lf 5903633718300100444168) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375858207) (lf 963864887317676076) (lf 7674755369545411149892) (lf 6375858207)) (node (lf 4228309031) (lf 136350717116456) (lf 4228309031) (lf 4228309031)) (node (lf 122610110882003) (lf 8486457142587358347328) (lf 122610110882003) (lf 122610110882003)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1335429) (lf 25502318652) (lf 7969903243938975268876) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 918833289358835764) (lf 8781695132953935151192) (lf 87046201075363972919820304)) (node (lf 4362526761) (lf 9150395803058917769260) (lf 4362526761) (lf 4362526761)) (node (lf 5973401685) (lf 9150593972437638709312) (lf 5973401685) (lf 5973401685))) (node (node (lf 42334217805837) (lf 3326247) (lf 8191075027137100775446) (lf 42334217805837)) (node (lf 8486322024707362447494) (lf 15033524320) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7084410014100092207262) (lf 9150666019036560490540) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709622460577) (lf 8265105231896812109908) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14161207443) (lf 3473755) (lf 8191264180520473935898) (lf 14161207443)) (node (lf 33538124898317) (lf 136348770959460) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206509478091) (lf 9150593965840568942644) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880488) (lf 1103503964429336596) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 85232590957989897410068490) (lf 10469212167) (lf 8191291208715307974694) (lf 85232590957989897410068490)) (node (lf 132504104607917) (lf 136349911810076) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085556881) (lf 8855473083357955145782) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 7674566185375712411656) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 6051225691885624573972) (lf 2483101701)) (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (node (lf 1531963) (lf 7896071249239915102252) (lf 1531963) (lf 1531963)) (node (lf 136354476007636) (lf 117661971955796) (lf 136354476007636) (lf 136354476007636))) (node (node (lf 385041) (lf 3506485) (lf 7674611229068567592982) (lf 385041)) (node (lf 57727112224777) (lf 963882479772155980) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033746499) (lf 837768493448773684) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 9150666041026793046100) (lf 15772442787) (lf 15772442787))) (node (node (lf 99516339626117) (lf 3408231) (lf 8560145022098342395936) (lf 99516339626117)) (node (lf 130304007577741) (lf 9150341751067296202780) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 8265006136212335362102) (lf 121509793849485) (lf 121509793849485)) (node (lf 1071986469458690218) (lf 1103500669249847366) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10478020867438799962132) (lf 810740300963545128) (lf 7969903260431649685546) (lf 10478020867438799962132)) (node (lf 3691405331) (lf 8264916056523206393896) (lf 3691405331) (lf 3691405331)) (node (lf 14430150867) (lf 8634031091878768312378) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7453277314084833198088) (lf 811059) (lf 811059)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 7305649324896429572116) (lf 13221666949)) (node (lf 55528357437477) (lf 102263910334522) (lf 55528357437477) (lf 55528357437477)) (node (lf 104466155454618) (lf 131952938975276) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 819290) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695919) (lf 3522881) (lf 7969885235038023893014) (lf 1695919)) (node (lf 1044931881915957412) (lf 1080980467862077524) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 55530505150469) (lf 12080332852) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118798918) (lf 1080987063388209242) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 819742003734659206) (lf 3482023) (lf 8560036937906308562980) (lf 819742003734659206)) (node (lf 7449468967) (lf 8633886960198017777692) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 7822338321638029361206) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 5903624711100845686792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 990879889489084556) (lf 810742499986800684) (lf 7453367415764194721854) (lf 990879889489084556)) (node (lf 4094074917) (lf 864783494143279144) (lf 4094074917) (lf 4094074917)) (node (lf 121510599237781) (lf 128655746220096) (lf 121510599237781) (lf 121510599237781)) (node (lf 958549) (lf 5903624713299868942348) (lf 958549) (lf 958549)))) (node (node (node (lf 756683911430455428) (lf 3293467) (lf 8560226080294565445652) (lf 756683911430455428)) (node (lf 810742502202318980) (lf 1080969472745799744) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 34638576148511) (lf 8855401020266358947884) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 136354877866086) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14026940557) (lf 3490125) (lf 8560009910810986151962) (lf 14026940557)) (node (lf 129204361732267) (lf 126453166162010) (lf 129204361732267) (lf 129204361732267)) (node (lf 963883583311200390) (lf 9150539922645040398388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273498665) (lf 1117019159478976612) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 172041) (lf 3187075) (lf 7453250308979743342630) (lf 172041)) (node (lf 62125695672361) (lf 7896071240443822080028) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714439) (lf 8486466144289054965814) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 6493929528659879837704) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966595743) (lf 94567328940076) (lf 8191291225207982391364) (lf 14966595743)) (node (lf 34638307581975) (lf 1008898681950912552) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 963875879414054976) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 6493974566855176880140) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1335431) (lf 16376496348) (lf 5682272796012252938260) (lf 1335431)) (node (lf 106113677893777) (lf 963869285364187188) (lf 106113677893777) (lf 106113677893777)) (node (lf 8120623145) (lf 7822239236948668891180) (lf 8120623145) (lf 8120623145)) (node (lf 66526963769429) (lf 8855491103254022799424) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 95118293082253) (lf 3260715) (lf 6272631657866327261206) (lf 95118293082253)) (node (lf 2751782949) (lf 1138788) (lf 2751782949) (lf 2751782949)) (node (lf 35738356162593) (lf 7822239241346715402292) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976446263456) (lf 116554944168020) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5704425491) (lf 3375457) (lf 8560262112390119358490) (lf 5704425491)) (node (lf 11068316686594672508964) (lf 1080992562489983082) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1053954476615417994) (lf 8634112153373526245428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1630363545429098570) (lf 1103509462390210586) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 711654513434574986) (lf 918820095219302428) (lf 8781695105466144456742) (lf 711654513434574986)) (node (lf 132503030800529) (lf 8855401011470265925660) (lf 132503030800529) (lf 132503030800529)) (node (lf 1008921229322190992) (lf 105565599039546) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132506789224625) (lf 6272631650169745866760) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 6051252713483388846100) (lf 4630618117)) (node (lf 12013838499) (lf 100064618561590) (lf 12013838499) (lf 12013838499)) (node (lf 34638576115739) (lf 8486367059599694495788) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 126458065109076) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1187975) (lf 3440955) (lf 7231979443291280621590) (lf 1187975)) (node (lf 7046766601) (lf 1053954472319729740) (lf 7046766601) (lf 7046766601)) (node (lf 15235326147) (lf 7822284277342989189172) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 1080981565830021206) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 810733704834072708) (lf 3391851) (lf 8191237162221244547104) (lf 810733704834072708)) (node (lf 1062946280693907596) (lf 8855211860285916020764) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301325) (lf 8855301946572114755638) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177963) (lf 1103503968992739416) (lf 16175177963) (lf 16175177963))) (node (node (lf 88521223397525) (lf 837761898996252712) (lf 8560226092389193351210) (lf 88521223397525)) (node (lf 12550840499) (lf 810740298614734888) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 1035930175722438714) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007267) (lf 7674728314962298044424) (lf 2007267) (lf 2007267)))) (node (node (node (lf 188423) (lf 3211535) (lf 7453232284685629177876) (lf 188423)) (node (lf 88253503491431971867082756) (lf 12885426187) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575931) (lf 8486421102795223040044) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 16643981402) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 2214731789) (lf 3227973) (lf 8191264178321450680342) (lf 2214731789)) (node (lf 1044931881915941000) (lf 117657073041494) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 117111747289283) (lf 128654940913716) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 131948912345178) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7453277329477995986980) (lf 7896026205551422750854)) (node (lf 12819243183) (lf 100066027552796) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 8855355989767643299894) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 7231790284410349322248) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214846491) (lf 864785695515344940) (lf 7674755366246876266558) (lf 2214846491)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 8265060184905422045248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 5903633720499123699724) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1138699) (lf 3473693) (lf 6051225692985136201750) (lf 1138699)) (node (lf 56628540137507) (lf 13691314252) (lf 56628540137507) (lf 56628540137507)) (node (lf 11732412989545260630046) (lf 1035922479141044268) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315872) (lf 7896161338824648720460) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11879587985) (lf 3375445) (lf 8191102050933888303130) (lf 11879587985)) (node (lf 102816082649251) (lf 131950455947354) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466157489704943750) (lf 8634040095779488186420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 9150639029324633423974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5972959241) (lf 3416479) (lf 8560081975002093977638) (lf 5972959241)) (node (lf 91880723694654925561987088) (lf 8633941003393546321948) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843434573) (lf 1008906378532306998) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 7453160220494521352200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12819095703) (lf 1080958477629521964) (lf 8560289157077627813956) (lf 12819095703)) (node (lf 105015642742935) (lf 9150638995239772962856) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 8855401031261475225664) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 286725) (lf 13872496543863466164312) (lf 8560054939110678544396) (lf 286725)) (node (lf 6509830175) (lf 837768496066019380) (lf 8781623065464292442182) (lf 6509830175)) (node (lf 1107986125593821334) (lf 7822230229749414133804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 1053947873035239488) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1155211) (lf 3195173) (lf 8191048005539336503318) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 14227767307) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 8634085127377715462188) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 8855401037858544992332) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1812111379) (lf 3539285) (lf 7453367395972985421850) (lf 1812111379)) (node (lf 8633913991695749628042) (lf 123154631262304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829040083011) (lf 1035926877187555380) (lf 58829040083011) (lf 58829040083011)) (node (lf 132506789404841) (lf 1103464382010146836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 32437673631771) (lf 3383707) (lf 8560172046994641551398) (lf 32437673631771)) (node (lf 132503030849709) (lf 117658213859356) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632502292496) (lf 1116992771199811638) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792661942320) (lf 5903651732698609958920) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1335443) (lf 16510730430) (lf 6493929535256949604372) (lf 1335443)) (node (lf 1008894837821505680) (lf 98965375451188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 434217) (lf 8633895976193365557292) (lf 434217) (lf 434217)) (node (lf 136903762043093) (lf 13690945612) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 112711552835717) (lf 3178801) (lf 7231871356900223533078) (lf 112711552835717)) (node (lf 57727649128487) (lf 16107233392) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953567392) (lf 8486322028001467220020) (lf 12953567392) (lf 12953567392)) (node (lf 7181492323) (lf 9150593983432754987092) (lf 7181492323) (lf 7181492323))) (node (node (lf 5704687637) (lf 3375461) (lf 7453250305681208459296) (lf 5704687637)) (node (lf 97318390292621) (lf 1117024658312331376) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 102266795671606) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 909820591069544490) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 18143888236565) (lf 85771235917852) (lf 7453340383171314171946) (lf 18143888236565)) (node (lf 8855301943827497287824) (lf 1080949679992897564) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1728595) (lf 12482986042) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 7231871349203642138632) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 7453205263087864905748) (lf 10000343173)) (node (lf 12013887651) (lf 1116992772475125814) (lf 12013887651) (lf 12013887651)) (node (lf 11584834534455803985946) (lf 116559775957036) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305037) (lf 123159664394326) (lf 15101305037) (lf 15101305037))) (node (node (lf 1433739) (lf 3244351) (lf 7674728322658879438870) (lf 1433739)) (node (lf 128104984289447) (lf 963886877818667092) (lf 128104984289447) (lf 128104984289447)) (node (lf 15235375299) (lf 8486367063997741006900) (lf 15235375299) (lf 15235375299)) (node (lf 65428391796839) (lf 1117010363385938006) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 954862087519248516) (lf 3244399) (lf 8191264183819008819232) (lf 954862087519248516)) (node (lf 3288719399) (lf 7527082315773431414812) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 12214550582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 6272523563778688778248) (lf 15906480301) (lf 15906480301))) (node (node (lf 121506572230797) (lf 918826692289069096) (lf 7453376415266868084784) (lf 121506572230797)) (node (lf 12282388627) (lf 8264961092519480180776) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 112163071557696) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 7969903241739952013320) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1368199) (lf 3227925) (lf 8560172037099036901396) (lf 1368199)) (node (lf 99517413531813) (lf 963875882433953856) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 15101321423) (lf 136354475212896) (lf 15101321423) (lf 15101321423))) (node (node (lf 5435957257) (lf 3260743) (lf 8781623039076013375510) (lf 5435957257)) (node (lf 58827831894059) (lf 1035945571099918422) (lf 58827831894059) (lf 58827831894059)) (node (lf 954875284410613892) (lf 7896161325630509187124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 1080992560946430042) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214780937) (lf 3252619) (lf 7969885242734605287460) (lf 2214780937)) (node (lf 12819226791) (lf 102265050841116) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 8486457137089800208438) (lf 14027448519) (lf 14027448519)) (node (lf 16175194343) (lf 8191020976244990836744) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375596059) (lf 11543863340) (lf 8560262132181328658494) (lf 6375596059)) (node (lf 1499191) (lf 126455112319016) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 954868680159297600) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 7453160222693544607756) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1106053) (lf 1121531563521933528) (lf 7453340366678639755276) (lf 1106053)) (node (lf 4362346513) (lf 12080021511) (lf 8560262142076933308496) (lf 4362346513)) (node (lf 3691421737) (lf 8486313016404165951532) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 8486511185782886891584) (lf 1777753) (lf 1777753))) (node (node (lf 1155085) (lf 3227943) (lf 7305631311597431685142) (lf 1155085)) (node (lf 6715398561535624495238) (lf 1106010) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325087) (lf 8855473077860397006892) (lf 12819325087) (lf 12819325087)) (node (lf 123709890961617) (lf 1117004865827799116) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013707411) (lf 3359067) (lf 8560181047596826542106) (lf 12013707411)) (node (lf 26941055131661) (lf 128652189450340) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 1008905279289163828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465768) (lf 1103490770289606676) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 50031738707987) (lf 774704907143184412) (lf 7969903258232626429990) (lf 50031738707987)) (node (lf 106114751766697) (lf 126454307012636) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178595533) (lf 9150593966940080570422) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107185) (lf 7231844327605877866504) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1089541) (lf 3162371) (lf 8191029990041315360788) (lf 1089541)) (node (lf 1008911880453062800) (lf 1080962875944468532) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8120705065) (lf 105564659515436) (lf 8120705065) (lf 8120705065)) (node (lf 123159866687700) (lf 128656551526476) (lf 123159866687700) (lf 123159866687700))) (node (node (lf 7527046280383705464964) (lf 3375413) (lf 7969741119849947774998) (lf 7527046280383705464964)) (node (lf 3288670245) (lf 16643981323) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 102266661453876) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 9150621005030519259220) (lf 15504007363) (lf 15504007363))) (node (node (lf 99516339626131) (lf 3506533) (lf 7969786161343779700768) (lf 99516339626131)) (node (lf 130303739125901) (lf 8264898035527627112476) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 7822284278442500816950) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 1071953476190060592) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 33537051025429) (lf 1116978478823964700) (lf 7453376411968333201450) (lf 33537051025429)) (node (lf 3557187619) (lf 8855491083462813499420) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 128655343566906) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 8560036922513145774088) (lf 974931) (lf 974931)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8560009907512451268628) (lf 11074117765)) (node (lf 55528357404707) (lf 918836587893719098) (lf 55528357404707) (lf 55528357404707)) (node (lf 105015911211163) (lf 11543543852) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 131955757547606) (lf 14832738461) (lf 14832738461))) (node (node (lf 1695879) (lf 3408193) (lf 8781532967083465801750) (lf 1695879)) (node (lf 128104447385737) (lf 1053958870097805396) (lf 128104447385737) (lf 128104447385737)) (node (lf 55531042021443) (lf 112162266251316) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 9150666042126304673878) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5838921751) (lf 3408241) (lf 8781623044573571514400) (lf 5838921751)) (node (lf 4228243499) (lf 8264952078723155656732) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 128655075131446) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 7674476113383164837896) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 121506572181645) (lf 1053934681110429736) (lf 8191264192615101841456) (lf 121506572181645)) (node (lf 1482805) (lf 7896071247040891846696) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 123158187999296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019663920054450) (lf 8560262102494514708488) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 9740061023700435124228) (lf 3195163) (lf 8191264177221939052564) (lf 9740061023700435124228)) (node (lf 774711505958748292) (lf 1035933476740448320) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4094009373) (lf 963864884297777196) (lf 4094009373) (lf 4094009373)) (node (lf 1008928926440472734) (lf 16643981412) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 9731940489) (lf 3195211) (lf 6272613645666841002010) (lf 9731940489)) (node (lf 90068884532267570048622602) (lf 123154631229530) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12027736546106338197510) (lf 8486457135990288580660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1117015860944076896) (lf 1908841) (lf 1908841))) (node (node (lf 729111) (lf 3449251) (lf 7969930278730879074340) (lf 729111)) (node (lf 62125695688745) (lf 8633913981795782049820) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972619) (lf 963870381855916086) (lf 14966972619) (lf 14966972619)) (node (lf 16040943823) (lf 6051207670890045292552) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805829787) (lf 963864887586111532) (lf 7969903274725300846660) (lf 10805829787)) (node (lf 4228309015) (lf 954855486690852904) (lf 4228309015) (lf 4228309015)) (node (lf 119311441748167) (lf 8634031095177303195712) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1597573) (lf 2007277) (lf 8191264172823892541452) (lf 1597573)) (node (lf 106113677910173) (lf 954862082686615559) (lf 106113677910173) (lf 106113677910173)) (node (lf 532535) (lf 7084369473998944649260) (lf 532535) (lf 532535)) (node (lf 66526963769431) (lf 1116998268758032448) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 80999653353768227677749252) (lf 3162411) (lf 8560009908611962896406) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 819207) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 7084369478396991160372) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 963886875201421396) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013756563) (lf 3490139) (lf 8560199061995336056858) (lf 12013756563)) (node (lf 33538393350181) (lf 1080990363466727526) (lf 33538393350181) (lf 33538393350181)) (node (lf 129206375243971) (lf 1035926877187637300) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1103492969447112726) (lf 1925227) (lf 1925227))) (node (node (lf 102815008792731) (lf 10470088732) (lf 8560226090190170095654) (lf 102815008792731)) (node (lf 132503030833297) (lf 8855355975473992138780) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 8855491097756464660534) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 8191075019440519381000) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 6125012668180596998164) (lf 4630585349)) (node (lf 2886000675) (lf 12214951990) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399003) (lf 864785692495446060) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909905995) (lf 14227816532) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 647185) (lf 3522869) (lf 7969759134248457289750) (lf 647185)) (node (lf 3288670217) (lf 112159514902604) (lf 3288670217) (lf 3288670217)) (node (lf 13356277955) (lf 8633913994989921583156) (lf 13356277955) (lf 13356277955)) (node (lf 1053968771877191842) (lf 1008923970718351446) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 117108525670533) (lf 3424615) (lf 7453367399271520305184) (lf 117108525670533)) (node (lf 130303739076749) (lf 6641602571436743295004) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 864791190724673590) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 1103509465343000646) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10478020867438799962124) (lf 810740301231980584) (lf 8191264189316566958122) (lf 10478020867438799962124)) (node (lf 3959840803) (lf 7084360464600666636328) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 8634040099078023069754) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8560081958509419560968) (lf 679987) (lf 679987)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 7453223277486374420500) (lf 13221798021)) (node (lf 55528894308389) (lf 1053944576715079738) (lf 55528894308389) (lf 55528894308389)) (node (lf 104466155389082) (lf 136350985551916) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034767) (lf 15435874394) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7600842271574581133446) (lf 3547567) (lf 8191246163922941165590) (lf 7600842271574581133446)) (node (lf 8560081976655523119240) (lf 1117009264881107028) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 55531042021381) (lf 123157382692916) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 1117015860944044122) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 963857191810515078) (lf 3506545) (lf 7453250307880231714852) (lf 963857191810515078)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 918834385582129206) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 6124985639985762959368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 990878240020267148) (lf 810742500255236140) (lf 8560172060188781084734) (lf 990878240020267148)) (node (lf 4094074901) (lf 8633941009990616088616) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 131954281152576) (lf 119311307415701) (lf 119311307415701)) (node (lf 958517) (lf 6272559594774731063308) (lf 958517) (lf 958517)))) (node (node (node (lf 92368171745412) (lf 3375389) (lf 8191327227616722354196) (lf 92368171745412)) (node (lf 1368103) (lf 1080969473014235200) (lf 1368103) (lf 1368103)) (node (lf 96111964126363120197550110) (lf 9150548925446248644652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 131957099724906) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10805715081) (lf 3178833) (lf 7453223280784909303834) (lf 10805715081)) (node (lf 102815948431523) (lf 128649974726667) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 963869282344288308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 1117021358502264932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5972860937) (lf 3219847) (lf 7674611237864660615206) (lf 5972860937)) (node (lf 62126769446957) (lf 864776896402423836) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 8634040096878999814198) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 7010438362724686807048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579287) (lf 1035922481624170540) (lf 8560226106682844512324) (lf 10671579287)) (node (lf 93696104730988573316399126) (lf 1035920280117788712) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 8265105220901695832128) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023639) (lf 7453205258689818394636) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1597575) (lf 16577847487) (lf 5903633724897170210836) (lf 1597575)) (node (lf 123705863938193) (lf 963869285632622644) (lf 123705863938193) (lf 123705863938193)) (node (lf 991287) (lf 7896026213243641315372) (lf 991287) (lf 991287)) (node (lf 6510288981) (lf 9150639008433912496192) (lf 6510288981) (lf 6510288981))) (node (node (lf 112710479126669) (lf 3309867) (lf 6493992586751244533782) (lf 112710479126669)) (node (lf 22542605918217) (lf 15436144742) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362477601) (lf 7896026217641687826484) (lf 4362477601) (lf 4362477601)) (node (lf 1013430876934635680) (lf 1053958868151517268) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 46731190509587) (lf 3408225) (lf 7453223284083444187168) (lf 46731190509587)) (node (lf 11068316686594672508940) (lf 1080992562758418538) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1053955576127045770) (lf 9150620987438333214772) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545429098538) (lf 792721503199559712) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 837756402579759242) (lf 954848892238331932) (lf 7231916403891613597738) (lf 837756402579759242)) (node (lf 132504104607889) (lf 85768618590236) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080978823360118928) (lf 8855301948771138011194) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1085498367919587536) (lf 6493992579054663139336) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 6272613642368306118676) (lf 2483200005)) (node (lf 15235063971) (lf 1008906381149601846) (lf 15235063971) (lf 15235063971)) (node (lf 34638576050203) (lf 8633941012189639344172) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 128657088397396) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1302673) (lf 3473723) (lf 7453340372176197894166) (lf 1302673)) (node (lf 97318121824421) (lf 1080976069815566412) (lf 97318121824421) (lf 97318121824421)) (node (lf 13624729795) (lf 7896071253637961613364) (lf 13624729795) (lf 13624729795)) (node (lf 13134604255219359170596) (lf 1117010363385856086) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 954848892909928580) (lf 3441003) (lf 7453376406470775062560) (lf 954848892909928580)) (node (lf 1062944631225090188) (lf 6715425576528734748700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 9150449851752004452406) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 1103509466953613406) (lf 15906726093) (lf 15906726093))) (node (node (lf 88521223397517) (lf 864783496492089384) (lf 8560262121186212380714) (lf 88521223397517)) (node (lf 12148170915) (lf 8633886966795087544360) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 8634085135074296856634) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7453376393276635529224) (lf 2007251) (lf 2007251)))) (node (node (node (lf 319495) (lf 3244303) (lf 7453250299084138692628) (lf 319495)) (node (lf 88255274378863047984037892) (lf 12886040640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094124085) (lf 8855355984270085161004) (lf 4094124085) (lf 4094124085)) (node (lf 52232909938767) (lf 15033204832) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473613) (lf 3342661) (lf 8191291199919214952470) (lf 3288473613)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 131953475846196) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 136347495727194) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214780949) (lf 3424627) (lf 7969786163542802956324) (lf 2214780949)) (node (lf 16040468655) (lf 819740900799725596) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 9150503894947532996662) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 7305577260705321746440) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 4228128799) (lf 864785695783780396) (lf 7969903271426765963326) (lf 4228128799)) (node (lf 134152566751396) (lf 117659019165736) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003002018649834291348) (lf 8486421113790339317824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543)))) (node (node (node (lf 106507) (lf 3490077) (lf 6272586621870053474326) (lf 106507)) (node (lf 56628540203047) (lf 13690830859) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405495) (lf 1053936877918961708) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 8855392030659290234956) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14027071633) (lf 3391829) (lf 7453250302382673575962) (lf 14027071633)) (node (lf 129205167022243) (lf 131948912263179) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 8855401024664405458996) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 9150666053121420951658) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 729121) (lf 3441021) (lf 7453340380972290916390) (lf 729121)) (node (lf 91882494582086001678942224) (lf 8855301932278463594524) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 100062269751350) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 7674521149379438624776) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14966579351) (lf 1080958477897957420) (lf 8781695121958818873412) (lf 14966579351)) (node (lf 135802505322647) (lf 6715425585324827770924) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 9150548936441364922432) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 7453232280287582666764) (lf 16577650871) (lf 16577650871)))))) (node (node (node (node (node (lf 286739) (lf 1121531563521933528) (lf 7453277316283856453644) (lf 286739)) (node (lf 4362346525) (lf 864790088797028359) (lf 7969930299621600002122) (lf 4362346525)) (node (lf 1107989974220062870) (lf 7896017206044386557996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 1080969471202115648) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1269899) (lf 3227941) (lf 6125039690877872898070) (lf 1269899)) (node (lf 127004935774371) (lf 14228217940) (lf 127004935774371) (lf 127004935774371)) (node (lf 12953575583) (lf 9150593961442522431532) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 1080976068271882316) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812127763) (lf 3359063) (lf 8560172040397571784730) (lf 1812127763)) (node (lf 1417261) (lf 1035951068926492768) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1053941275965472820) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915945) (lf 1103473178103300116) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 32437539397651) (lf 1105931) (lf 7453376409769309945894) (lf 32437539397651)) (node (lf 106114751783081) (lf 10469720092) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716465226540220432) (lf 1008906378800791606) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792259289136) (lf 7453178234893030866952) (lf 1657386792259289136) (lf 1657386792259289136)))) (node (node (node (lf 1597587) (lf 16510599358) (lf 7231799298206673846292) (lf 1597587)) (node (lf 1008911880453079196) (lf 1035926879670681652) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8120606761) (lf 8855256905078282829868) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930391) (lf 123158993305676) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 112711552966797) (lf 3211569) (lf 7305658333195195957270) (lf 112711552966797)) (node (lf 2751782921) (lf 16107266160) (lf 2751782921) (lf 2751782921)) (node (lf 106115624206496) (lf 8633895980591412068404) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913024035) (lf 1053958868151599188) (lf 6913024035) (lf 6913024035))) (node (node (lf 46731190509573) (lf 3391845) (lf 7969759139746015428640) (lf 46731190509573)) (node (lf 130304007577771) (lf 6641584557038233780252) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 8855274924974350483510) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407546245291) (lf 1103492970789290026) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 18143888236557) (lf 1053928081825431563) (lf 7969849217236121141290) (lf 18143888236557)) (node (lf 1466419) (lf 1116978477548732444) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 123157785346106) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 7305658325498614562824) (lf 958563) (lf 958563)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 7674566191972782178324) (lf 11074084997)) (node (lf 15235113123) (lf 864793392365174842) (lf 15235113123) (lf 15235113123)) (node (lf 11584825526706189451290) (lf 117659287601196) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101304989) (lf 14362116182) (lf 15101304989) (lf 15101304989))) (node (node (lf 1695883) (lf 3277119) (lf 7969876227838769135638) (lf 1695883)) (node (lf 128104447402121) (lf 116557561413716) (lf 128104447402121) (lf 128104447402121)) (node (lf 8338874188302428700867) (lf 8633941016587685855284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 8855473100950141190230) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1237015) (lf 3285391) (lf 8781559994178788212768) (lf 1237015)) (node (lf 4228259887) (lf 7822230220953321111580) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 123157516910646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 6493884492663606050824) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88521223348365) (lf 92368305602600) (lf 7969885249331675054128) (lf 88521223348365)) (node (lf 12550824099) (lf 9150404808059149271080) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 116561118134336) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 8191264170624869285896) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1630343) (lf 3293463) (lf 7969885233938512265236) (lf 1630343)) (node (lf 99517145063557) (lf 105562176700480) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575901) (lf 954857685714108460) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 15435874404) (lf 15101321375) (lf 15101321375))) (node (node (lf 3288604689) (lf 3293511) (lf 8781695096670051434518) (lf 3288604689)) (node (lf 58827831861283) (lf 1035945571368353878) (lf 58827831861283) (lf 58827831861283)) (node (lf 116561924366468) (lf 954862083089530932) (lf 116561924366468) (lf 116561924366468)) (node (lf 8781695141208057757862) (lf 1117021358502264922) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 270359) (lf 3375481) (lf 7674755351953225105444) (lf 270359)) (node (lf 16040452263) (lf 7822257242551085383708) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 8634031089679745056822) (lf 14966989007) (lf 14966989007)) (node (lf 16175194319) (lf 8781316786604770230280) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228112407) (lf 918828891312324652) (lf 7969885260326791331908) (lf 4228112407)) (node (lf 4228309043) (lf 128654135607336) (lf 4228309043) (lf 4228309043)) (node (lf 103367511432038939215151126) (lf 8265096213702441074752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 7674521151578461880332) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1138821) (lf 136905574121688) (lf 7453376395475658784780) (lf 1138821)) (node (lf 6509830161) (lf 12080701492) (lf 8781695128555888640080) (lf 6509830161)) (node (lf 450613) (lf 8633886968994110799916) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 8634085138372831739968) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 24740957921293) (lf 3260711) (lf 7453205264187376533526) (lf 24740957921293)) (node (lf 8486285992611741450374) (lf 1138778) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 9150620983040286703660) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961569) (lf 8855473095452583051340) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403111059) (lf 3391835) (lf 7674755346455666966554) (lf 10403111059)) (node (lf 33538124898341) (lf 131950724382820) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291179273090748661770) (lf 8634085131775761973300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582760) (lf 1103492969312894996) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 85231410240267290920763402) (lf 810733704162213916) (lf 8191264187117543702566) (lf 85231410240267290920763402)) (node (lf 132503030833321) (lf 128653330300956) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353743) (lf 1035927976699265078) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 7305631303900850290696) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 872488965) (lf 3195139) (lf 8781325800401094754324) (lf 872488965)) (node (lf 1335331) (lf 1116991672695062580) (lf 1335331) (lf 1335331)) (node (lf 991297) (lf 7527136367765052981292) (lf 991297) (lf 991297)) (node (lf 136354006221012) (lf 131955086458956) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 7527046286980976582794) (lf 3424565) (lf 6494019608349008805910) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 16644137080) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730115) (lf 7822257255745224917044) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8855491114249139077204) (lf 15504007331) (lf 15504007331))) (node (node (lf 117108525670547) (lf 3539301) (lf 7453340377673756033056) (lf 117108525670547)) (node (lf 97318390243469) (lf 8486258964412544385052) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 7896071254737473241142) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411765419) (lf 1103509464806129726) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 18143888187405) (lf 774711497837576199) (lf 7969885246033140170794) (lf 18143888187405)) (node (lf 3557187603) (lf 9150638988642703196188) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 131953878499386) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 6494019600652427411464) (lf 974899) (lf 974899)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8781370836397368541204) (lf 13221601413)) (node (lf 55528894275619) (lf 954865384912748602) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 126455380754476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927826794610844) (lf 136353804124246) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1433759) (lf 3473729) (lf 7453376400973216923670) (lf 1433759)) (node (lf 128104984289417) (lf 1053958868151468043) (lf 128104984289417) (lf 128104984289417)) (node (lf 55531042086981) (lf 116560312827956) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 1035951066443415642) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 84023517546408279781031942) (lf 3441009) (lf 6494001601647080685604) (lf 84023517546408279781031942)) (node (lf 7449468971) (lf 810733701544968220) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 131953610063926) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929839) (lf 5534689829625983565832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 720662262378037388) (lf 1080956278874701864) (lf 8560199074089963962416) (lf 720662262378037388)) (node (lf 4094074931) (lf 864783493472190504) (lf 4094074931) (lf 4094074931)) (node (lf 119311307530389) (lf 12885721152) (lf 119311307530389) (lf 119311307530389)) (node (lf 991349) (lf 8781623031379431981064) (lf 991349) (lf 991349)))) (node (node (node (lf 756683911430455428) (lf 3244315) (lf 7969930269934786052116) (lf 756683911430455428)) (node (lf 810740302977712260) (lf 1053947874981527616) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1564735) (lf 8265105209906579554348) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 128658296356966) (lf 1843297) (lf 1843297))) (node (node (lf 10805715085) (lf 3244363) (lf 6493974574551758274586) (lf 10805715085)) (node (lf 90068884532267569981440010) (lf 9328951386) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12027736550504854511622) (lf 8634031088580233429044) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454243941) (lf 9150639026026098540640) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214764553) (lf 3473785) (lf 8191327236412815376420) (lf 2214764553)) (node (lf 62126769446959) (lf 105563585773596) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 8265105215404137693238) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 6124994647185017716744) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805829783) (lf 94567328858156) (lf 8560199085085080240196) (lf 10805829783)) (node (lf 7986470967) (lf 8634031081983163662376) (lf 7986470967) (lf 7986470967)) (node (lf 119311441748119) (lf 8855392024062220468288) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 7453178237092054122508) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 1138823) (lf 2007261) (lf 8560226075896518934540) (lf 1138823)) (node (lf 123705863954589) (lf 954862086109429812) (lf 123705863954589) (lf 123705863954589)) (node (lf 8120705079) (lf 100067101294636) (lf 8120705079) (lf 8120705079)) (node (lf 6510288983) (lf 8855473088855513284672) (lf 6510288983) (lf 6510288983))) (node (node (lf 81000833945388945089052676) (lf 3195179) (lf 8781370837496880168982) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 1106020) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 100067638165556) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 8634040113371674230868) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 14161240211) (lf 3277151) (lf 8781559990880253329434) (lf 14161240211)) (node (lf 26941055082509) (lf 1080990363735162982) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1053941275965554740) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076801099) (lf 765696606900404250) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 102814874558611) (lf 10469212171) (lf 8560262118987189125158) (lf 102814874558611)) (node (lf 106114751733905) (lf 954848889621086236) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 9150639002936354357302) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 8781370829800298774536) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 6272586620770541846548) (lf 1409392645)) (node (lf 11208532131) (lf 954863185621057590) (lf 11208532131) (lf 11208532131)) (node (lf 33539064487963) (lf 8265006130714777223212) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909840411) (lf 123159530176596) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81605370723245044590002182) (lf 3359031) (lf 7453277321781414592534) (lf 81605370723245044590002182)) (node (lf 7046832169) (lf 112159514984524) (lf 7046832169) (lf 7046832169)) (node (lf 13624713411) (lf 105565196386356) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 1035945568885227606) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117110136348821) (lf 3457383) (lf 7674728328156437577760) (lf 117110136348821)) (node (lf 792728653582860428) (lf 7084324429206577840156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 8486367065097252634678) (lf 130306155323589) (lf 130306155323589)) (node (lf 1062978719843958954) (lf 1103500669518282826) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10478020865789331144716) (lf 819747500218302504) (lf 8560199070791429079082) (lf 10478020865789331144716)) (node (lf 3959840787) (lf 98967321215016) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 8855401027962940342330) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 7453340364479616499720) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 1105927) (lf 3326221) (lf 7674584206371291693076) (lf 1105927)) (node (lf 55528894341157) (lf 12885426183) (lf 55528894341157) (lf 55528894341157)) (node (lf 102816283967642) (lf 918828888023990316) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034719) (lf 15704342618) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1187857) (lf 3178821) (lf 7674755344256643710998) (lf 1187857)) (node (lf 1044928033423917192) (lf 1117009265149542484) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 11953868503918561476612) (lf 12080414772) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777123) (lf 126450683117658) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 963870385950048390) (lf 3539313) (lf 7969759141945038684196) (lf 963870385950048390)) (node (lf 11879702699) (lf 6863008536317934354460) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 8265060179407863906358) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143666995246) (lf 6272559592575707807752) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 990879889489035404) (lf 819749699241558060) (lf 7453376422963449479230) (lf 990879889489035404)) (node (lf 3557072917) (lf 9150449844055423057960) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406084) (lf 136352327729216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053)))) (node (node (node (lf 92368641532038) (lf 3391773) (lf 8560262109091584475156) (lf 92368641532038)) (node (lf 56628003282983) (lf 1116998269764829248) (lf 56628003282983) (lf 56628003282983)) (node (lf 11732417495893935505438) (lf 1008900880974168108) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287299617) (lf 136355146301546) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11879456905) (lf 3211601) (lf 7453232287984164061210) (lf 11879456905)) (node (lf 129204227498147) (lf 128652189450330) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 1117024657037197412) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 729109) (lf 3375485) (lf 7969759143044550311974) (lf 729109)) (node (lf 62126769446953) (lf 8265006121918684200988) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 8855401025763917086774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7231799291609604079624) (lf 1974385) (lf 1974385))) (node (node (lf 12819095707) (lf 1053936879865249836) (lf 8191327254005001420868) (lf 12819095707)) (node (lf 105015642841255) (lf 1008898682219397160) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 963875880085143616) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023607) (lf 7453223273088327909388) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1204363) (lf 16577716415) (lf 6051207677487115059220) (lf 1204363)) (node (lf 123708011454621) (lf 98965106933812) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362510377) (lf 819749696221659180) (lf 4362510377) (lf 4362510377)) (node (lf 8120901717) (lf 9150666030031676768320) (lf 8120901717) (lf 8120901717))) (node (node (lf 112711552868493) (lf 3391789) (lf 7305649325995941199894) (lf 112711552868493)) (node (lf 57727112241189) (lf 15436177510) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208975238779502624) (lf 819754094268170292) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1859683) (lf 1080980466318393428) (lf 1859683) (lf 1859683))) (node (node (lf 46732801122323) (lf 3440993) (lf 7453232291282698944544) (lf 46732801122323)) (node (lf 11068316684945203691532) (lf 1117021359509012586) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 8855491096656953032756) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 1103500666699710496) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 837755303000948874) (lf 963856091493089308) (lf 7453277332776530870314) (lf 837755303000948874)) (node (lf 7084346957107568115856) (lf 1080949679992815644) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8855446076609906966672) (lf 112162668904506) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 7453223270889304653832) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 6493974571253223391252) (lf 4630683653)) (node (lf 11476983971) (lf 1080963975187660854) (lf 11476983971) (lf 11476983971)) (node (lf 32439015923739) (lf 8855301941074556616748) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224209946) (lf 131955623329876) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1433745) (lf 3506491) (lf 7674701301061115166742) (lf 1433745)) (node (lf 92919941079177) (lf 1080976070084001868) (lf 92919941079177) (lf 92919941079177)) (node (lf 14161600707) (lf 864790090541957172) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 8634085150467459645526) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 954862087519248530) (lf 3457387) (lf 7969885240535582031904) (lf 954862087519248530)) (node (lf 1062946280693858444) (lf 6862999529118679597084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 112162400469046) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 1103512766159634536) (lf 15906726061) (lf 15906726061))) (node (node (lf 121506840682651) (lf 864783496760524840) (lf 7453340386469849055280) (lf 121506840682651)) (node (lf 12148170899) (lf 9150395800859894513704) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 1035930175722520634) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 7674737322161552801800) (lf 2007219) (lf 2007219)))) (node (node (node (lf 581639) (lf 3260687) (lf 7453277320681902964756) (lf 581639)) (node (lf 88255274414891845003001860) (lf 918839886428602432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094124077) (lf 9150503889449974857772) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 126458870415456) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5435957261) (lf 3162439) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 32438747504683) (lf 1008923973604081750) (lf 32438747504683) (lf 32438747504683)) (node (lf 116561924366530) (lf 136351522422836) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143526567) (lf 1053968763756265562) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1543675913) (lf 3473779) (lf 8560081973902582349860) (lf 1543675913)) (node (lf 11745452199) (lf 8633895967397272535068) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 954863182601158710) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 7453151213295266594824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 6375612447) (lf 11543085063) (lf 8191264200311683235902) (lf 6375612447)) (node (lf 134152566751380) (lf 11275026472) (lf 134152566751380) (lf 134152566751380)) (node (lf 1761367) (lf 8855355995265201438784) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 221195) (lf 3522845) (lf 6493947550754970746902) (lf 221195)) (node (lf 88858040197222780681601030) (lf 13691347020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 1080958476085837868) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738332016672) (lf 9150539935839179931724) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 14027202705) (lf 3424597) (lf 7969759136447480545306) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 131950724382810) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 9150548929844295155764) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500738601) (lf 1103463281693196296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 729097) (lf 3473789) (lf 7674701309857208188966) (lf 729097)) (node (lf 91882494649641645491191824) (lf 9150449837458353291292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192781) (lf 1035927976699183158) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 7969669054559328321544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966841503) (lf 1116987274648551468) (lf 7969903275824812474438) (lf 14966841503)) (node (lf 855784546461073558) (lf 7084360466799689891884) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 1008911876090445888) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8560036924712169029644) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 548899) (lf 136905708437736) (lf 7969786150348663422988) (lf 548899)) (node (lf 6509830173) (lf 864790093561856052) (lf 8560226109981379395658) (lf 6509830173)) (node (lf 9076653868811560468630) (lf 810742496966901804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 1116998268757950528) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 1400971) (lf 3162407) (lf 6272613643467817746454) (lf 1400971)) (node (lf 127005875314855) (lf 14362402902) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819325111) (lf 1116987273641754668) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179297) (lf 1117004865827717196) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10134659219) (lf 3408215) (lf 7453376403172240179226) (lf 10134659219)) (node (lf 26941055131685) (lf 1053965467436007520) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979639883) (lf 1080962874132348980) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803241) (lf 1103486372243030036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 50031738724379) (lf 9328869383) (lf 7969885243834116915238) (lf 50031738724379)) (node (lf 132503030849705) (lf 123155772080156) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298487312) (lf 8634085132875273601078) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192107241) (lf 6051252706886319079432) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597603) (lf 15973728446) (lf 7453160227091591118868) (lf 1597603)) (node (lf 8265006124671624773776) (lf 1053941275965161483) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 991285) (lf 9150404810258172526636) (lf 991285) (lf 991285)) (node (lf 136904298930389) (lf 13691027532) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 6346382602072256233604) (lf 3244337) (lf 7453232285785140805654) (lf 6346382602072256233604)) (node (lf 7046766631) (lf 16643981319) (lf 7046766631) (lf 7046766631)) (node (lf 12953452704) (lf 8855256909476329340980) (lf 12953452704) (lf 12953452704)) (node (lf 7181459523) (lf 1080980466318475348) (lf 7181459523) (lf 7181459523))) (node (node (lf 46732801187861) (lf 3424613) (lf 8560054950105794822176) (lf 46732801187861)) (node (lf 95119232770189) (lf 7084306414808068325404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 105565330604086) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307900137643) (lf 1103509463463952426) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 33537319477275) (lf 1053928084040663068) (lf 7453367404769078444074) (lf 33537319477275)) (node (lf 3691421747) (lf 8855473069064303984668) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 12483067962) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7453232278088559411208) (lf 958547) (lf 958547)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 7969714097152671875092) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911276715) (lf 11543461932) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 126458199326806) (lf 14832804045) (lf 14832804045))) (node (node (lf 1302663) (lf 3309887) (lf 8191237156723686408214) (lf 1302663)) (node (lf 97318121808009) (lf 116557561495636) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 8855491115348650704982) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3691175955) (lf 3309935) (lf 8560226086891635212320) (lf 3691175955)) (node (lf 7449485359) (lf 7896017197248293535772) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 12214632502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7231754255613330292744) (lf 1957999) (lf 1957999))) (node (node (lf 121506840682645) (lf 92368305684520) (lf 7674755358550294872112) (lf 121506840682645)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 117660629778496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 8560199052099731406856) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1122313) (lf 3424537) (lf 7674755343157132083220) (lf 1122313)) (node (lf 99517413499013) (lf 105562445135936) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 8855392013067104190508) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 15704342628) (lf 14967038159) (lf 14967038159))) (node (node (lf 5436088337) (lf 3342663) (lf 6051252716781923729434) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 1080981567373705302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47834057990211) (lf 8265096207105371308084) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266164902) (lf 1117024657037197402) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 188425) (lf 3408249) (lf 8560199067492894195748) (lf 188425)) (node (lf 16040583343) (lf 837755298638151708) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 8855392018564662329398) (lf 16040730831) (lf 16040730831)) (node (lf 16175194287) (lf 5682272789415183171592) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375596055) (lf 954857688331354156) (lf 8560181070686570725444) (lf 6375596055)) (node (lf 3691405335) (lf 131952670539816) (lf 3691405335) (lf 3691405335)) (node (lf 103367511405016791359471638) (lf 954868680830386240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 5903651734897633214476) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1204357) (lf 958525) (lf 7674755338759085572108) (lf 1204357)) (node (lf 6510092321) (lf 12080734260) (lf 8560289168072744091736) (lf 6510092321)) (node (lf 8120623157) (lf 8855247897879028072492) (lf 8120623157) (lf 8120623157)) (node (lf 66526426882133) (lf 8855446067257749012544) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 24740957888517) (lf 3309863) (lf 7674566193072293806102) (lf 24740957888517)) (node (lf 8486322021408760414342) (lf 15033491552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 9150638997438796218412) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 9150639015030982262860) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 12013723795) (lf 3440987) (lf 7969903251635556663322) (lf 12013723795)) (node (lf 24741897609229) (lf 136348502524004) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 8855446060660679245876) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093864) (lf 1103500665894404116) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 85232590831888008332066826) (lf 837755301926486044) (lf 8560199068592405823526) (lf 85232590831888008332066826)) (node (lf 106114751766673) (lf 131951865233436) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353741) (lf 1116992771199893558) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7453205256490795139080) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 5903651739295679725588) (lf 1409359877)) (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (node (lf 991273) (lf 7822284272944942678060) (lf 991273) (lf 991273)) (node (lf 136354476007638) (lf 136353133035596) (lf 136354476007638) (lf 136354476007638))) (node (node (lf 253969) (lf 3473717) (lf 7453250300183650320406) (lf 253969)) (node (lf 57727649128485) (lf 954875280248963148) (lf 57727649128485) (lf 57727649128485)) (node (lf 6644342851) (lf 837768492777685044) (lf 6644342851) (lf 6644342851)) (node (lf 15772442819) (lf 9150639019429028773972) (lf 15772442819) (lf 15772442819))) (node (node (lf 117110136283283) (lf 3359079) (lf 7969849211738563002400) (lf 117110136283283)) (node (lf 130304007577765) (lf 8633832917002489233436) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 864791190053584950) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071986469458690250) (lf 1103509465208782916) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 33537319477269) (lf 774711504212951080) (lf 7674755355251759988778) (lf 33537319477269)) (node (lf 3959873587) (lf 94569274638376) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 136351925076026) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 7453250292487068925960) (lf 811091) (lf 811091)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 7231862348601457147924) (lf 11074183301)) (node (lf 29140078370853) (lf 102263910252602) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466155454634) (lf 128654404042796) (lf 104466155454634) (lf 104466155454634)) (node (lf 1826911) (lf 15033172058) (lf 1826911) (lf 1826911))) (node (node (lf 1695903) (lf 3506497) (lf 7674737329858134196246) (lf 1695903)) (node (lf 792726454291169416) (lf 1053958870366240852) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734412128261) (lf 117659824472116) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 1053965465221333082) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 118209782145171) (lf 3457393) (lf 7453232293481722200100) (lf 118209782145171)) (node (lf 4228243495) (lf 8486313007608072929308) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 136351656640566) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 5682263782215928414216) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 990879889489084564) (lf 1116985075893731368) (lf 8560262124484747264048) (lf 990879889489084564)) (node (lf 3557187605) (lf 8265006128515753967656) (lf 3557187605) (lf 3557187605)) (node (lf 117112149942421) (lf 126456722931776) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 5534689831825006821388) (lf 958565) (lf 958565)))) (node (node (node (lf 79174032212100) (lf 3277083) (lf 8191291198819703324692) (lf 79174032212100)) (node (lf 810742502000967812) (lf 1053947875249963072) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 35738356244535) (lf 8634040091381441675308) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 131956831289446) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879456909) (lf 3457357) (lf 7453205266386399789082) (lf 11879456909)) (node (lf 102816082665643) (lf 126452897726554) (lf 102816082665643) (lf 102816082665643)) (node (lf 127008023044291) (lf 8855392017465150701620) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755045) (lf 9150666047623862812768) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 270357) (lf 3506553) (lf 7231889380094826070054) (lf 270357)) (node (lf 35737416605737) (lf 7822284264148849655836) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 963870382527004726) (lf 14966972615) (lf 14966972615)) (node (lf 16040911055) (lf 6272568599774962565128) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819112095) (lf 1008900883859898412) (lf 7969930296323065118788) (lf 12819112095)) (node (lf 3691307031) (lf 8855392010868080934952) (lf 3691307031) (lf 3691307031)) (node (lf 122610110881991) (lf 9150539929242110165056) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130743) (lf 6272613637970259607564) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1204359) (lf 1941725) (lf 8560262104693537964044) (lf 1204359)) (node (lf 123708011454623) (lf 954862082686615563) (lf 123708011454623) (lf 123708011454623)) (node (lf 450601) (lf 7527091331768779194412) (lf 450601) (lf 450601)) (node (lf 8120901719) (lf 9150620994035402981440) (lf 8120901719) (lf 8120901719))) (node (node (lf 81000834017446539126980612) (lf 3244331) (lf 6125057705276382412822) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 819211) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592289) (lf 7527091336166825705524) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714698912) (lf 9150548947436481200212) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1220629) (lf 3318163) (lf 8560226083593100328986) (lf 1220629)) (node (lf 33538124849165) (lf 1117019160485757030) (lf 33538124849165) (lf 33538124849165)) (node (lf 1053955576194228362) (lf 1116991671688265780) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 61030076604459) (lf 1103492969715548186) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6862900449933387776138) (lf 10470121500) (lf 8781623047872106397734) (lf 6862900449933387776138)) (node (lf 132504104607913) (lf 8634031075386093895708) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670284) (lf 9150666024534118629430) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 6125057697579801018376) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 7453178241490100633620) (lf 2483134469)) (node (lf 11476967587) (lf 963870384875814966) (lf 11476967587) (lf 11476967587)) (node (lf 33539064422427) (lf 864785693166534700) (lf 33539064422427) (lf 33539064422427)) (node (lf 50033349713947) (lf 14227898452) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1187979) (lf 3359035) (lf 7674638250666331865110) (lf 1187979)) (node (lf 57727649128457) (lf 1035940073810214988) (lf 57727649128457) (lf 57727649128457)) (node (lf 14161584323) (lf 7527136372163099492404) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1053959967663145046) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117110136283269) (lf 3359083) (lf 7969876233336327274528) (lf 117110136283269)) (node (lf 1062946280693907620) (lf 94568469331996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 8633941017687197483062) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 1103509465611436106) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10478020867438799912972) (lf 819747500486737960) (lf 8781559999676346351658) (lf 10478020867438799912972)) (node (lf 12282405043) (lf 8264952085320225423400) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1008908577555562554) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 7453367386077380771848) (lf 2023669) (lf 2023669)))) (node (node (node (lf 73735) (lf 3162383) (lf 8191093040436098662420) (lf 73735)) (node (lf 55528357404677) (lf 12886007872) (lf 55528357404677) (lf 55528357404677)) (node (lf 855786745484361882) (lf 8265060173910305767468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690001999) (lf 16107044954) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1140957193) (lf 3195205) (lf 7969903249436533407766) (lf 1140957193)) (node (lf 1044931881915957384) (lf 117656804606038) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 11953940561512599404548) (lf 126455917625396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777095) (lf 128649974808666) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 963870386419851398) (lf 3359091) (lf 8560054952304818077732) (lf 963870386419851398)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 8633995060882726027318) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 6493920521460625080328) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302559) (lf 837764098019508268) (lf 7969885257028256448574) (lf 1302559)) (node (lf 93091568025196665124454420) (lf 112161460944936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406036) (lf 918839883140268096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253)))) (node (node (node (lf 92368641532036) (lf 3440925) (lf 5903651740395191353366) (lf 92368641532036)) (node (lf 56628540153895) (lf 13690830855) (lf 56628540153895) (lf 56628540153895)) (node (lf 11732417495893667069982) (lf 94564711612460) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 136355548954736) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 14026940553) (lf 3342673) (lf 7674593216869081333786) (lf 14026940553)) (node (lf 129205167038635) (lf 131948912263175) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575865442438) (lf 963869283015376948) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500754985) (lf 8855491124144743727206) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 270345) (lf 3391869) (lf 7453277330577507614758) (lf 270345)) (node (lf 62126769446929) (lf 864776897073512476) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 9150548930943806783542) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 7305586267904576503816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14966579355) (lf 1053936880133685292) (lf 8560262135479863541828) (lf 14966579355)) (node (lf 105015642841239) (lf 8634085125178692206632) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976631495) (lf 8634040102376557953088) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 7969732107153134878732) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1335435) (lf 16040845503) (lf 6124994653782087483412) (lf 1335435)) (node (lf 123708011454609) (lf 98965375369268) (lf 123708011454609) (lf 123708011454609)) (node (lf 532533) (lf 8264961094718503436332) (lf 532533) (lf 532533)) (node (lf 8120967257) (lf 116561923440716) (lf 8120967257) (lf 8120967257))) (node (node (lf 95118293049477) (lf 3457325) (lf 7453223278585886048278) (lf 95118293049477)) (node (lf 3288670247) (lf 15704580202) (lf 3288670247) (lf 3288670247)) (node (lf 106115691323553) (lf 8264961099116549947444) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 1117009263874228308) (lf 6913040483) (lf 6913040483))) (node (node (lf 3557007381) (lf 3490145) (lf 7969741125347505913888) (lf 3557007381)) (node (lf 11068316686594672459788) (lf 1117021359777448042) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535388921925) (lf 9150639001836842729524) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1103503965234642976) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 837756402512576650) (lf 85771235835932) (lf 7969786166841337839658) (lf 837756402512576650)) (node (lf 8855234388183685070992) (lf 1035913683048103964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1080987069898670224) (lf 116560715481146) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919390896) (lf 8560027915313891016712) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 7010483405318030360596) (lf 4630814725)) (node (lf 12013854883) (lf 1080963975456096310) (lf 12013854883) (lf 12013854883)) (node (lf 11584834534455804051498) (lf 9150449846254446313516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558295504352788506) (lf 136353669906516) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1695889) (lf 3522875) (lf 7305793441184017317910) (lf 1695889)) (node (lf 128104447402149) (lf 1117004866834595916) (lf 128104447402149) (lf 128104447402149)) (node (lf 15235342531) (lf 8265006135112823734324) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219358924836) (lf 9150593984532266614870) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 954862087049461892) (lf 3506539) (lf 7674755349754201849888) (lf 954862087049461892)) (node (lf 1433647) (lf 7084360458003596869660) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 116560447045686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 6051162634893771505672) (lf 16175177933) (lf 16175177933))) (node (node (lf 86322065875085) (lf 11275395112) (lf 7969849220534656024624) (lf 86322065875085)) (node (lf 12550856883) (lf 100066832859176) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 1080966172667314234) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 7969885227341442498568) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1122439) (lf 3293455) (lf 7453340371076686266388) (lf 1122439)) (node (lf 99517145063587) (lf 954868683179196480) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094124061) (lf 7896161321232462676012) (lf 4094124061) (lf 4094124061)) (node (lf 12913153249393488019486) (lf 128657893703776) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 2214731785) (lf 3211591) (lf 8781587010278994346006) (lf 2214731785)) (node (lf 32438613270563) (lf 117656804687958) (lf 32438613270563) (lf 32438613270563)) (node (lf 112163408068740) (lf 918833286070501428) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 1080990361923141722) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 188437) (lf 3506547) (lf 7453340379872779288612) (lf 188437)) (node (lf 12819226795) (lf 8855256896282189807644) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 8265096208204882935862) (lf 7449862223) (lf 7449862223)) (node (lf 16175194347) (lf 7674512142180183867400) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595991) (lf 11543830572) (lf 8560199081786545356862) (lf 2080595991)) (node (lf 1098977826827436180) (lf 123156577386536) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232775721031) (lf 9150503900445091135552) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 6493929530858903093260) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 352267) (lf 3178785) (lf 7453178242589612261398) (lf 352267)) (node (lf 88859811084653856798556166) (lf 14227767303) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575611) (lf 1116987273641672748) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401054597152) (lf 963882476483821644) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7674638256168252833928) (lf 3473749) (lf 7453277323980437848090) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 136348502523994) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174317131) (lf 1008905279020679220) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1103492968507588616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10330573015638220111880) (lf 3506557) (lf 7453367402570055188518) (lf 10330573015638220111880)) (node (lf 91882494649641645491159056) (lf 112160655638556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843418129) (lf 1053942375477100598) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662138960) (lf 8191029983444245594120) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1318945) (lf 1116987274916986924) (lf 8560226107782356140102) (lf 1318945)) (node (lf 1107989974220161190) (lf 98967589650476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 105559827890240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 7453250294686092181516) (lf 66528440295513) (lf 66528440295513)))))))
set_option maxRecDepth 524288 in
private def p42415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6840c6539981fa4e5e2b280d2a72b178c73f537b80124dec427531fa63e025a9c9c04124c54e462828bdca71f0684110530ba61602d29c6c34925e54e2e46f88eb92e623aa28bc0890a2d4e261c980d28a37022428d538787d24bca9c1d3830a354e160359337112d216e42d80b490af02d442b897111e616129c1c01b01a54e062c980d2a6ff03c419e485b90b64df699b806a90c3218405a537b92c620ba9bcc439086648e29bbc43d24714dd642b80b4a6e719cc2c152f5a5ea09fa9b5d36b016925664bc89590f694dc621d8472a6df12641bf536d8eea124c1d1530ba6160a029b5c85d118b25144625369865a4d9e3cc839ea603002405a930110594d9648b889aa607021c981536380c207ec2f88152a6c3078403e936091b3258c46c48e79192239a9b0c473031a231c48b8870a63f4c7c05a535f90b202d29aec5ab0ca218ea974c06325d10b9e03f82e6a6b7251444c535991ee232442a535785d24d5604993539136245c429535181de0cb41ce534f810603bc196932a972f047c0918b96a69b07fc251483d907a2402974c35725d124364bc890c92d325ac4b4534b90be02d247dc97911f54a0e449928306f14d2610e84a4a68f00cc0355345808203ac93052ed81da4bb245bc441107f20fc45b5343808a01ca9a0c56701a54c76075931ca67f02d49808894a67b25c4449528d808a4a3299dc1fd01a50a0e11986cf05054ce64b1888aa66f258c4225335930622da999c69104514cc644a930d06f521364b9884ca4731ed4408923912ad4cbe35d92fb8f6a4bec491532da4ee1aea4bdc97b10214cae02580a680df0184020806ea65301fc02d8233262e0ba4444932792e62252985d30b11154c9610e84a6a647016c98b532183b2069405a8095263f215c4b8884a80df03ac037531d81060104053531b90b602d2470c96311c14c66447891711c94c5e119827ea62b0104989c06100dd4be602f92f8a623010c9315255808a4952454c8a901694c3e0498379109a4c364b988a480db010c0364077808603cc03b530b92c6216a454c85f06fa20d641a88a8a5db020c0e292eca5fb4bf4443530992e2221a983c05f00d94c164b9886aa60708dc18148dd92e22372980c97310b1066e042819aa5ff041c0a852fd92e2210297dc98312ad09c60438270a5f301040375273811249ca97bc835111d24e64bc8938a5eb223c05a883510bd09c61af830084d309a40088270833f02140cf52f3846609f20cfc10d033d4bc61bc92ef816a228c4b88856a5db012405352eb80c60d8c974c235051501ce02f8072929f1e0441dc83b129d4b9e2bb853ea5cb02140cf52e38ec6208a404c7d70c462022120c23f04821f2a94dc64b25354b860a590ab84ee42aa41ec83d12dd4b7e3eb8818a5bb081c33c52db8136152296cc18703614b5e40187cd1072259a961c7d9258520fe41f897592ea204296ac70707394b4e9658676a5870edc1ee4977902219ec9618976a5a31fbc95f52cf841e4b3633c92cb923620e641c8977102120163ea8804a59319e43e885a5123a23f42e252c7809609aa962c7d50b62188c09a85d6916b260c45a52c392f2246a960c4ef09894afe3ea880892b7256c3da487790ee23f64b588fc9217242c4c18872a57b1fa441152bb8faa1c043f58806a573244c49088bca56f23e495ac98312154ace485898312c920163808804a56303e41ce52af8c8a0742956c63b25571ed4487896b12b54aa647c890593062412953c45108a60f1417f48ad92d622b2952c4a525470e6c1c480d2a543008c01286b2a53f192c04d821b03a14a76122836105fd4a6e10c809b03a14a663f386150296179294bc35f05f94a561ae82fea527169c2d784d5001223544b8882a8b4325a44b5891c8b2f165c05f85a0a523114422a8087046e0d7c17f52858ade4a12947c47f08a14a263209288a51b017c1658072a517190c944c225044607bc250528787b2042c09c524f8976493a942c5ef24cd15a604485690976146a1edc7d907b54a0e4b888a2a50302fc0678222a4ff03cc037527d87720f6a93dc0c5019600a293cc7cf0d7e49de408892712d625ea11cc23904761f2a300c7f70c0201942b484f2a4eb01942b484f0a4e715ac28d527180be03ec037526f81e607b4110526d8ae6034a935c6430a8949a62b2926783e219aa932c0f303da088a931c0f324c3017c037525f820e04ea115c6430a91089611580bb044949763a18818901b1f54406525b9dd649663ea87e91011495e34482c78aca167a038c05f01ea0b1c038525580be0b2c038525381f20e82928c7e90fe21c22927c0890ad21452303c6070f821802926c68f1031492e3418818a493158c03284b309e5491e02f80f700dd49162b184f0a4871d0c3dd92418c96206291fc505247b18e491dc811121648e64c18974a46f1c9491ac361060148ce11e82fca463141438e522f92ce24964bc8924a45b204444f895112f948ae3a192298c862062913c5050c7d48963e487bb02620f72911c115033148866f6846318cd487e232846b18792ce65bd8463167148762d985b50051486e1b98784a4330ebc2378459087d485e11e835d052548563288bcb8b5618e25e1cdc70c26372a5e0cbcb082a10ac5e1861317812f2e5e584191a5a184c6984bcb9796184c5e7521386e60c62401c7cd1005) (q (ReplayFast.packedGroup 6 0x1be1b3934080030534000917b237a44048d1834300fa08cc05a912d01ca01bc805830b053e126c0b9406f816a44b403781771f6905ce94182e8816b468c119910100fa46f41a1889320be02d480580db061600d40d49356816b224c82f9101016a3ed48de81ed00c2055c23a81e323ba17c40b991da88eb00bc15080e100fa0d0c02d817323b617d42f891d508ae477205ac0ed262900060a68833016a11d41a28887000243d47c28fed21f643bc150807b061608cc17488652655000642f800110d63eba000c07d068a10ec11982ed00020a849aa4001868a3e3c0008f4890bf01f41a291711f4e44747fd843b01c20694016830b10bd221e4438faf112622560b8905a910f224c1a2807f110e40dc87a8f851fda00bc11980e105420c2c98982e8910f01fc449834503c210ec44a823305da225c4b18886912b01fc7fd90590616040c0d482eb26b60632449c1ed1117018497f40b5906602d423ad0ff22ee05b68ce807d08760d3c119816c816b20cc0a680b521f63ebc23a886b82ee448a42cc6af0051211639d881888eb45c40f6806102a2041c82d802f02ae0a8402d81e100fa0d1423a8173236111d607085f50be246ac8d984578ab6216a080c951113d02d6419814d020202d20b6c2ed112e258c22b40b582da02d47c2817982ee43ba05ac23300b601fc1a2806103c210ec1768897112a258c4b9884511162164460889310d6041c0a881fb02f2038415080b5262e1b0423a849922864e7c2ad913f227649249a3913288eb07841a2847482f307841a281791f1d224e1a2807f046610ec176889712c6211402d8103248a068c7c780e1054200bc035486b868a01fc119843b05da22544b988c103c2410c0bcc49908e905b603f834500c23e9c87a911d01c2078421d816d20b2041c0a88155017607ec8c6817912e621ac44a82ed032200149cd417980ae216405a855b230a17d40bc918a820320cc0a681012455221e1a284579116016c1f493af25e5040611981ed00fe0d1403081510046003c080810f020e115c9348f171f0a40dc07082a1005e4c4c17483dd060a0c1c13790f288e308cc02d807f00d621044b8888711264bcc23882eca627016c9c2526981da020c21d9245034202a405382230e86190c40c87d90fae1ee47868735172e32ca915c833029a3e9c87a81ed00c205440839059056600bc080800f0876078407080571e4201fc44781a1031a4df4436488f81da020c05480a72456088a419c14d106643fc4479176918701840f68150911f46741a7807d046610ec176889512e623040f0888f07d24eb49b8488f80c207b44618151034204049224833829a0d14447926921f601f4419912301ca12640378fff034a00ac0309313017605bc0a8810720b500ae015804522a60a5c18a930ea6d71d0c19b5269868a01fc119883300de49a47f690ef06160ba444a8973114a0a7c995400181b60c2c0d280009137226c0d281a31fa9226e7f981a92085000603f843b05da226c48b8853248a0004049532b868a4caa934c23300fe016c1a2843b05da225c4b1888b07d249a29aac89712c6222c02d8345270d4cae072849906f14c361748895113625cc48b88a510a60de40498493271d49fe18583071fe9491603f81e108764ed40c648c3894249ba447c34522e243d403f81e1087620cc88e80e500de3fec18581a505d6226c48b885310e24ef2432d30d112920ce03081ed02a2003c419485fa6aa0baa419c06124fd0536461814d22f646f488091a3217620cc0b2912c906708cc03e834300b620cc805830b05d2225c4b1888b07de49a2419c2330686016c1f7829f25e6222c4b1889702be0ba482f830525d905360a690ff22ee467485a807d03c210ec1a7823307e20bb42bcc89512e6230423c414d868a4d149db932b21f642bc7ff807d03c204141f8814d22a6139c0b2912289cf0114931414d81b6016c02f822f052e0c5401b827d111e221c48b897110be20cc4298865114602d40048097029a0dec25484e70af217748d59245235d4cae1a2807f04664dac995907ea77b024c000818ca6d708cc03f805b068a0fc49de83f1046601fc02d834508764dac17653bd9fda0c2c174936ba6d6225a9dbc34522e243d48538ffb00fe078421d810506160bac44d891710e206340d281a9223a4c4482c536b92c6222c934532b88760bb444b89631116016c1a293ab24d30a7c97948c78d1249a2437c07d276d064603f808305da0bac11883052656453a0aec10503c2038402b843b00fe0d140ae8191031a068432d918d02c6447407681692772462a32dc65b029a219446384788cb7196c9b5847882bb01fc437894511320bac0b1815d060a44749769058a7771a442cf53b983e21a1c11144f980ca13e29dbc191276b4d6c17653a98ebe209a9add35b10dd230e9d493b52756230c7d38167214d231e48b88c691874ebc4618fb102ce42d2461c495118642bc0b38fae91870d3c02d81e126e2230c97953af853e4eba9dacfb52767059c85d53b1892a4672461c88b12c6230a9d7c2a51f614eb624a849722514eae1f483eb214d4ea67c2816720fd21a64b88868a74f02140fb939880e3011403853a58752116c91c53a383da034a9d0c23504d54cfe99f82eca46b021c91a5247808e491a9cfc0e90aa202d29cec04124e1217642e80b4a737) (ReplayFast.packedGroup 6 0x1262453cffb26223e9c0168f23229e036c18581ef1e42229c24991bd016e02e40b390a7020e224c0a983fb236e041c0279217044a497c2d886410c4208e43e585d5097200a28dec02d044246de0d08093243e213a453c02d01b60c2c1a08379243e229a8d1c0c309213c8e06d830b068201fc01b823105d205cc44b8885083e09624b8c2b31f4d12de25c84b70f9521b60258333108f14f405545798666206224cc1711f4d0a060f185512635076e0f188e882db4d147d3800103de3c840b8814d20b105763f98661104103de1a083070076001611883d505d209644428896800300041f1815d000a46f487f919d069610ec0f082330af20bb2015c1a9080900160b6815d00020f8c42381db2346448c1fe800502ee3eba002cfff2246126487d81a52512454c06d81e100fa3c8c1a1802b01ee21b40d28499053e036c1a18003000a4d8421981e100fa0a044c18889111a4c2442693051102228c04a818f042225c4329857d02f64b4a460c91f0ced21b6360817b23624a348da86c50d8e46dc8d58571118103de14f84990686016c13e888d25ee4c2493088812696228c07b821110da25c2944c343052e036c01b83152425211e0ae829f000205740ed90fb02da3ffc1fe80db07c64a4c7d7802d108e4a2294ec0fb0b314a268d18fff07fa3ebc9d8802d03da036c1a183e304fa08b411791532512484c182817120b6041c02781530ff60ffc1ec826ea51307b40d081a920b6041c9444847a5ee211c03552978a4e4a564788960a52703cc941d28322a64a2e0229260a507036c1a18037045e0c5413e888926122134451809306f20684249926e83b705741a1816d00020f8c11981db1fda0c2c94182e883b708cc1a181db2507225c99c829f04f9225699c926883b70bb4174843b0616402a0b6c15d268a076c8de816d21fd076e9a2800103b63ebc43583fd03da3c940a68894918317d427b414d809205320edc15d268a000494181db1f6a05dc89641db84660d0c1f181db05423e3c7c28499087649f423bc2ed264e23020edc23306860f8c9348889111a4c9c46282ed087643bc24c81db08ed4a2690b928782a61fec1ff528384660d0c1f192831f6a0a849348889264e0ba418292ed250b05c482f528387c64ebc119834324d2222499382ed05d210ec1828f8525da21c60b8903690db15ec8d74405820625e21fec3fd0f861012175d31909d5057600083e321ea45ec8b8917708760d2c0ae8ffb06160bac44c88c5092a49f20aed17b22e245dc00083e3268a3e9c0ae819182ee44720aed0f502ba429c0f681e10876064443681c520b121b687a843b03c2057485381ed032206841a5810310da06349b0887106de4d94175419181da0d2c11081910926491644c88c508e521b601790f5020603840f0843b03420634436921fa66e01aa32dc1e90cb505ce1a08172a42701ec9874bc380f64c7a59cc05b25e9260e02d930a93030364990497f8b5a4a4a4bec04324c11806300860292f30d2c922497381c6160a4b8c34526dd0a0e02e828292d7192c94549638c924a224adcbc31ba925461a4932880d7015c03546bd8f9e1af20c6c07d031909f602d827c812f01ec04b42e980fe0ba20c7c07d031d13ae02e84ea812701ec049450d81021432274c05d09d113b602e84ec84ff016c13f428180b60a02285c0810a15025603d8094929315f429343d78fa60f5a2e4c7d10b91171e3e885c68b8b1f442e242ed80fe0bb22e1c7d10b850bae03f82ea928f487c59c494588c6484a35fc7cf0d7d1ae63e786b88d771f3c35d406d80c201b2499c96b12b5249e4b58932921325ac484486792d6219a490c96b124d22764bc889c90eb25e443a482f92c620ba442c9631109218e4b1886291d325c49ba482b92e220aa469c97111d1234646988d0917f234c45f48b391a622ca450c8d3114121f6469887c923f248448f49139242244a480c921120123c649088f090f7248443d493d92a224f249ac951126923be4a888ee925325444944837930620da49bc983126d24be4c1892e919323244a448f7919223da46dc8c911b5245e48b8946922b251448a4881928a2202416c9731059235e4b988d6910725cc4414811930220424b0c97f1021257e4be88108f6b25843da495d92be1ed24abc95d0f6920de4ab87b4801320dc004483190620022417c82f001120b64168008905720ac004527d887607841a58472a4eb0d7c3af847f060549a602d938c81d703ac0209306a4af192496248098fda202291bc087253948ce0439294a457021c94b52238d0e4a1290bc04f250d44ce07d92568a2b022428a40ab810602aa1efc7d907bd0a2e031828a8a33022428c429380c60a4a147c063051d0a36031828c8523018c1484303810e0c0a17ec08705f90bfe04382fe8603021c180489f810e48ca2ebc7d70bad221e043923689e70194279415180c205420abc06102ad0566030815880eb017c03a40a9810602a2053c083014d02b604180ac82ab01840aa415380c2054a2edc7d70bb517563eb85d48bb31f5c2ec43dd8fb20f721f0c7d907c1201e3ea880690171f54405485f810a488a0ccc0850331065e0428196833b02140ce44f580ca13d227bc06509ed13c603284f0900b1fac40248338fb249f225dc4bb24e9011e023926288eb018c90b414d838a223a05ac53b1031))) (q (ReplayFast.packedGroup 6 0x1d7c399526d83de1244461810f08a9450e1a4823300fe016c98d934b26724d948a15247860a0ba2922c35b0f1e0e7a239c49308e547361f1829524d111ce1f48472a39301849d151c3871603aa8ced24505d945de3cb8818a2b3124c93e83e311264eaa894c1fd092142d632388188933127c1ac80ef269e012c1968498a0bb127c0f78220a00b4164976804925260cc440c4fb18e820cea794c47d01a53c961ac81fd2731042e09d814302160f6a4c1c0f524c125c625584e8806b00d44c146c78082127c1ac80f500760014182931d093302ac1d081c908af1cfc40c404581ea4be2001c2310696040c01d897909320012000c001000645dc87f919d1e52016c1a4807d008a3ec49d7817702fa059c0b89129239242d482e81ef029a224c083900507c64d8c0a980d724d2472c2fa92f703c625c48e14045a2ee3c948bb845701aa0114894816f12fa4172022c0d5233a0d249a2804488af45dc8ce823300fa0d249a2900508ae44a40ec816f02f605940d2905d239242d401b810726c607e48ac815323964a342fa91cd23861b1c2ad8b3888af45dc1a4845724c5471e4648890a38320ec4ab406f83f201840374f25852a0a649a19158808b401406e91c7248e470401c931124c24174022915913070c3c00244578086011482e915900ef06a401b40038002000c02d834300ee3c9487d807d053e260c7d780e102ee05f40b38171224646c4857905b03de05340838fff02a64d8c01685f5236646ac0f18456a36b21040355013896e13824c1c29f21f601f41a1805b2026448c07281d902de05ec0b2905b236242bc08381f902a605449b185f507c646cc8d5855b2696260c97b86c704fa46d4117928d22a5404e9c98fff01e60a7c80990af250603cc1f188c3001e4982809c15f201b4c4482d44ed907e10fa12ec36724d90636265825c816b4c64276407780060d0c03f823300ee0c2c06d82e9112e4ce414f8173082649a203bc003000202d47f6829f031a01dc0bb93451f09063678b81ef01da053481b817125f23e1205ac07f00060d0c02d8001016a03940ec930d053e05ec0b2816f20223f8c7ea81f9020e05440a9936307c617d48099269031a4032986c0b5000600049a2817726194c3e2b784f0a61b0764072807f0686016c14f817b02ca05bc7e18f791eba07e4083815102a64d8c1f185f51f8a49a40c68fba806f0c3c01b4093805a035c0495309875210fa97ec5250129000e87a800322e14b163c98818a52703c40e5853901514a2e01384de80ef01dc877527f8faa206290fc8bf0f69463e35b825a84bf04ac12f8028a0c3225417448a39146124205ac003053e01de0018341000202d407088f300ee02d4001906101f603841198341231e4c2493f830b005a0ba490f8896a4ff016c03f817d02ce40447f18893020e0f8c9b1926920260a0699c8280a31f08cc1a08f0d0616463c99e82e8a31f2104070802d00d5450e13e82ed07c610c4248506180ee02d40018001228607bc070823300b60d0403f906102fa059c8088fe31126041c1f1815326c649a42fa901325ee463c80652138ba613828a1c003046602d400081ef20c201dc786506181c20d0403f830b005a4c32786c1711fa925ce11492c5044101de05a80e100060d04000807711e701fc0b8904300b605f40b39141211a07e4083815102a64d8c1f185f5228649a489d888f83c6063697b897082db06349ad82ec80ef02d40708003046601fc00081ef01da484c0b8807681ef08e4137407781da07bc070805b068201fc786817d02da059c8349053204e012c44781c900ee08a433686910d0e419c835881903c6154419988e9015623cc28e897280ef07bc786804b111e072407680e1046601fc249817310320c144369061006601dc1f1806b25fa49a205ac00304660d0403f80b501ee3fcc18580db262903de93f80d501b63d249458ff501ee4c447ea527f84660d0403f927f25263d2293fc0f3251649fa984c233068201fc807929386164c5293fc23306824a4c93f9308816b02d49a28f8e82db08cc1a0830702da4c261748413112b225444b40b5800207bc07680b501d24e4c77f8fc1029a3d7407b8f9d0096223c0e4930f1031228e1b38820816b03b400081ef0106000c9c98eff029a3d7407b8f9d0096223c0e49317060a02ac0af8f79016a018428e81ef00b60d0403f8fc100ee0f8c934889125ee4c2447b88a326523f243bd855306fe4c7c2c3532986ce034c2a5857326964c860f18fc480ef01dc0a8531f8cda124c114531784660d0403f931585d205cc44b9339082609f2989c4ab09d51d663ac8fc8a61f0ccc29d80aaa6170354930530591a2204297fc57101a54bd60f792f384524b1632281d2a52701fc0b6817306163fd2909d2ed038a0c140b98493044146f61a0933105d146de4798582a31f078c4b8c55b269501de011810f07ba09ba001c00300ee25c2791d2b50c7101de15a82ab231e4a348a7400380ee447400181771f4d14de07885370155000e03b911d01ca4d147fd81a509360c2c1a0807f2426000c0b948a78e7a0ce201bc0370462024e049935305d1126618281a1263905b603f8307046205ca03bc341000205b47fd830b01b612644b8829501e601dc82c81a9006a024c425933d05d208c48a784e7808a4c1a24ccffb1e46453c453905909ce) (q (ReplayFast.packedGroup 6 0xfec41087910bfb0e841d18305052a41822f6c001000e00ac0f08067006e17b40f68479276517b607c82290d2211de23c817d23b50a060be90d680cf0d24119805b00fe127c23b82a502fa059c8ed90bb020e07b4449815326c60f8c2fa91dd24d2223c8ea40378002001c01581e101f2019c1408359093e07bc1108229038a071c0b3803700c2041c449815307ee0fec33088210d2617b431085fd027e00440068013009e034c98c833b0ed61dbc40986b30f9517f63ec83db10320cbc3c583a0806f07bc152817d21ae1a1c01b90d903c6450a176c78b10410a0607c85fd0502075c0f681f105da4eca140c34900b601fc114847923b20a940be816723b642ec3438281112511e6152840485db0d24119805b0876453c1768899118a00dc1f884788bfb0d24119805b00fe11dc8ec82a502fa059c8ed90bb020e224c9b1828187c647741409268865b03e497681c500920cc419680a902160ba632392de83c303e40f0849f03de0884114864505d2074a239c17120cd0ba614183590106459c2a5866305d2078c0b8906a85d30d643aa91428507059c0b8902683c30d2482f928483b308cc1a4843b05da226446281e108e500de86a855121b100ae00383490466016c03f8001005600dc7c28f8f03b2196c2fe80fd1ff605ec0b283591f863de408381f926c605440a98fc507c617d47dd855b26be4d2c99392f705d249a41418305052a3f243c8839e8cbb192440c45fd83b20d24119805b00fe3f042fe8fb502f605947e18f79020e07e49b1815102a63f141f185dd0aa219cc9af934b11d2217499392f710fe245417692690cba10a40c382108bfb0764119805b229e15442a78fc51f761b147bc810703f617f40a946c584660d2421d82ed1132231408283f112f2081493e465b9f1e05bc7ae4037800203d4003897d006d10161a49330806f00dc877816f206d00de03880f506924be444d8077006e414c0b7911a80ef3f540b78ff28057001c1a48233000203e4015807726223e1477f8fa7080a088411481a1038a3d2492680370f2e3e741978ffb06b20e82202c3490466016c03f81d703de07b40f88fb51ef23f1421d810507e2196c437407781f208cc03b8f851eba1b140d08405093e07bc114869110c305d47e146c581f241747fd4077869201c403b903721e61b140d08037273a3fb2362c15f02ea41fc887869124c901de03880f910c201dc24f81ef04521a3c97c81d284bb1fd44104077a73a01da015c00101f2001c1a4823300b609749888f851dfe3f040158fa7044206840e281c71e9200dc7ce8ffb06b22064197839d07420a5416487750f163f1c7e4855322861b149904ffb869208cc7da9329087607841f4842923393e9e24f8fb508ef10ec23b9158897b1984349425d800203e4003823300b6000c25e8f851eba00ac0af81751ef23f0c0308fa70342101424f825d25e53e9e01580f9277208847e2849f03c615448a78fb4897b000400380f9069201c425e903721e60f5401d8299000a00d402383051fda440c02080eb263a072405582cd07c2254629f8951222512f60008071000e03e443084bd00ee127c97a44bd897a0002790c00101d60b3414a804100e203e4003834904662254081897922be477c01d83d5264602ac023853f23a2254639d86b71a29218603880f9097a417403bc349267a4cac430900b00ee457a430c2330532254225ec0f925f1064614a93148057075c0f781f11f6a4cfc7e2400381f20d247e0910d20ce01c48b2803b0532001401a8305201e011c98e80410006072405591d90a7e0d6424f873f0741001e0158fa7000e06421a5c4bf097a1f2a003c02b1f4e3c84000800701c6035c8c48ffb02e24012003c02b1f4e05f48c58167214e00040b89059020e4d8c8c681ed02a617d48c2855b21ea078c2f688930ff6177407c80571e42001c8bd849f07ee08a411087cb0c8a189440c88210e4239d42168dd0800f01fc1a5914f10c2001c47384e8a67f15448a7402b800203d44be802aa29f01fc1a5843b267d447607a897c92e7190c29f402ba0b200ac0b7911c80570004038914f20b243d411880f5008a3fec015917b093e07bc4b9505f854a4cc244ac233112a417a985c13f0c920742021c04326154d467f980352235250e4a180d901ce403a4a1cff301ba44fa44bc29505320a9c7ce93691f8d1d6605980b101aa225c4a182e9060a0e843ba87910eb14d3e499890f0c71491e1f183fb0cc649a441088890eca4c9c92383a0a68f410c06c8fd4a67b4cc482f900b006a457a998c233112910167da84051eb94cae14c9052a387470c98e532984663ed444ac43b07d22254176532384660c141748897267249a41f4800522bd4c7e3b28820a633041c0fc835901f2127c44983a1073a054c11483fb05aa19843c78820a62f15c427951c7876e0f6a8b4c97d20b5459e03081f901a51d5614d80ef069208cc03f805b052a0aa49a8839d0746459c18287990f1e0ba48b2875522d144563f98661104925467fa802b20a523260fd81509123072440c47578ed620822afc55f0aa244543c8910c8eab4c9c2a9935e8d8b0d2440f8fc90d8a1d548e3932284bb127c77f83590692020c24c80d31f3a152c14c914303c63f1412e856f1f923eec367895126460c1444883a111921dd43ab5315a48e0e72986c7392507) (ReplayFast.packedGroup 6 0x22e2431c21d0945218648d867690bb06342d3890f10b323f42e2484d872e129a423c87d10211e5e13191c68eb304cc2ec4755926e25d2363c6190b8a170c08b84c703aa15240ff85770cfd0e0e1c193888d8b1edc40c46b18ece1d9406985fd0b2a1a5a32dc76701a517f610d821501a517d60ff86968bdb04d41ef41b5824e06d22afc6171005126637c880288f30e44253447787221292239c2f70e6111c64ba83a9266a111222bc3b9089d10161c8879e87f70ea4222432d92d224ea176c38b09410a0e2be8528850311940f2c20903650786328935d03b3243448d934d0cf107262b2859501a5065e350871e83231cf440c418d8b4e18fa0bec7f3105105e604180ed01a505b6325929b01a6020c0e841298da624d44ab40eb8a2e146c25a822a81b3213446f40b583e203ec9cb40b38d521cba049c64503a901de08688c280df021433180d3002e0662034c1f3021a065a033c7430a8d011633580438fe6208a020c2c926cd00ee1ac8457073d00de08481eb0372065a01ac26904d60eec1ee402b81ba00e42928096800b0fbc86a4003860e08c48de40018002000c8b880051f5e21ac0028faf054a05f40b38171236242bc82d81ed020e054c9b185dd0bea46cc8d5855b065a3ffc01680d700d6210446e84e9095212ac8d380512425001e0268846800b03d4002912302de45a2002c007235e001406e80451ffd001e98880f520b605d40af91b1215e1a44938804503da499400780750452230c0a982cd072e1fec40381d30b2e191c318400580e2454c117805b21f646bc14c900d00e2454c03e810300760f5402391a7008a3ffc0d48525012a213c4318885105e063409440038002001c01580d50166000c03480df01c6035c00290ef227e3fcc041806702ce11e4846912d020e0d64037916703f245142b1815102a644ec1f185dd0d9e02d49344005800a00d47f6832d10e100d601a832d02fa059c23c90111fc6402c34881ed093e08a201ac2831e1a07b401a928508ee07649994035810607b40308359093e01bc8b38f25045216341d0882106621edc9264005a01e0cb423940038056035400180051f0a43bc06c92f91fd90016001802b016602bc06a80070002001401a80371f1e3fec06c820d06b205947a488971ef2020c030810703f23c940a881531f8a0f8c2ee9269111a245432f4037808600aa01ac3490cb601c406a807524c20a54020934700ee03649a84005800600ac0008005223a3e3c0738fc0800b250c06a92f90cb5000e001800526223e12002c0030056035400382330002024c1ac849f03de088411481c7000a4c443488eff1f861d6440c816b26721e5c7bc83a3239a224a002c02b01aa00040038003012607bc24f8221038a4c447a480dd1f81000e01580d5000e0d2400080031f0a40dc03890f300760f5414c8047000a00d488183051fda4c740e480eb00820f84166927112a202aa001c02b01aa001c000800302f200dc0f6816d093e0884114864503a606444308f5c82f31a440b6849f03de08a20b6c3491ff601c4938804100ea0a5499e400380560354003800102da000c0f680dd02f20d6424f8221045219140f08eff1e92126440c8331073a0e843ca82d483c307b406a849f044208a432281d3032307b424f822906b20d24119808301d6459c14a924724d905e60158001000e000c06e83491ff601c40bc8ff505324cf20bcc001000e3fec038816d02f206840e483e11e4105e68e1926e82db00ac0b680e702ca43520b6c02b01aa07840b6897d1f1d05b60f08191005602bc06a8007069208cc000809306b2127c0f78221045206840e281c70d0e05e41f7810502da10c424887f5080620843de88190f1617f20f0c19103c242340af904283c300ac05780d5000e0d241198001000603740f08359093e0a040f781e485033de48138f131fc601c4075909f052a1b1a0f2c2290d0e08840d0810502da10c424887f5080620843e487c707820f0c0af8f5d1faa017c02380830082034c0148571098907867fd807103c242ec84f8299080907860f0815f1fa907861a480eb052a057c44a41918056001c0008037032242340b5914083230354049849f03de08840e2817902d6481406e901082f3435406e8fe281274c447fd4037806e41a40af90d6806f05d40b59026805700ac01b8179006e00ac0038093000e00ac01b817708f244b20b4c6b110b1024e1a482a502ee23ca033c17102ee410a01bc02b000e000407c803702e240dc033910d012605a4114869102fa443a0b4c0f9019a033c0f781ed03e2440483f911102d20644887855f2775024e1a4805b00fe127c19691011fda0a940be816707d200b4887907f24d2041c0f692f726c6054c88884710bea4d2c2ad910680cf05c481b8f1701f20d24119806703c244041ac81ef044208a40d081c5038e3fb40be816701262064887907f060a1a1c44983a107f60bb20f0c06701f20d2402d807f03c208a4152817d07d249a488792f70d0e44442a881e92695078607c80cd03e244442a8819103da41fa0c8c3490466016c03f81e507e24d2c97b9365032249a2033c34900b601fc24f832d22023fb4152817d02ce0fa4016910f20fe49a408392f726c644442388551269500de00080f90056001c1a4823303c200dc03385ed06b207bc11486910d12059c140889307c6)))) (q (q (ReplayFast.packedGroup 6 0x31405b859d011220fc4f789fb13ca15f42828005231120fe1d78089010e0b8441f90af07de45c241fc2e108ba18d441f4ab7818a02dc2ce8089010e02145838af500022c6c55c86350afa42041f790f693e718cc4d0864b0c921fa440386eb257e193c0478a3322ca03140448021001a021c00f80850e0e1c0413584f310421d1c3c784a7038e18ac1f086090b4627cc4fb8acf15ea000451492850c6a048c81849f38042003427183af15c227cc5648ac70f9e3f924f9c089010e1f447f289f3156e49345844fe5875e1f943518129126609dc49d89c3135e491c4e34ae1958a2bb457889c50fa21a843f28277025118ce4d0881700f2023c51991650112021c04287130e661cd400087e9100e1b5432780c50c661f1495f84bf0c11268603c87e9257e182c40386eb0c9e023c3ea8a33075e459406280b701060084006808503a2074c40c81171fca422c843873b104a2084236849f0ed22684319926109e61c3430482cf0b46092457089ed158a2bb4559845d099a49e2570c63515c222e42208ae588ba278a570c92111fa17145648fd5158d18ce1d789eb15b22b94570845d0c661f94846c69f0f9e48e2845c7871041421e3ea8819018a02dc0448083257e1d142cf93470ba615027f2c7d51032023c0448087010a000438987e91042201c95f878713424d1c3a24fe1810629f47eccfd91fca147c7f04fd98a42148c861407980f2177406280c10fd2201c95f866b104226842ee862a93431f540448083003a007c042864903a620649a885cd0ba604d43c3854107921f2c3908744930f192c9a3408f8186007c149934d011b1fac40340798bba0314060866b1466459405b8021001a02142789261044643e40a5907700f22684328899e80f3078c044808300f2021c0c3818513da261c5758657040e421c7ec908d21160b7416f808d011e12c49805077a0ee05dc7b350f9829642440bb8f7ea107061c84183ef21f14d4606280b70f1b1e342cf534d8186007c145870505254d2e2be92d2a68f031405b80890106008400684e10a82151c3c9859ea67f13842a0533d9dfe49ba817c121205d4cce312897ca663106c51950358c8640d2997c5b10cc24cae3f98602a61702240418021001a1cec985518d8e7246327f4c4cd0d713f5e7eb83ef1fd14ca6266932792ba4c8e48085c2a643141490a531d8c961512022c045104d4c662368822a62b1f1c1ed50358e7e40d2985c4e10a8d4be63a38822a5ef24a445752f58106021c1c891d0a507020c0429282a5e7045c0e952c98c82188444650e7931a0c14006801f010a09bc4d182552062439c0ad9078a55306b483b5285a50a093c12a89c6a50b26cc1288a22a0770b8441f50358112020c2c785449fa71a8435d41a5933e2bd417081a3810e40d40d181a5035240ea0d1d0350106021c7e981a31fdd4a0e322821d03a149f637d86baa4e3141431c526f8c3649b62d385c4a4d3169430885c4a4cb1f9c0a586110242179495485c4a49b13341708505234d491e35082e10a0a1c7a909c8b312054816041801d001a021498581cca3bf193c41251dd8c9e18ea819c083010a43a481981ad1fd147662bb8f1592be20ec3bf483f810e02142228f15107d475639e87350f7220628e8c7410671473617084450e36470e49e88ba929f253c4af51c192be24a435c51b384a23f5281ac083010e02147f590eb035a40d28d8c93d0e3546be35182e10eab1d5438d51ab88ba45028cec95f10761e0a8c6c089010e4a0a8c2c6fd0df227328bdc263067522de0c388b6a2d3198434a5165803a03040a8483d907a17128afc3690f05216642c897aa2b33bfc2e151538ebe1e7a8a7c35d047a0a328a2c2bb2741450e02680aaa2830b842764243848609143e5513f8f96091422a513ba42a184c3289139921a246c33c512d846a0afc146512380b608bc41545578102155c474511da23a19bc33a9138a23b47d43399136a23707bc069506981f207c406944e783de41a214fc29f1f660a948bc42b381e6139a14fc2b5053e0acc7d551118df239ba887c6f30dde39a2879c06121e5443635086bca20f419c069808508a9440e3f08802a20329e42668a94a1f723f449d50f58e6e1cec28a50f380ca181a86cc571104112fe2f784bf10421b6c279506b8fda41aa001c717000542ee027813ea0d718943308602a0d30d642485067810e0d7c06950618ad2493c39d8730a0bf00c4019901d10da409282ec11325c9416e4168842a0b31aac3fc87caa0a70e3c3a18865813a0ce2173c34106f22194173437f8ef60dfa821c1f3021a0562808c56f09ed403e0fa844b06be1242806c33101de02aa805c47b077e113a802c64b014a07527fdc4a71e4a1a6a7fac60d25913f5634f86ba9f93169430685c49f8f203c34f932e9f8b47043c04fc38dfa200a7ddc7c307b9050e3208818827b050c007813c90eb21d448d4fb5821206627d7c69d0e5d3e9e39c88189f3b17547c2c7c1257d3c8635c8f17924224ea272c24907b5137626e801309c93c4e4af883b0f093c3607880aa9dff24044b0497d8fda4afa4bcc3b908a9254647d89250d721ebc2e1494387720f7a479c3b907b91c764ba89370e3923163fd860891330e5c3ce489788ca20e244ac95f111f24f438f488d8b62175a43fc3b707bd21c63ec881890df0bdc22a486b91fa) (q (ReplayFast.packedGroup 6 0x10c43a389a915922aec56e86970d2617f45384add851244540ae83670f9a1d1c55d80d30fb61884564866115a203ec538869495772aec5af8af895a3034c2fe80f114e52b2674e8b5f1cf529ce0e8809302124b92538c7cd051205743a3860b0fba1f843d687ab13f2048421685c510d629ca4fccb9d16be2e4a4d4c4310fb62b242c880d322ce002c00b806515a229c44fc8af921e64b9430492430d2204ec4d48187040a40ba564c7db0f561a5c349860b159249ac2a08743098e25849918c66959305e4076806100ca27e411092430c110fde044851b0ad2145c00d86ab0b6e182406983f70b221f2c34b881302f203aa36dcd910ed2364a310c66102ba445431092c922d24cbc349889307ee16c43eb85ff0baa492436d87ca85131f7c75c87dd0fbe3b143f08d750f5a1f6c3d587cd159237e4144846d091a123c2438db508b22b943278663103e2b74354881112ea22fc95a843f0c720b6c27d873695cf1aa43d687ab01661cc427d82db0c724ae421f4add95d22b9c0698add1b692b965748ae70fb620843a3876f0ed22b940694b958b222dee2fe8a1a95cb3b1c3d687a9228231c45af8e830e862b925afc7a90a0a2c8e4af893d0e312b76763923f1d062b742208b09917a244c31d42898fbe1ea43d587db0f5a1f843ee8ac91bf23b145748ae71aea1f3441288230c9e199433187470ee21da40698b091b6a0efc7638ae915ce113c22882db03020a24741922724622c7e49e89108513034c2c8828905fe02743a18ae085130a241ff4b099d8e116491f8e8315ca1d0c6388add23992b962c88ec715ba4734638809d15c303ac9354add8302061c94f8b98959335d4762848113fe199441187710cc62ba457380d3043e128a539c66114e638144ff8d8094e744540ae836708da2b245388e1514e634e43b78769091e121c0698e191b3610fc22082e10302061c61e8b7b013219142fe81d0959344540ae836708da19844ff848508fe364451f8a3d1a4a1dbc3b4843f0882034c6c982e10302061c10f8c2516be02649574ac7958e047c0918b94958f2d340908ce8958b0ebc0c392ac9357024423589aa95871fa495e878710152b063b18ab78fe22082558c7dd10052a762d88a438ff61f2a519c6a10d71286e322869693ff1fd4240882493e71ebc2df86bc93df205c0e881cf009202aa4f5c8f11255279e3fd85fe93cb1a847908718939f0ef409783de939b4a544a449c98e921a8c38c49b78e86029419c49ab836e21dc2e3459d8b3a1fa42ce8807000a4bd4386499b822e0f8241fc4a106d21e02345c7e90e1a201a2cec00525ea1c2c00292f513361674061801f0516001497a91650112020c043868b085e26dc4d5873d0e6a271c19c833b0e661a741b482490e8e1e0441f86ba9357272406280c313961dcc3a490e507de46624d0c2490d7520fe490894c8deb49dc7ea468b9486105c4e7459d800a4bd4552859d13821bd454e459d800a4bd434587eb133620fc2ce468b8dd6001497a88070d16266e5918a3f08322732345c68b107f1be437f89c68d171bac403859d939e1bec588408f8106021c1c5826306690016524916514660014941883f2666023c4f592591316022400e800d010a189c09d89e70b4a04840a592652032409c31a89ec811f4a0c4cb808f26664a0c8b2868b030e496404280831fae024400e800d010e189c09d859d0d1a1a444cd89a115722ac4170814b20f5268604480830042003499f499b801a02240108087010a1c4c985800109c22ac40a58fe08d17117404793332506022404380851342266c170800115ea1fa495f862722ca020c010800d09c226ac321868b15b22acc0a58fd893574c2c8b28083003a003409d8ad9158a2acc048812102963f3a4d0c46d0fd2128c95f86871049266e99983af087e22e447e87e9257e2b643138ac5024249a241fc005250628cc99889ff135620fc58089ff08ba4a0c4d583af030e266c81d8b1e9337190c39d92df261520fe8b280c30112020c043801f010a2b04048883f05c22c7c58081871fae0a4c4bec6a90ed21cda41fc083010e02147f58187160106963f286a32471068e3f892e280f31f6c98c4005a6622ab45488ae5133628cc03c8005034606944be860b150a2a342d3883e933b094435f499b946601e400281a3034a27ac56e8ac308ba186c41f85a715b120fe3e88083010a4b344b081ff12020734319c1170b89069604180850c9220240e98135081a286a0d1c00500f2023c5199165034a20240d1899c834b265c0478a3322ca030405b801d001a088c09d859d030e2a320d1c0c50182021456c866b2105001603c8a3322ca1fa400281a3151a023c0448085010e000440380c1016e00740068635034a088c09d859d1316439c1f084a7059200d22cec08501063f5c81983ef255240620d2c0c1016e0034042880915ba26741119261040e41dc1f790e883471fa406080b7010e021438981a5034620244f58add133a088c1708187040e43aa0d1c08f018202dc00e800d010a068c4c58187044604ec930907707de40ca0d1c3af05c2193c06080b7003a0034111813b0346266c3e8882508da46aa0d2c0c1016e007400689ed15b22024111813b034900160478a3322ca031405b80871342192c31989f30b3a2adc00289ed15d62bf455982e10afa42c41f79172800b) (ReplayFast.packedGroup 6 0x38425c9c60d0c2637ba444c2350525220e441888896bf01340534b3980fa04140ef93009637184430a8afd8c2e3a8a564c0f515912be62308ae3874e48e213fc6cf04fd2b7606580c90e7e2b8a551c64b03a929e62d385c2908308bc4204a71a59619fa4dfc4b126f526c6318862f0c8e16c42ec49858f921f0c304423384662ce24c0cb2106e629d2452c883114923763a0881890830a5c538478d9f82148c7a543eb8fea0faa373c83712c91b964d88faa87df1f6492043e980fa26021d8c6e70f7e1b9213cc743014a1522111c7f10f190526258850a80ab095435f403580aa00d45748af8818f1a7c35c40b980c2017c56e405595a200d60a4925900aa188c58a803514622a1c0a583b114622a3c06580c9018e02e403082a502e205dc58d840d04f21c1c5068a9b154615f453c864710e21cec3b98a9f0e924254111902c8763031c05c806300c205c40bb840d203e42145068223826a088a0a4c055018e02e4031806100be05247b6815f02ca3d4c7c48223026a2c4a0a4c1491629015658a88dd00aa05260a4827914622a6c032806100be0fa41f78f731efe3ddc40f86cf1f0109e638289be8293105c5184055806a038c58a88dd24b2182c4c28a8f14622a0454a8b1b052a1c143838a9b15461f9413d82790d3e15ec5af87d100aa00cc265806b108223a44158203076216a457e8678828f05240a3930096bf006c00584e102ce019403090c7217e28c458d83e90e0a42e454d881f0d9e432a46ec03500c6018458c85dd172623740b38b5f21452376518803301c60194031806102ce105c852806b0a9e12ac42088dd09d12e4e031805f00ca018400b800b1f4a3db42a7815f02ca3d4c7c4813b038a06847a080dd16be3e8c25580390a4a13a406c809496bf006c00584e0963728c420b89be963318ac92c4b158fd2201a589ca31081a283257dc5a50b852ba63f78b1295cb1fb403280610b621812571c73b0ee500d601a925895bb26ec56e816f15bf05947a64add80c226ec02f8adb9ed2057c7a849bb82ee05c40b3901a936b1fbc40349b1852e3eca4b5cae925311e4e1f891308f1b019403187630dcd19f623f84a487d7018c0308487077e101a01ac7e9100e182c3ea80cb01721e341f580350b3e16643c990b4806b1f544b58afb018e02e400d800b0446192409a881907c20f743e480350bb21d0c26f43eb90121fa440387050e0e032c05c859f0dd6031c032806100be2bec1148ad107d626c486781671f790fae0ff806300be2b6c5718adf146e0fac33e849f12360b3c49282491fa926c60318061153628c456e83eb0296207c85486cf21bd25ae4dd8ad113611e3658c87e9100e1f5406580b9162a2b942cc878d0f321e4c95e8b1b15a225ac4d8c9b5081a105c4d849b5936a108c500496b90e225ac2534b1b8192031c00b800b13762c4c24883b9258a0f74325813a9627018c03083b7080526ee58989bb083e26c2589c4290846281a572c7e9100e031c05c806300c22b941fe848104522bea572cae500c6018402f8b12962b1fa440380cb018e02e4031806100be2c5258cc7e9100e032c06380b900c6018402f8707162b167c57d822915a22b94589cf7b1f520fbc5184ae580c601840b390db215228c4572881f07d52bf6499891c95f7018402f8afb1ef605947c84afb82ee059c8474af994ae2bde20f8a0c95d3241448c4ae580ca018402f83ef1ef6433c86f82a50d9e26fc3828a9a87d7018c57283eb07de45f2572c06300c242a41f490bc95bb018c03088210f1a46441f790da8f1b032c05c878c95a3018c030848107f92b261668074957b08f48a7838d05fd2aee1fc81f915761b7c23a4abb87f2056423a8111021e1b743e54a7186862ce213fc35104fd28fe09f81390c921752476c54d0a3e142c26a88d911d928f6354873693f7033c05f8228831f040c0d4818e93f31fd441149a984820a2a36dc0a7248202aa281c0ed0376029a27fc5b707ef130c3e542898852107c5de41838fc20a2488a8661030613fc1fb842d1b350fde14487e1222a060c33084ff090e0fda27fc9ff08fe34920c2c7d924b9060e3f08289222a060c22c8d4d0902374a0c1c431051244540ae83670cc21f743f081830db6123c27f8b1516263bdc3b58503030a2e9a281c289222a1f7427f8edf08da1eb43e688b689ff0a2488a87e10fba05740c186db091e10c423687ad0f9a1da477184ff116e2eaa27fd11502ba0d9c3b7876916322c6c33081858c8a17f45688696830710c4144911502ba0d9c3a386610fba1f843e681831b2228fc51e8d810ede2d7c6ac8185090a0fde2168d38830b190c24880d3043e164434b4183851244540ae83670e8e11b43ee87ad0f561ea43e6848f07ee1904321864515922aec4fc89a90ede27ec57b8afd15f63a1406980d5102225d44b088bf126e240421f84410e320b941718183030a140c27f931b105e133c09285c693f7190c32289f90f5a22da4d4cedf16be3a321fbc289222a123c24087ad0f9a11b48a0815d0e8e19843ee83f7017e159c3b7856d0d2e322c76f8b5f04423a34052874324d50fde3ed82890c42445424787ad0f9a11b48a0871302ba0d9c3a386610ee60fdc4d4800d0042020c4fd8afd16be2af4270806693531f6c14491150cc205741b38713091e1dcc1fb862109021eb43e6846d2282))) (q (ReplayFast.packedGroup 6 0x2cbc20c8b5c90e7049c10490e521be40e482586b710e52f4e70d8d3708322f4a59dc4b50986130427d936f0a9220543e592af0fea1fcc843888f26d22d4c592841916753a866f590b91bcd2dd670490f716e905ae28d8025033207ac0f9844d030211f41799275067a3c1478f87d326ce146c0128013028212d426184c105b613ec13690af22ce118485c816b0aee490c72d8461233245f20b5c549102a1e8c3e582cb0fe618bc56391731d4205ac8235173a2e6108492d5173a08a411a8b3d0af0fa64d9c16d84fb24fa3a0c6f38b6f21713a0e8b98b6d10bb1f4c2348127217221746ff495b8c5e256c74150af8e0e49fc29687a29e3f3c1419e851b004a06640f5844b030211f417993670a360094009814104da3c7c2bb852d24fe42bc71d4919a56a2462857cdd1252a45948b39073215d3c7e3d187071ba238ec8578f1f1cbd3c169b3851b004a06640f5844b089a060425a84c3098211f427d93651e0a4dbe2968f28a6d3119485c8d011a16345c9b48cf69e0b0cf4225844d05e60b6c2a488150f461f2c78887f31e094da6104913a9e0b00940cc81eb03e60604009814104da0b2c314888f1e0a44465b791109e0b10b4782488f911e32e29b2d3670a3600940098141096a130c26084fb19da3414686818d121e25a49b253678b1e03aa9b2cf29102a14b43d187cb208a1bac3ed88031e22347a93ac44b0a623ca2439c873256a06342108eda9217242c0da488f997a33040c686a1111e2442794c8190f6e209223ec2f305de02241c893650a36006c01284b526ce11f4794852d0f3e49d485f4f29903215243de85931e52114223ec39126ca022404e853101a6206423e87bd08a14d9e225819903d612929b2c58b26c315b43cf4b9586be2e548334dbda1721c746df87491b7942f63e990bca6bf0e3c19e535b881229029abc461260b4c1424e4f399e72281a78bcf170e3d4d563518836a6a724cc49d871ea6a313c4374534d8c164afa5b5cb6b075213b29a3cd1d1a2a20e437c9134a67f0e9c49952e38fa642e4997927d25c618643e99331824e2162997ce13263310246c7530ba5fa429621090a4a5fb386c974c4091b294b8e5bb841516b54b7e20a8d649e0b3c1468852d9882a328291bd2371bd511c63e984711b614b2e499893aa55f1f343e88cf0a5533a8c2108de4a4fb49f4234846116e94a5677684211c194a4e6858b4b1a1a32fc3e786a108ca225293ed27d1dd64a162108e08a4fb1f4c85c5265881e361a926c20914e1492685c924388423aa291bc4211d5d48ce22d846916d5428e408895f117e24f4851522da1722fac2128ea8a3e33c5c35d51cd8d421c7c49d89210d762e448d9c6f9171d466630c8e6aa3232df42128b26a2fb41cc85851738fa218647358dd522e3118485c51678c3239d28b2c46908c22de289ac967100544c6660846516992dbe898846908c22dba898cb4508ca32e2888cce919da43e63e790b8a1ef11a485c50f5996a43a62328b40a1cf2d442328cc4a1cb049c86f88770b91437e10481b0a1b705ac7415073824e41ca867ce132197103c69946018c16180478550bf87221282839c2090cfe21d40d8506d847a0d74181503d904e20943f882989e3f049c1048f03a07a125481f4f0183d6128a77ecf011e06016477e4f118fd22092785c6190c1a3932784ccc51a3e3c1e20a8ca49e0b186c7414efd9e223c1c7848f051e163bf40f48039069e156c06b8bc296cb116c2348b649e3b3c7433786751e3d32b66748b45195a33b43e786a108be2252823d04720da19cc83950bd88b611c285cc6a111292d8622d846908c22d82858c421174942be2108baca153386c852c40f1a6d411630590450cde19d488e85c12091411682291f10ce244d2851c71f0f621a842228cb0a12b32c422f8b4ca11718643068cfc9e7310545004f1d9e3a19cc79c50879a3e2eec20c8ca4a0df32cc22f8b50a08b170483786712089421664a841519b929ce3228a72897f17cc25f505f805e417a12fc26504bd05ce03f817291db12b4476508388ba47321bfc0e906fd01be0fb806ea103117c96c4abd86ba2af2144c42d05112a763eb8a9ca0771bbc888503381ba4bf2818c5a524c9010607e8040991715346454ba786ae2e9a13cc64b04f140be321930aa03f07b40a946218fe6188280dc6ed1fa92ef60fb8bbc95cb188c5724fe583ee217a7f0c04925251cae3959236913f0d7444f4fd7896a17627e7c7af0c7d3f062b9836101a53ef62b585169f6715f433b4fab8f86113a7d4c4671f4b095418e4fa3843a286a7cec7c3251d3e46916831a9efb0efc1ff4f73824649a27b0c25324f93d4e40b8f9c9ea3248435d408d8e0a02327a5c6eb100d3d0624089f89e4311b44fc4ef78de246ca763c35705213b16011800f04d93ae687a87309d3b1f242014e8d8772114215dc2bb25d10a662b683610e5a1dca13ec22f053209f2742c4cd22193a0e4dd8f7d02be3d820bac6410bad05ae4dd816b02ea3d3273dc42d084e32d26fcce6b0dfe2f826dac4cd17ad366e37686f91ce13646735910f1cc9356635680289a4b186496b4c8b895a147c2854c67847a48ca5dec11525c92eae3f985fe974f0b0c36c829084bb097424845138e761abc289872e87470e743a083a2973b03e41108229073a0e8c5ccc64511b92e4e5c98de50c1e) (q (ReplayFast.packedGroup 6 0x2d8238ec87316e61b1c16d84fb05e62da44078dbd0e3a1c7c350932e9b7b1f4c76d91711c0d2dce363842716e5364e70c84151b25032e00d80ca9b770e2c19e4b738d8e0bcc4398b691c36203c9744b6596ca05aa5b0cea922e237ba5a8c18103191c762d380a50c9613ec49d893f11fa244c0c6818103a6045c2e384c704f215845b046c796ca0b6c27d82f310e62d445b4880f16e61c743638db399e236c665c841519311b1e0528cdd0b4e1b1c68ed2d919811b1e32586a10e3e24ec49f88fd123e1b1c656d03f197d2dce6848cbd16d7105464e4b69814a192c2b6851b004a004c5b3844b20792d9e09f81d296a32d9443982f31a2a33b468e8d1f198a1be45a8880f1e0d2d4668285a71a3a0294325856909f61d1c2b682990a361fc426084b516e609e42bb877f16a2252a5b2c0a50c963ca4362844b16c3146c0e98b55804a004c09f4b5191f624342e2818d022e06040e940cb8196146a5a4c4c30a35203e2438b6a8f4f192c4b3896f11f6247c363471da4521edc41043fb87061e7a0b5c2db09f605ac5a883fb0e3a1e9c5b2846908b62d9c40786a116d1203e2d3845b08d22d84407871f127627fc4108b550fb64cfa59ec5770efd1e9e3d3871d101e2d4416d84fb195a42542d386a10e3e24fc49e8913031a2d2459e843512ae1f6c4104caf8c8649fa5a4c45f19551e9e657845f16911c76919906e87f705ac3d38fcf07f636c45a8906d0ad20b6c27d87d3217236cc3d2871d112a1d2434e8cb31b7a061c5cf4db39d4e2e8c87d8dbe9b631f4c5a8906d0ad20b6c27d90b91db21c7444a87490d3a32cc76a43fb82d61e9c7e783fb219d11c63f685fe87f70fec2384b6b8fea20a2238c7d305b62dac236903c87f743d45a882db09f636c40c383fb117a244c0c684709b631f4c6d88dc10b4e049c42c86190c1e36ec0ae8db2a19f05ac3d390f51dca433c4ff840f1afd43ee0c3818d25720fea87bc90112553f3e5a8882706be0c0c013851b019e162c202825c96a315b41b090e48f4f05ac5a847a59f9e1e943d3871f163e18fa7e7c975112a4ad47e750a3a4760632659c7f10dd132c61b0882696a30b6c27d8cad0fa225d495a8b512172428c6588d01030e2d325a8ccb31a0a43dc5a84f218e8e3c8287bc187031943d63f48f1110420d7c2b690e58606009c28d4b4f969e119466150cf8842380a857c6f31561421e30c8e60a0e71004826c1f3021a0662825d215074e1a8c9555049881e34e2823d215256e3f22822c4091b2d410620a8ca2a07f105464f4fd1882a329a78fc421215121ce23f903c82d70bcc0b588729d4311a42308b7c974b1be43c04b5396a611946644b738c16183c2ff8cf890e721cc3218819207a1edc24588210ada146c7e884b50b2202741154b57a1f617124aec4ff0a3521ce16d84fb207a11fc78f8ba50fa621cc5b792491d4121ce5d287d31e3e40f4243847f05b613ec43988210fb61fcc81f846908c22d5c5b88b7316ee0e9c2d286a112ba244c90a927ca07f1f4c97187af112921ce5d28f1f207a122c23f82db09f61d1c2b6881b0a363f4426084c3096a027443988150a9203f419e82490fa61c742348461239a2dda5d2cf1f255e40f423f82db09f62e9278fd03d08fe13ec16d848726163c7a7e8c51b0036419a78fd2af1a3e4a4c8739111194a18643f093469e2f06042284f058d3e1bb48e04efd874a1142741c93912961dfa5fcc6a311292dd63508f60968f169c571488f8c164b4242ec7eb0dc11e46403880d0fda18aa23ec4c1004a1f543f6860909fe0efc0a842f38faa1fa4410856d168d05ae27d847d02d6162c2b686c50c861e7c1c68bf705b64c7c3f987f505e61f4c3c88b7508c242e4210931885e74abc42e8f0905e62cfc660888f034e42e25fbc7e9263d2f461108696975b169c0c692b70b852e9687a90b919a92af63508f170d711b16362931e884b25444b342f3a6d210920b5c0890a36006c0b582f3157a0e0a3c8c79121512d1e28d84c309822d1a5cbc4091ac12dd63e98b750fa62e5c35090b90e3e11a449f8b7316e2244c90a4b9797a2102c6994b478fd221ca179c16b08fa2d1c1939367044a0bca439c7cb088e2092179c3270a36004c179826d10e62e5a5cdc4211cd52e5e04482ef0a36006c0698abd891620943e1845090e7164c07f82cb0f452176957885d157a21cc65e8cc9227632ea5a3c51b00360cf4298808905de02740698b3b89163ca2597c7d308d242e48674b259bfe384c89d8df4957b2d2c9b48cbe90e74da45a48b5322762d1a42ecd051a1a347c89d8cf88f2310742108bf8884b2d4c2158b2482d7146c0128013028212d426184c108fa15a416d84fb0a3a0c140c0844d0896066405d81d703e607ac0b5832306420e349b38f1116761f4c212852d0f321e448bb93070f6e1b8455e8efd172e2b1c85c927d08c23a0c5b744258fa60b6c28e8549102a1f2c597842516de48b2212cb2f0fb61f4c012801302820b6c42e8461217221cc5fa84251dd521ce2308b9b10e642c25cdd04508c21bac3c78bad17362e940c68bd3a566200a42ed27d208a21748c84b2f804a004c0a08b2f246d2eb60939045041241cc8728fd120824124826903f2072037401f805d0ab60d4c5e14b2fa2ca209c3fa878f17a62cbc5d68873a08a21ca5d6cd871dda10645fb4b2f975a) (ReplayFast.packedGroup 6 0x490c28b8bf7263e1f0c3db87db0fe615b4413847f084a14640128027096a1304009856109f647343cd83230dd6490c067931f0fe605643ed87b70f862fdc05f80d11582070c1ce82cd0c5204fc11490da83871f4440c838d0c9a09b40e1833b05b642e40cb846112760bcc4b48bc110050c8e1b49243019e4c7c3f9815908fe11b43db87c317ee02fc0688323073a0b3431487d1122e07fc51f90da86470da440c838d0c9a09b45dd81c383860c8c22a4bbb8fa211b448b81ff0676403c0e6811717762c967048df5208e37fa48bd357164a3822212c5190026009c28b80d10fa213ec212891705fe4f1c2318961122611540c0818d19be4dc468049178ada158427d8741103247343cd864d071a1bac13689170d4245c449d819705b60cec0e18454a2e3248435c84cd192e338248bcd0b1a2e340467b861922e2200a363c18d0d8e3b6a472c91711c94f8e3059158a7c33a1c8278c7ea7bf1b84374870305154f76233923aa7b7133471553d98c16415291bc6b524712e7e266915896ef2ddc91b8b9e972b192c29843ad8ac20eb236dcc7f20a23b6a281c0cb0112146c075801301da1b6c28180a70f7a1154228821517291a660ff8698a7af060416d8454a7ab169c8ac53d3881e30729e7c4cd12a11fe614387f8a0af25ec47e905582461712828c467279d413e233937091bf118c4b0416b8a6205ac4db482d804e0bfa1d6c58f0a2d0eae3e8825512f64154828904f20ae22b447e855100ba134c1eb87b3075a0eac2e2882d0bbe237c4b84cafa5aa32bc28b53d1881e30529e7c255144d4f362358bfea737190c9cd53cb874a11529e4c42127814f1e9c28c10a78b0b6c0cb5293a52624aa9e1c421186d14ae1df900b08f61fbc63383fe862f133449d893f124223c474283170a554f062078c1296bb10245ae4ec788ce26925adcb5b08122dda68cc60b101934561d387e5106d2eee210932e873334646528c0d1a2a1e8c1cc826917763b1c12886f104ee45429dfc70708222eea9dec7472263269489853bb8fa220e44b38cdd2573105495c4ca3a68e1f446518cc9197e3304661861910724ee64b392b299474d1c3e8883912ce337420a8c9f1942328c30c92b2a76f15dc53853b5872e12829d9c20f14e12d363e88b4d1ad94ec60668220a2b31f448ac53a38fa24e8c4b053af81160c7a5b3c09b16cd4eb62048c22a7570f5c3d992bf100e182c37585c521ee1aea9d1c9011ee54e861cb879ea73f163c34b539d8fde4da29cdc58f0d250e1e1cc838701a54e5e6338f7c83cb08240f2830b09394e4e3f48820a71f1c1c58a4b238e8e2c8a4f5c52b13d61af29c6cdcd271310246a351319a2644c468b86a312be1fa449e88210e8e1c629c3c41519814e165fd841517f94df64908f4b0d754dee2078d60a6eb1f0c4035371899a1f444b0897b217223c4490852b061e3a121fbc4c107ed4b5605f92d4a6df201c3808e64a6d31c1c4035367884230d29b2c41517f54d863808806a68f11ac2328bfca67f2484742532d91660f5a98cc3bf08f611423fcc7f91ef94b5606885610ada473496a879aa6171a743e552a9a552339a983c04b01514b8e6788acd1bdd2da65b48db095630da419b4425999232fc6608cb71986186426686ef084a2ac296cc4091b154ae66508ca325671bbc55852af90fa2344104846508aa113c0c0846d03ca1274045836906714a562108d0ca52724042e4527d881e1bbc69a4f1f8aee1a4a6dfcf1f1b7d49d66ef925b8812356a924c40f1a51325e65b8415192d48de2308bf8a39b15849b051119166204255ed111239a48dc8379131169e065c377893b157a24842328a33099a32da91bc7d1246e43e46df5243890e1fd441252379a2a2fe4689485d8e022172919c60f1c9148b677f85c8a1631f4c8588df516ee169499850b1a45a049c858522d8fa610847618b4d8b4a21625a1c4cd15f52af65a18b4d099a2af28e6cd1716a643e468f519188123b162108d68959b10246b448658812360a298c16b0196022456685310a5a0ce419d838d1d8a3eac245886503324c7c3e184549f573eac4124acd96762b328bec1810c7945de0f581ef08a52bce3a389a4959b05ac56684550f7a2062566c199004a1b1428d4a278d424cb2432c38310ca0d9c3cf49a58d422c8a432c38310ca034a485c07d00f62bcc51389a5159a41bc485818ca0db02ec8364f019e0206628b9c7f30f9545c64b3890d2429459e2b0859ea2cb1fac374513b88be2d0287dc4151cd543d620a8d86a1cf022490e85d50bae12d40968028865b272419690aea1cb194496650cf8df2336a865c4151afd152628d85610a913f5e044802902723f5a85dc873265d425633c85a18b42200a837d16521cd41b60cc80bf004a146a825c8731de540f637c8e749db33b64655845919691d6632384db0eb13f3e49d892114653ca63e687cf1a2d3b66230845b1b313b566e68dc1882a351a6dfcf07198936f695c844496e7049c82342f39c0e385c7088dfb1a76169c825416b82d6192c05282f316e636f497281d3217604fc19e801106aa0c0a6dec023004a0c0c068851a96e7033406790e490c324344304b6580464b92179c16b16ca0bca5b4c42116c3103c69548738842432a38ec40f1a5d1b1e2108dfe85e70bcc21386c685e72dcc38e88730d8e1f4c16d84fb05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x109c416851717ee490c97e4b5b88c2119c61d4b53881a361a281c73f24fd070e0a081c30952140a5a7c467186911f6233825508f92cfe12a8253176111c63118470838705043eb80cb03860eb632083ad0d2e12a428b8519004e009400984c1096a3f5c2ec81b910321d0448587c3263d070e0e18cdd0a62146428b9243263e1fcc2b6882708fe1f0c56081c30982009c0a087d709f62d3c32488190e82242c0c08b330fa625ec4ba92b516a61a8443286c50c7e48543d98b3f18e52d4e76d8eeb242a3b0a5a7c7d30a32145c01280cf09f60664750845505b643e444a86a31de12d2e20f8e068cbb1f5c32e4b458f620f5a59fc25502d52cee0dc84a2966b4e5c2274b3388c2119c61f4865a5b23842362c8651c0d070e0a084270a62145c28c85610ada009c26084b51582490c98f88270f861f6c3f9847f1666190434b81c30bb206e448587410d892cce28c8013004a009c28b80cb0fae13ec68e86a1166a192487388190c161d0459986ef25664b5c4b38b25124a243449c86bb032e0c34603921518092cd606787cd09f60664485874108aa473416d838d2172065c49d896917822d3a599c42d19852cbe633844e964b30242318cbe95e7118c9d94abda082330a485c45508a20d7c17f485d882a3252420d22f10051b6e1df8a9c8387033c32081c28a630504254c7d70e7e42d223ec97b02d722b449083d702d61af2212c409184d089e20d8c92838702fc2b08bd082d7131c08b85d881cb03944204141828238ec113853102d612a439f81c30faa49040a08b6f0e7e4b5428d84c1098611f427d84250e8e1f4c4d28b971bcd109639f92d5084905ae0b584a88a63089c0a084a90e7e070c3ea9241168a14c4601846b19d21f3c2b484fb25aa146c26186db15e6217236dc141038612a439f87d524822d1429892d5180611ac67487cf0ffa13ec9de84248a072fdc28b44a98a2e2fdc0e1447d8faa0efc3f787ca8387089c0e144058b56317a1f3c7d31ac2414460c43ab8e8210120e1c1410386490c1d58b611bdd0eae0e18141248646421ccc3690f3d0bce30982f2838733340a0c1c3044e490c56080cb0ad2022427d85030faa3c445fb83e70912122c28d851701a611f40138025002612a425a873f02d64904485859304de050483783990db60eac7068e031bee2dcc5bc43ab96ba049c1d593ac92b710246bf46db9dae3ba47608b7317410e666528cc5277e0e62281c1c3044e490c78490a91582490c11381c31e121f4428186db1df23654772869f0fca169c57c46db844e070c9218dbe8a07490c82543239dda3b2490a8ee48387089c0e1832307cf089c5fb85170e7e05ac657422788fe20b4413816b044d0c8e0e183ad06461cfc321816b0d2e0f9c28146c794661a66991892a87cf190c39f86c48647070c1d685170a320344013802507ce0bfc2b6882708da4c7c3ed87c324862b0427d895b0d32205c34b869308aa07fc30581810fa20c8c36386db0dd64f843d08bad06d213349ab8dde92b74c7c3e19243158213ec9e38699102e1a4c22a860b0302256c6608cbd122e32da4adc7d108c6258441c891312ce063495c8d088d334c7c3e180cf0d3219143624699833211521f3c5170ada209c23692431582146498f87db0f6e1f0c0e1815d004a033c1d684fb0e8220648e6864506d20e340cc845505b62af41f3869921f2065c234893b16fa2dc459389690c1e3f0a34cc7d1165e2dda1f3c7d108c242e4858860b0d324d5a113c56d0a2d070e9218ac10ad213ec0e1873f02d620b411387d50fd23c445fb92411042122c28d874708fa256c1f34a3f8dd62c524adc95b0fa226943e88b5b024e11a45928975126e1c6420486a31b190f9e3f488210e8e1ff456087d109f60f9c89846018fca4aaa1f3d3471666118c59f422787ce070c0b5882d0c024c7c3f982268c0320b492187d1019613ec28d8027096a10943a3876705fe180485d89a512b7118423484671669180639f92410c963eac3de8b3b220e164c5ca44258a36009c30042278e7e490c06880bf019e162c2b6931f239a1e6c3db839d24820b341138157027a107c4ad43e7838605ac416873f15821f440658569011213ec1f386a1084a1fcc412931f10421224245851b0e8e034c26084b5134a1c642c985ff12762e543058969169d20b623f88271f5615b43b3882d0a3510960e183e70d4205ac39f8ac10fa2032c04484fb084a146c01384b5147e1d1c3b389a50e320bfc9a3893b1f5625a424580d30b262e545a98b4b0c322d3a5cac64b25b52d3e5a992b3169d28fe28d8027038605ac300c73f0196022441388210912122c3e187b701a60bfc920906d08a910960e1816b0e7e490c56080cf0a1e4c7c3e087b72482328c0ab8b33167e2d2c3008463277505ae39f80cb01122e540b58b3b0d8a0e0a1f3d24315821f4427d8d0b1a2e34046898ca10c32169c35187dd05e633dc3f9882508fe4e1a179c651242a243c484893307ce17920e1d243158213ec28b851901a215b498f8bf7004e209c3e187b70fb61fcc23f842503861d0417f845503020c8c17986db0c32183c636904f1d011b6e363842124f90bce3e882f327c2118485146c78fa2414436389671006317436d8917899a2eb2363c7d1121a20e40c6846118650c8e3e8832308ce258448986c686474f0c64341c39582) (q (ReplayFast.packedGroup 6 0x4e4c32787e9269a4b3aa46c5190d421f3c6e28cb51b8630ac693864908ce09541d3897b21721f240b5543997d61464a1c5389a7123352a45c6eb1019522651f9050a90f352c2048cd8a90b34f42048ccaa87350e4a41cdcd2903107c66a543996b630069eb8c00a67f4cfc4bd53d7883e3342600ccbd081a34ba5adcb5b18021334827861b27a9413e230846317fd30063e88c0112c22404937812319952d6e8278cc50c364f6c5ad93d4a09f32d49eb8505209e30aa9ebc40d1a512fae5f593c527ae10a45ee53d79b922fae5f593c5a8722c525f5cbeb1ba210a45f25323849220ca5f5cbeb162942e63e7850512ea42e49eb94689bcf14142668a79175a23fc0c0893d278a11525f5c3b90fd21f54375943926462fac1ed83dd252204d409881c10c5609ac40c82390e8a1e1c2f4939297d71f54a4094831bce10a45f554839b8a310c3e78463144e09445ec54818c9204d42ed83df00a651fe25b84dea8730ee43ea870728714c8e991947d9b9a51ee2148be0a647169c991861b28c94c8e6e18cf388522f5a66fcd0119e6337c9919479899a42c2a3bc3a70b5651d63f39238a8e71f3c8284c0188c23002a38cd2b1bc211c62d58470979b30cc1288bcca8db242c22a802328d911c6328847126b951be95a8922a8db009c2dc8242a8731d1440c9439285551ae3e78a26a8d34ad449b9412a8cf133453c90f70d7d519626686c6a8c7112c11b9461a57a0d8417f545f8b8a23fc47d883b12361dfca298676a8bb045c30585c4a8b7073c0e88049027d233641d88cca8b31f444b0890125ae1eaca1154578b4e510c9ae52e7898e4b9aa2ac47f08ae512c17f54538e8e193c9c95451882a3622a27cdf508fe064ca26c45728960bfc11b8832a89703441b08044a8931f4430d8af297db2fb42148deaa88f11b416d8456a88b16dc8b95443a866243aa20c463286950fe4809422a87b045c1ef519d86e6118c8ce486190c218e2a1dc5b70f9550e60e083dca86f10ac5ec4b5189f62d42a1ac97b286723f4a11543188c64b5aa11d4230b8950be1b9894ea85b045c961542b877250a69488832a84f48ec9fd5425a56a18eaa11c11707b9508648788fd14f1507e48f8952a83b15f46e9541b8afa38f2a0cc64f08da3c42a0bd3f9282b01340e954138a0a489c31e87af2823193c38c87472725503e1b98780a7cf004401193e68a33121c28c4df588fe37d2a06c117039d3f467e88cc6a81715dc3278676a6ab23e43ee9354a8131d1c4105407824649ba46ac4091bf520ae41588d509ad4f2e3518bf9106e0b6c9e5517d8c9e45f2a02c7f318bd500e3758898a803106c64c53ff8c9e18e29fec64f15814fee2d3863aa7f3073c0e980ed01551e9641687a50ad14fde2d392269743402c63387f517414fd63fa8487077e490c4fc87650e5619ac2fc87caa7e71eac8ac53f188c625ea9f7cb331992118c60853ed8fc21f746b153eb881e34fa9f4c61b1cc50dc61b883189e1711442298f0b078a03229f3c13f22614f9676985a71d454f86669861b19994f1e73d8cdd083e3752858c5a522b13c2e042801521613a4690591490ce6483a123c019048e0be40694afd95fa3c2c30f8b1b1d2d2bf657e93c31cc50326064906c95fb2bf474853c38c1e390a9dfc09b01a54ef6042801f12154eee07d8b949477103c51d53b3a63211ec0c9815307f94eb62be8cca96ef1fa423f8c5f257a15cc33580c116ed4e5e9ae865110c14e1e28b93578ad615b49c9534788363272600cc0108c632da991cc0708c632f2979c41b193d4ba63f087df19354b6e654841319914b666568d10a5ab10b465d52b987724aae09a83dca4fb18546675191981a118c66240c981920bfa8b8c61f0c2e33d28afcc0f08c6331a898cec108a2436e0f781cea177403425350b58c5e1752858c45108a6021c7d550a9810a021c22950a38ae6499a837c0b7018208a4902506d9f5600a4825c1951215410641681952081411e30b8e42a08320b4203819302a53f5e63f935d18e53eae1e283c700513e76042808303a53df62068d369e131f843ef8d2c9df311fc59d8df588a6114404387c31be93b5e20f8ed69de33e7462f4ee988fe128a76bc427081a34ea760c1cf03a603b41144ea188da2092740cd831aee356c6ca8651247d15262a485469bef103420f8d3096ef07dc5bb4df588fe4a9c2298dbf86c2208a597c7df0fc235b2203c3bf090e1fd459784069b1b19ac2b988229a2703443354caf877e203c24387f51947113c39587ca969f11845a74c5f88fe2092602c975256a489a5e8c40d1b152f062be8e56977708642524bb1a2be12925d0c47b1ef91e960c082db0f492e5e2d886230ba92de62b884f096ef03340fe92a696e7060431f4b35877e2cd25b7c47b20161fec9cb4b5d8fa625ec4af88ad02020f5c18e808b25e5256e0ff81ce92130604416c3bf090e114236dc2db0ad30efc243844e8ac30efc298c4870fea2cd228cc3bf0fde2cd2238c90f12124a621d6c909121d0c8e73986f91ccd070e4ad8e02828306e40cc40cb82821f5c06583ad0386336429885190982145c2b685610ad2070c0a084fb0fa620b43a083ab084e2d74191847124fe19248378e551c9248ec90a43238a2e15b42b083ab0fa6146426184fb1c3611844ba92b506461b6c9744b5d97ee3bb2416c5310386) (ReplayFast.packedGroup 6 0x8c8254b4f98ea315c5a78c6282f7118c209817b02de2d346af4b4f98da18446f343c58a3203fc5a783c5032637dc22492ab163137de788948f0cd5376692b897a964b37f46f38dd8878b146407f83c5164a2d3e6fb8cbf0826327a592c649077204d489843c58faa14643f486a10f9e03fca3683a507720f143258b25169e257c4bd8929290e41bc12a8c75183e31b42d39256a0df3a14a4a4b2599fe327c67a8b2519ce169ca3a4ea781124e0a1e2c7d510321fa4a3683c508a6122c1e383b920de3a9ca2d9497027e03b407d80bf00260144335851b272615043a287871629525e114945aa92b37642048d54a90f357c2048de49a331bac68c5463881a35eaa30c3a70f9e495c0b5c5a302d542c6266860d21612d7612a83a716b9495e1d387e7126525760c081ce873f248448e40418fda1f541dc925728560f6c1ee8807037e04c40dc81c1094e128c40c8359059201043ca826b0e8a0e7c01380bf09c225742a0545f8c1a2d0aa23c64b0a054f9e3e88e36a6fb119c615533d9e96414277ec1811df94a9e2829370a273185489c9214a51b045c12483de92ab15f4538489d88c6252c44e8954a477048c99e51f18d421e04184831323e23a925abcb571d49489627d837308c61f3c40888a1063e022c4a2895f1252443438b84c728c24672910c08b0dad45de41c8811119622847c8513f88ce3d4244ec89d11a23e427d5c20f1f230dcc24e94471efb4c8c4a24f51a4764d72795c25516b93ab635092389d4f073c76080cd03de4a9a752c6a10e352e5e5cb8fd29bff44fc4854bada4ee28ca5cbc8a112591b5e23183731f2103fe3f48519175a03fc6fa847f18be02140c08193257a193c5bb9439006a202436b8b97194d2ec641c8977129607fc5d84ca7881a351a5cbcb97188e310c63bc12327f64adc9374b9784aa119c3e98af312c225ec489863b0f5e4df2579c40d1a851b5e3ea92410e7e336c66a8bff0f9e1d1c66c8cd11e962bcc48986d712c12bce32587d527f618ec66685a3172e328c56ec75909b23eaa36bc90f1222248441d8fd306261e02303c373147e3c4a07fc0ff083e03fc28c8607081a34ca303cc2b0fa652247be40ff975a1f54920873f0a3203fc65a86070826329a303ccb50c0e104c6504607996a181c3e786d681ff4ae407f48c192423f4a07fcbad0faa490439f851901fe32d4666860719b61f4436bcb150dd61c145ff846306e620e44a58781290e1d2466b4607976a12e620b8c9481ff45dc0c98181010a2eb43ea92410e7e1fa41dc8beb0c0e2b741ed83dd162a4afc124928d037206fc37582c90e0a182c31584b92726193c2f48667006a1f2c069869d01fe15dc36b87d125a619dc231891b124a243435d93fb18ed1b5e36b92211d4e51ac75646d791821aec7528c650dae0dcc7958af2918323044954add8c0e2eb43ea92410e7e2b745f7c42917cd2b7656e91770fd22c5495f860b27cd2fb637d8bae95bb181c5d687d524821cfc56e842917dd2b765d687d524821cfc58a870d22ee02143f48add27264afc327803507721f5431585e907b60f743e5823902621aac8364add975a1f54920873f0a32181c5f68b150e1a0ee48bb87e90e8e0fdc36a87cb257e1bac32587d50c5651141ed83dd244a138412481bf0a8215dc3bf894b124a3f4c2098d608daf1d2471c460797d60ee48bb8193030202145d687d524821fa46e2861b0c0e0f6c1ee8b15257e092494681b9037e1bac16487050c5612e49c9864f0bd2199c01a87cb01a61a7407f85770cee246c492890d0d764fec6ff44b98e7e192c1fb8add0ee6097c2b3944509721502303cdd10faa2eb4920873f0772371430d8beb0a3245dc0ca819302a206040428dd318562c54375870d27ce518c22b86072726193c6e48dcd17924fec35082511ea2243a303c6eb0c961fa43ea881f07ee1b5c36a876f0c0e1f2c2dc85a3004e006c00984b701a609ac04d83df0a82045c2bb945ea8c72fac1dc87d50c961fa4225946305fe090c95e83df0022009c2d183f7022e06fc270946128bd4f9e5d687d524821cfc38686eb17d60ee432585190fd218ac9f383db07ba115c9758117026206fc1358027047208ec27085a3292a517c1fb94618aee15029f3c7e90faa112c17f82430bd23c428bbcbad0c9650ac9f383c728b60f148bb8ec1045204fc02480bf0026014428d80fb0a810f161e2844728c152569c985f722c946c64af86a1236151c6a388de2a92709dc3695491a6ba244c46f548fa57a15cc788548d9972104c64c53e7a7ce242aa34c14b0fce16aca2ac65126ba0eb61d685e4a89b15ac33543f78ada0fdc28d5443831a508e58f8718a843510c31d53dd804e16e2763c5a728452fae24492bd06c2115a5d6c7e917d637d423f8c5f0302064c95e864f16ee1d1ca1c93dd175a38ec30d8e5522224f6c7334bad975a33543e98e2718963944233946912e92eb65d687cf1c66333470f8c430a0a3b1a9eec7d50c92188c40c8ac30e894eae9be897aa22350849fd4bad8d421f3c3f4944d27ba2eb4623812308ce095488893aaa7bb388c62093dd27f551366658cd1175b1334282861b175950e623f944ca71b115ca2a823707b52faea1c8beb0a324e3466a543997d61464a1c9485a90e3742a1ccbeb2872521428c8c00a90b523428c904f290a14143e789a50e8e))) (q (ReplayFast.packedGroup 6 0x1e041838ea4862f3b9c9c18e8686231a847038e1d2706377c28284cd254e0c5c38f830d0621151e2098dd487cf05ec3f980410a8e2d345b08df508fe317c04281810326208c327866716de0f9c60c840f18050f9e5098c99146a35941f38bcd1835284e3a3840f19ca284c50b8a150df233b43e78b9312c226945d68a271226141401f824b12fe18ea5c9d1f11296249449c8fd3061a3a9250aca15179a33ba5b0cb930fe62cd45b04c1b8df2359a5c9c48716c32d8420a8ec519312d865b08cb8969b0ee45a68df508fe064c9c64b679f9e3a925a6c54702f61fcc4ad8acc968f243449c863b1d4a2cbe327874710512b5620a8c18959b106c791454782f61fcc3e7804115aa31a47578ad31d3e2b34678846704aa151c6fa847f18be064c411864f0cce1d1c5e68eb120a225ec4af89a51762248408084fb0a0a15dc3be910d1cfa0c7c3d2c4c70c96022c2a0454784aa119c3e78def12f6257c4908101081244346b484c70ad21e9416d84fb0a0a3e944a28e7d01163ac4325873f0a8d2b3674f8eaf0fe60f3c1d6c3ad12b7121c59a43cf87721f646fa847f18be060441184570c9e1d1c65182db0b463a9458f863a875b35a42098dee85e71f3c6348eaf11be244c1dc87d904924a440c092270c7e39f4325922527063ac20bdc3ad02f60bcc5d087cf12b62b3459783cf1d7a31b467a8d6d1d661a842338b46879f05ec5d082f3075a256c5668b2f0f9e183c2d28b67081e361c60f86a108ce48e41e78b4c96cf05ec5d082f312b64bcc566c7cf00823bb46428ebf1a224f946c586a108ce37621d6c17b05e62e840208ea31abe256c2078ce685e705ec5d08df5032611fc17983ad28722b345b38b93081e35ca5c9c7cf081e306c82886ef0df235c40d18d7496cf18646fa818108fe07842078c1d08ce4e8a566cba11bea0604566841b19352ce616d87470e352b3630c847f03c24d1a1d6c2f302f62e846fa81810082256c1d68acd163710346bb4acd8b4a184e3e786130d42323c89f8ee48c2728042338fd70c26309a500c97b12c2495c489935d1b050eb667e8d091952422c2d2945485e705ec6fa818112b60bcc21383ac8c27495c48743ad99ca338c2d586510fbe184c1d68145080e50024add44f02f50bce6fa81810082410458d8d6882f705ec17980412552256c50084210ac201040bd82f32552256c81f8a0180823bb475f8d11140215846c54a018b4a1a843e789658fce2be24adce11186a38346f98cbf04aa2e4c3ef8b250dde1be47058e0f0346121c50243138fce4c9a179c2f3062610840bd8acd05e60c4c2b08f0726ca4ba430c87cf08c6237c20a92d71226280464e8c9b0df24a9c9ae92151fa2325c0c084fb12c90c4e1798acd02f60104189895b0c1a10242b08d7692b7010418985610f9e2ccc4b089010d8a169c2e28117081235dc9d58e810ca20604325895b25990c4e3e78c1119fa34248458d1f08c6237c32892a71202244c96693fb19c23f240ff81810c965032179cacd1b6205ec1898c2f05e628162078d2685e718643e78a07198a324c9748cbb197a1a842d282f309f6141465b864b0e7e28140c08964940b19449cb92e7222125969c187bd18ae1cfc325845508a2242c2458011004e2d9c833858b09c214fa189c561062637949e043138c321f3c5fe8a05198a331c64992e9197632f435086f90b4a19441798b2510064b5c2838509061a095c125831312ce25b44b2890d127220ec482863b1d4a1e142f2874d0b022ce26f5c25508ce49248528de98f9e4cfa373c6e7100537963e7846720921be469290510fc234da6d8cacd02f61f3c0208dfb1c3630fc66485a50d42119c4b0897b1226495c69d882d03024d747034c2f890e1fd441692431046064c5a7c7650cd52b36020817b169e2b342b08c2e9a5b10846014c2f884236c2566c7cf1d2e31a46788463159a06047a88e9e959b20b45664b4f9bde378465c8c2f1bd62e4c3ef8255164a1bbc37c8de91bda068c2438b60964b200c9178fd282f734b41dc87d9008237940bd93831d122c941dc87cf20824f0ca4a85a7286625ec2318b4f19052c967068df317262c92744ceed1da6321470894571d1105ee02083b91a5a37940bd842d2921525620a8d78a92338346f98e0f17261f7c2d294878df2200ca38c9671ddf249447d8fd3251a17120bdcd2d0f9e01046428e111dde118c41c895f119604047c880411c223214820817a9bcb34b46f28041085a3a8aa2bc463254d357620a8d5ca7071cfc920506f883634aa696d06f07720104820942b03024e0c30c841b1a594e0e0c087cf27064eaaa2ac7e702965152696c42d1a5e515c69653ab9a76309c6bb94911b054e0e2098e071bf619442d3861b22631f9c6314b1b9d2e3a7c58d9468a0df4104020942b030251c42098d691e4710b46954c6382960eb25e6c76725462eec0694b77899a38b25a9c60b120229e24f5c4cd1c490eb61d6863a8a5743dc88643c59e46248a07fcdd71be22f3426685a50d323a12020c04101fe396a020c9eb0a5603fc1e2804116a63432020c9eb00822dda4f5c0ff078a383428c84131b0d0c4618889ea878b0f1407f8c63189241bc66982550fda1a843e793aaa0df119c669504b8f9e48944d24c6398c61f3c51f9323144d318e07f8c4901fe0f1402084631b950f165bb83c498af) (q (ReplayFast.packedGroup 6 0x1fcc59a8a06965f121c50390f5090e0ee43ec8abd28a24e0c30e87cf11be24042318c2f082a355255ec4630df228763e784e5144d281e20d8d308f4b1be45cb894487cf0c241e7817b0fe60f9c20d8b351abd0f9e243841b1abd0f3e0bd83090fe601047768ed327ca0f9c3d283cf1a2221965b78bd08f4b010477686a1190a1f3c70887a51a22321470886a10f9e2194460c82d093215a23d2ce8d08ae12660c082db07db118c46f8975122624dc31d8b2f0e350f9e184804108fe384424384131b150c260bd87f307ce2304184861907da1e945038df518be2dbc02180850302064c3278667093207649e942e781d20b9a24cc619180e27445fd93fb179a1f844878c0f12d21262503c7f3140e10843f98b352781281e5fe8415166a2fea3d2c47f090e4f249c243ed87ce0c240bd88c10f4a287450384210fe62d1c59a861908c64f5426687cf1072259c9598415194a2af464b81a31fa21be41f68a13259a1d1c5d84b47966a1c7250ec7a507ce0c240bd88c10fe61f3c6fa8c5f16de010c04281810326193c3338a1d08ce103ca1387cf1afe28e48288bcd0df2360250ecdf5032606040428619143a07660ec93fa943b1d1c50e8d05179a341c580c6f91425281e30c87f30f9e281c233840f1072259c9598b351bca068c69a4a078fe62cd44608a09198a281c30c8b010b4e1fcc64987e1168e3f440d18b5b0e7e208c4128cc30eca1d9c33492b301a6026c3d34b478d421f3c37c92d710062c944b3830d12b23bf45a34b018fe62cd433a47a587ce0c240bd88c1090e1e9442ec42110b91e96184847f090e28141f3817b118211fc65a471d8cea10845b546758e3a32f2184c17b07ce23043e780410612304463f8675166648ea33acc7f0fe637d462f81810c9e31da184cc59008205ec1f388c10fe61f3c3d283091602118c4bd896111fa244c61692a70cea501c6908ce1270620943de864f1aae1142616d4071a3d19d63e7846312be04042d387f3254e19d412a894505b615a45b3864b18f919d623192a70d420dcc3e785a719c20fb41f28b3519510fb632583730f9e118c4b0891312be04044bd88fd1072252c2d381ff0cea171460c8117185a486a1f2c839119612741f283ed247131f63e7846312c2244c82592250e8e18e45d8c64f02f90c261f3817b18b21e942d3804111821fcc6fa8c5f008602140c081930c9e199c31d890f1222244c490893d10761d1c3e7896108ce347c51686a128863a945e684fb0a0a0c341848d2119c23f4c35e87830dda192c26385771a3615043b893be960301046ea47a5808223043f98d0908ce09543d28b35142d1e9677286a116022bfc3f987cf1bea317c02181930c9e199c3a38bcd1dce2ec4509897b12be37a44d285770efa24840808e8709f60c7c3d286bc98b301040bd83e71182121c62c8cdd18db10246a74c5ba08a348262cc47f1ba930ce3b18ac10f3a3c943cd4c2d839e19cc6ab467583fe237c48985a70ce219d49fd8639233a060438b922103a130662e285c3022e1adc9d78aa296cf496c6704a178d8a3422460d44f1181285695a93fa9183285450b88c116ce30b463d4b67942a285c22b88c118320b6c3ec87f3185a31f40d19383104631e45b38c5498331fcc6168c7b166a30cc37c8cf49183285450b845705b63a340c987d91182306462d8c2d1dc631648654c5b88c61fcc51ac7cf1469306650a8a1711823a340c984570fb230646738e1918b34fd42034c199182115c16d87d90fe630b470281a32706208c7008dd716cf1d1c37784cd16cd230630c83b90df2306461688c11c0530b6746818108ae18641dc85a7106608dc17f8361193205f25a6c7a90d75230637c8e8d0302284c3a3817d0c9e37249fd8833121e09244604a17890e2d3450b8c2d1a5e121c50b8c2d0c320ee43f98cf50dd61bbc60d85a71bce354c62d8c590ec62b04a198c6d0c9e243c6abc18127f5354e24387d9270610546124c2d8c320ee43ec8c3d19ce30cc9c18de71859285e24386f9142e33d4697c415184533d630c83b91836169c41982491fa650fc4954c1b882a307250bc6f9090e18646e88a1718252d3624386190fb22d3460d8ce708c6432c9ea84151b2613349c18d5699cf106c69b4c1b969a121c30c83b90fb21f3c60d846311be10544bd8901185e32ee64e8cb98b4e50ca64ecd812706354a617c4cd1bd24a342e44c1b969a121c30c83b90fb2306c6178de71066092459287e11a724e0c6944c2f9a5e38143f093831006375c9e7896698372d3430c83b90fb21fcc37586ef1b92169c6f38c1b185e31b40c08dd315823266327942098db0ee43ec8dff08aa1f1463386e2985f38549c18dda98370ee46e48de7183637743b18dda98371f649c18dd296af0ee4948845507be0b6c08b8b56969b121c30c83b90df22d346e88c1988c651622bac76f0ae92d3637c861907725164231883304922c943f08d26942f1f849918b24942b01046298a1508ae0b6c746818100821f643f987cf142e2d3470d8ee508c62e4e2d38961104a2d8648991dc969b1fcc3e7831108c628d64ba893725f23a9250bcdd508ae0b6c3e7846312be04047be4a15942a01042438c27082630fa50ac041090e1f643e785471a7636546c18463254e20e44af8d5b119604049c18fab1b2d284e3e78b93107225d4513894b126e) (ReplayFast.packedGroup 6 0xf9408085c503fe045c60c83df0492289a2c4c7d90f96064c9de804117d60f740ec87d9026206e450d86631692404c1f3453183261f042dc801b096e13041f3847d891236fc22743e78c8a07642a081bb0136286c33180d283b316442c480d2808307640208e5a82f72c7c913404183b205ec02083bf07720f9a0bdc17b08fa11ec510817b15c611f65b5804103b20f9a1f5c237258d0f9e20d8427194105ee0bd81d900820efc1dc88731a3905ee2b0817b0082076443943cf830230120bdc531008207645b58d1c808307640208c8708fa345c23387d302f619243eb8b0f16220f3c6fa881903023b6c4ba92b526ba3b0c2d887f315fe0f9c77c874515ba17621e7c1d9008211f468b83cf077e4cba1e7c1d90082321c23e8edb1a2e05ec1e78ec307d63b5a1e7c4670fa625d495a935d079e3c5a23ec3b916d50f9e23f8df51046064c36b41d988fa109c23e83e703b20efc020840d1b2911f61f381d9077233621f3c47d07ce07641df83b9169511f621383e687db1c6458f863c87cf0f9c0bd81d9074a1f240208c530c920fb21f3c1d907720f9a1f6c6a10f9e11f20ecc04103b20fb443284271dd92196597886495c7402c6338c57276521960ec804116ba0fb443283ed03b2010464284671da63afc2d58b6f1b161f9c5714b6f97422d72571c6a10f9e2b8a5aecb2f07da0764020841f1c211fde3fb87cb0d571aac6ac4b2f884e0fb258dc8f90b891de612485a70c660f7a1f6c3ed03b205ec3bc92ab17424bca3bcc17b03b20104955856125b1101e26c85d887db07640208b6b1a2107863778fd483b32cbc1f6861f0ef2315c0ec817b0fae1de458d8779080e2dac5ae8c9b251e11fc0f04b5d88360fb25a5c41b192907860c081e08ef30fb430f840707da2dac3e78b4b232233144b08415122632940bd83eb082a32943bc8cf896972d2c0bd83ed16d60fac113c42d044d2d2e2b0840707da2dac0bd93850fae4ba43e78b4b1926326c23186510b564b5c91f86f9192e4e0c7e84b4b882a32d2597c42707d928062078d42880f0fb45b5842719a10fae1f58a9d0b6219243eb87fb277a15a42038b2f195e09142f881330baa12dc83643ed82f60fb450087d7163716c457f4a0187da28043fd895a940301045b588d59dae4b6a309c64f2811109632792cc87db10945d0842507da01045b5928f030223540c08b1b0b56184a46acca908e233f2212c56108491de6484935c884b0fb40bd864900822dac1f38779030210923bccb330f9e23543bc825518e616ac50048d58f5e1a843098ec88ef32ccc3e7897b2756518446a442580822dac1f683e7166605ec32487cf08aa0b6c3bc86a1084a0954613947718e51de65998c8f16ba3652212c3e702f619243eb80410d422ccc3e78975144e24dc38d8779084a30fa3bcc7cf1022228479583190f660e9c3bc8e811a764e0c62d43ed80822dac5a583ed1a1210345b78d8295ff11fc3f98ca300850fb65a58b6b008205ec77286a11d762bfc63f8649277a2e4c12a8467251e11fc5d081932086113c6c182db18ce512ca3082ff07da24ec11b82190e36034c3a3814b104e208c84b856f0fe242743678ee0969701045b58b4a972701046844b4b969634225b5d2ab02f52d6e6fd846318e52d1e703846318fd2cbe3248407208216c444685f1195d28ee0dc83dc94431fec59a48c18c9e1e9627d86388e2b2044459812307ad0fb622584a287cf010466e4309899a4a4c74241d9a01611ec6338b350ff64eca0bdc17b061207641f38d0b07da103c5d08d8487db05ec0ec830907ce4a1468543e7a89e10b470441d9861205ec1f38df50302064c1f6943903b22e841f346d78eca2f320ecc6190e2a1fcc62f864f0c3211fc0ec86d68e2b11fc38a8d7b03c235ba38ac47f0dae07842078cf68daf518c68043ed82f60f9c6fa818106121f346328e9907da33a4233896112264d747498b6f26f50fb6a2783e7861205ec1f38561186e105461043e7861205ec1f383ed0dae158420a842119411b5e660840f0ac234ca1f6c61907da15843e6846312f610541dc8cb91af50fb62b0841b1a650f9e20d85611ac10c260bd80411d52010464383091a2e119c77587d112c22404a038eda879f121c9974309a89e1f640208c871de63bac3e88e1308c6237c41c895f1202244c46581011db6169c1848ec30fe60f3c746845703020b6c9fb818d27f60fb4745871527063bd47c8867323390f3e24384131b1d0c261dc8fc926ba045c0c0929107bd05ee3e7817b0fe60c241e783e70dae37d423f8c5f008602140c081930c9e199ca278b6f0f4a320c6048c75183e1a842d387e111811e963d28b46940f1bbc97d8fd491830e9c95647a58e8e2c045038bcd1476288236bc3cf06121b5c3d2936718111e9618486d707ce0f3c0bd87f30f4a2cbc94a86a10f9e108467f85a7118232b25a3d2651a192cbe18483cf0dae1e9424384211959281e6c4840f1a1d1e963e78e0d197e103c8288d310dde1be42438e0b0346383a36bc30902f61fcc36b87a512b6307a3d2c3cf06121b5c20a8c348daf0f9c1e7817b06121fcc3e78b2f1d1a060450384630dae2e4c76746d78d42118c22b82db0f9e25d449b92f90e35095e23190f90d421f3c4ba89370e36156441c894b0df20dcc3d286d7175a1e1412b80dd206613349ac8582940f)))) (q (q (ReplayFast.packedGroup 6 0x38fa1f3c3e701fd14ae2958a788b134ccc02043e780824ccc73a8041277a19840c987f3063a05743a3911508da11fc92193330b1218cc50b83e718a51ab63568a2c87cf169c9f786a103264ef402086b10302510c27d9159098e2aa41f346b198ae0104322890b08aa004416d813f1d4a074c4a0808b11423e9466e46338fb24e0c0208661222a4ccc0c993bd063a11fc0ae87470f9e39642d38b571476286c2bb81d914ea27f48ce8b208b1331a45698def08c6091c0ec8eb1143616241b98d9b03fe1e04466849c8b7324046174591a84a25d228cc5a50fce052c89885e50302241c0e788fb0c6512663278fa288630f6c666440580820874322942b28b50f3e2068cce874f4bec80d41938916064c2284317863a076451d8a1a8623133471142e78b1e091c33180d301362b8211dc4890ece208a07fc04105e603fa0e1c663104d03fe11d80410c8a03fc3db87e910321d140e18873079e1dd43f487f10fea1f6c3db87cf074e0b9c6f3831111be24042e2811707ba2d9a173cdef1cfa3aac2318505180a25d40c093ca83871fa43db8317168e3a7ca3c8eba81ff08ec07f81c305ce0f3e6348c8f1bce3172173c0ff0476070c43987cf074e1a8417383cb166625ec1e78de71bbe2d9c4168569090e12621e7c8731d2e39f492b8c05121235a21d3ceaf1c363a3c2318b9e85cf03fc11d81c310e601049de87cf0c8a0e9c6f38ce11bbe2afc3ec88df103251b448987450302064c17343a790e633c46f78e7d0fb2118c1e7946c83870104322927f0e8a1f5428c946d032606049de81c3080a10c44fa8c23074e31ba218cc431bce31020e1c7d528da064c0c093bd038610c42d385ab1d2910c6020864524fe1d1428c843127b645642318dd088633a545658d65074f091c3f3864f18c5070e0e185a70b56378473c84632171070e020864524fe1d143ea946d0326060428c93bd0f9e070c6f38dc308c6237c8ac891322020b9e31d864f048d070e0e1864f048e2abc52f84631809070e31d891311be34ac8988de081ff08ec07f8b471d3e3aeca3c8e8681ff1f3c28c80ff038631ec60e8c6118d6315435083a70fce169499441c38a32070c3e7948881ff311c17380ff1d6e169474d40ff88621f3c07f846311be38cc48085a5185e39fa173c2e71c063a6c9ed846322b10b9e21882e701fd10c666f8ce485cf1f3c46f890108c638cc6178e2281ff32f46f193c501fd091e32286b1104108ee020823b048e0bcc173431d891232c422742e78fd21fd476b42478082315c9de8247047616441738c530f9e2ccc4ba92b512be040449488730082315c9de8255063a06040c9863b0c7e193c27d9243104a208424487470862204c2dc81d90d5b4d6c53a45b98c8a286c0dd85448863064c32293830a621f2c34e86bd098e0f9c58e8a7520962c8218ec041277a11444858455253e51b4244848b00320b6c833881303b20c74331808b104215b493542e78082315c9de87cf0faa1464a3685310f961a742dc840505ce27644f4896513a90b9e3e780410c8a140c3ea8519277a315ca3685310f961a740c98865091216e420289810862288435686b30e56004411682e6930330f4638896518491cae6448c3b184631bc3f18af8880b169c20242e783021f3c173846112ea4ad431f84fb09c20f9a173c7cf182630e461883a70fce495c3768749025224ec4a6877f1d4a1e0413b82e68b731f3c12a846712be24a451f86ba8b2308ec2c88b471d3e4e8c75d45918a322bca11dc04118ae4ef42c8823b13a22604123c21d1bea11fc62f84a50326113c411866318ce0d5439582ff0032009c11b824703b216e428d809b10ca204c93549d18f6e1fa43f893831a3e304468d86d71a4126062c8823b19ba010462b93bd0c8a1f54281946d0302064c29888650f96122434e8981181a300c4e88c0f0b4e28843568c0b0dda1d243638a272885260602087d5277a315ca36853110ca122423687cb0326060432285030f9e28344c08cc722be33ec67788df0b564f54489863f144f131c27d83e69303064c02087d5277a1f3c0ec8a210d5a1acc008898108c60dcc41c88cb093a07fc2708a1b07ce198c28d4981998a1b5c66146ad8082064c0ec86ad20da02842c486630bfa2d24551805107cd16264108a1b0ede17f211dc04104760bce10e8ee884771f649c1823b0fd21fc443982f3163a27f459086d7162d0bcea14819303021fc43f480410fb24e0c9de82f318d2323c6488c8d0d421bb43a486c72886131c27d83e70912113c16d83611d4a209c5b0893e85e71fc43f487d927060f6c1ee81170b121f3c231885905e521ce2d385ab1d2d16264398e1c847701043ec93832082315c9de87cf28da14c43e5869d003608ec58e8ad314ea27f452089810b4e118c46f83e512be287448081ff0202306211dc0410fb24ef462b946d0a62219424485890f96064c510906d04760f6a510c4b709860f9a439ce1b0dae385a2c4c13107b9006e3ec87cb0b120064005801b0d660f6c403870504d51646668851d0082315c9de87d9062e4104a3685910a6211fc432cca31045164628e87d9062e1644532841314710c5e3f487f11dca0c5c63f8ee10daf1bb43a48a128b2301049de8c570fb21f3ca1485310a3a1f2c34e85891b06381c5a38ee5062e3a7c63f8ebb11be0dcc4af85a51202) (q (ReplayFast.packedGroup 6 0x143e3088dc68037162400d41758842336a00dc0c90c1605d400d42e79c7e184472641bb837649aa0bac3bf277a01042b4848713f2064c1b082e68037032430580410c8a006c2c7869b02ea1a4a0ddc0eb0a1e49ca0bac04127061ef410a821b0f6e163c39f823b0cc63a9c0ba81bb24d50c7630e8c428037006c18e80c88ac3187471d431d863a39ea09fc01d027d0c761dc92ab0082191430583b9277a064c18e85611886183c622431d8cc212f418e90f303b115862b086e7a46638ea2b0c3b90ac2183c7258abd1b8d158630b8e30875b38cc3078e408037006c37388d482eb1144485817508a9006e1dc93bd0192182c02081930036198418e90f30ff9006e02086450fb2206495c80c90c161f3c00d869b0d2a14ec32781d103021b9c1d6856110e618ec489896108c63752373c0c90a63182c92c401b8192182c92c81ff257203241d6801b1ce90eb6634861118e5006e95c80c900360eb46b486111aed0eb62b088730d421f3c42e88651bde3ac41b9889d0f020eb43a486e680371f641dc85310fd2006ca36485d8d42182c3e786eb101a1584439885d10cb18447658dfb16b60dcc1f2485d9d621bb41d686e78fe23aaa298cc57277a01043e0853128d9158674f86111d7503262c480c88627181446485fe85f3371c0a58d2681930be40644227881e34f2064c0c90626158411342f9884e03220bac01920cd03fe1448cc881930c4c07f86e70192010432287d7103205d4561856111a905d6243925911a9032637380410c8a03fc3eb88190e8a05d406487c90bae17543ac84d90a6a3c2c0dc869a8193010432293bd0326113c17382f906c2208c3e085d50eb2136406442e785ce1ff20bac0410c8a03fc3eb88190e8a1b9c189848702ea2354356c7c3257d05d62458489090e010432287d710324ef43fe8019121621740dc81750f824afc356485d8d3614d47a986ac8ffb19140ec871d8d261a6c33185fc8dcf010432280ff0c420c4c313904111a919d625984f48b731a8438c452b8ada3a9a189d2b901fd0bfe37e86f917cd0b9e00c82fe84af4f445ff40ff8b1203fc17383b9077e1ff418986a105ce0efc1dc87bd074a03fc12b93830a561084350852b0f9e325c26685b9180e2fec2d387e1264d16e623192a70e3914ae2958deb278114ae3e78cbd192632dc2d387e12651095e18982e7077e0ee407f852b08424d9402081a104ae3f42295c31305ce0efc1dc83a501fe16e43e786750b4e14ac82886f9209114ae35087cf198e324c37c87e10dcd0c5e2108cd08627371421680fe85cf0c5c07f83130ac214ac17387fd8ffa10542108ca48ffb429466242e78ac20c4c42e82e68f13108464a45b9a7822ff2173c56103264ef433a8de70082281464b8f3905cd14ae2b0852a85cf4e0c39f87b704760b9a295c0ff062e0c4c5b443e7890e068a189c31307ce14ac2dc90cb1a5e169c3e794408b731f649c187cf0b72169c6f39441082a305a2dcc77518361f643e78463082a237c2dc8c9c8a570c4c96f87d92706357456a87cf08c6105446f897b12be35444898969127a141495981971ac60b6c560917d08a90f9e189906f19ce37243ec93830626379c20d8d28862f0c5c07f83e70a5610842b08fd08a57331c20785611a710f9e18b80ff0a560f9c3c48415084215846524789808210840d08bff04af1be43e7866d08c6095c509905125ae0b6c3a3856902ba4ba21f3c3e71a5a1be41b9842100821ff43c48661248636ca3c4c7fd19c61f7c401896d10761e043a48ceb0fe2256c6d9452b81fe0c5c37c87cf0a56331461d846704aa1b164bd92d712422d32295c6f90a562ff42b093c08a571f3c8288cb4880b1f7c96b43e7884233b218bc0ff008219143ec86b3085a1014189819307ce4ef40208e031c3234dc53685a70df21f84a198803121e259c47d85c5022e0f7c948818123ba0c5a202c313080a30ac20a8c14880b0c4c1f3851d0fb21f3c02084050a56118c20a8cbb12f514ae189841b1a71101637c8b010e8e05742028463143910162028f09290d10162d385a51be10f9e56683138082121c88a904081ff010432280ff0f7a1f0c1f3840510320c4c10e852a8d631334717452b88fe12943c588228627010432287bd10324e0c1df83b9078e1f0c1d287c9008208ec971886525fa0c4c330815d222a1e242458a1b04361ac2189c7cf0d421b142d3852b18e631741898c268a57095429584cd24e921963e78ce11a3e32a468484cd0d42169c99387e70fca33f468d84498cc22b02202c0ff07ce1ef402086450d660104202872b008210141df83b9078e1f0c3e4866102ba4454244848b08924a7c358c645027e054430486ad25fd18ce3a3815c880b10142c4c2f3008110161df83b9074a4fbc76b87cf1a12347c67e8ca910e61a84a3a4313899a0c4a09fc00d027e3e721f3c041266601041e3840507ce0efc1dc948487cf01041e383e7080b0874202844909450f9e1df83b9074a0f9c60085890d6218cc61546b18f861f3c99e45898b122ffa319c4610b4e1a843e7897b188a495c60a45898b4e1a843e78ccf192a32d43f3846324710f9e1df83b9291a107c6e240ff81fe162473a80ff07ce162402086330d621cae23f91148d631ac46f38e2e8d671d1440c46b18f9e2d1c63f8e8712f637a447e8255185e3422319c0ff0b12) (ReplayFast.packedGroup 6 0xbee41988f3009e0bea685c46b107134261ea86c49903109c96a4c09883635325fac6e90e112ede97a8004967f2edc68582511811093e59f8c81049e2fd25b7c3ab00811bd61e983d50de907c640a911502ba12f48b4836703e22dba683c21d0d29341697d86b89a0344540ae84bd22d2120c2428b6e99fb07f48334cfb9c6a049c5c34cf98d3e470267bce3f19ba33d60938b9099e310846674cef8f7a030c570849099db1f5c3ec8ccc99d7196c0ae4ce98cce4c7a0f8c7b70f7607c40f686028c0b1edc3dd806100ca1812673cb570f350dfe074837e87db14141f64ce5a62e1822671c3a905c2111217dc2f705f609aa66fc9ff16ae3d02664c647185d33163f2949299271ce43af879b19261e72661c1f103d63bc25adc47f291e3c445ad92bc889b11347f28ca296b72d6c7744cc18d5232fe3b48730997b0da45fe428b8dd232f41fa87ca847f0d8c975828b047e0f6a65ec36313512a76260851a93a31f5c1ff840303f2274454e8152997712041764cb988fe12823fcc4870ff12bfe22e8afe9963254489a4ca184823282657c7471e2932b63b486e099531d1c7a04ca580224a2a650c36307ea0a2a64ed29d1099326e1dd83da993312044ff8f41094612845abc57316ad2b4e3b49392914b1fcc33488248dcb15cc2b580b286f307dc56942ad8fe21da4371429b85361b947cf429b855a0a8414d915c855b454415691788463015c02c805d1eed00c60708341046200c418382ad06f2229412c42118ce6084264bc81703a1324e9c98f2525790f162d386a1099a1ae428283c4992316ac9384af98d522be2647c89324be099c8e34c8d8c9217624b9c58f12e51d763ae80b299131dcc2b9882486c30d8418145638ac613da643cb4d1049321634980fb0d29320e3e888389017189c405455d8df22eb213fc55d045e12ac13f41438fae050a63fc02109bd31f612182fc98f7090c9154c77896215542754c738fc21f7c6a04c718176033c2cd4c6f801e3192635c025001e1cec26f4c69875e11020fdc1fb02ad2b7e0b781ff13762b7a1bfc34725de0dfa632c02509bd318e0138025079212da630c07f06820c1c9784c5d91b62152461c73d121108a607981ed04510d76461800f00e508f611e835d0515316e76081ed039d2afe0868abe96e3083c1038b7098b31d0419b4155820e055262bc365052131560fc8156987f194433c4c3d8a9a161261dd37507b530e637589b48d8b1be43e786c4986f04d49614c358492471a618c56b0a292c063ec8b00985f1cec93f4c2d92da4aca3b0d1cd0ec21cba613c59326753096074855125e12ff63508929127a2ff435d4c239d061c62610c7cf2361307e103845f14e117ee2fd85f70485216e02b885a851f09041474c1d8ab625c2531c555096213a2122c30105fa09143974a418ebe1e7251cc75f0e6128de22f92d6943328645068a37084e10345478a41006a194451c4a3795a2107c52b4a199432103420f8a3715a2298a60dc46d23bd3066070806a982f1aa42394c1388de3032608c55d045e09fa607c18726b930361d4845b0881302e09385c8980f00c489191b49807416c035483d907a200a5fecea504920b6c19b4bfb8e820e443ce44738e7a11ca5eac46521bd0536409814c86ff0d1c1bf4af98e722be2033c0a500cd2f463e98f288c43041c80f45438c8218820a3c059028d15063e792cc85d7150c40b854084ff1b3c175827e978b1f3c41c4bc1871e0e040694bb3824221625d8c7e910420d9c788455f8fbe157a5d0c26307b52e5e3f8877110452e4e61981a296df03ec9a04b6b843e2d325b4c46306e612725b3c45f1071196e3b2865a96cb098c41948778b4e04842e2887721012d8637992d696bb2d34411882509462d6e2508b5786b641a25a6c4850906034a5a4c48310460d6c9a44b47843e1292599c2090cf12cbe04c935e96431cc444f86e8963b498416c414f829e100a15ac2b5237e126c8974b178c3e2a4236fc6df0f952c4610e8092961f08642534a218b6a4b923fdc1eb25c916de2db84c485131feca1d40ff81fe0a245104ae383aa07440958ae296030edc82c4aff85c20c6257cc75d0e612b8e042802895c30214043845495bb2d9417e4ad5a5ca0742569c1fd08a12b36566919f200e0c3c8ad4acd959a0c1c18a9000959b3fdc1859154873b03441ce4acb86aa0bf2561c2e1087d2afe0f98152957b106c693439d817e0e72557c1f3021a054253ac1f525c929b66d286191b3d29961c8833c94bf116c9844a438982145251dc7c907b928b62ec92c90f821f242da921d046a289e20183ff03f2054a146c36305192886213842f1765285e2b784f293fb45247e5816321c127d61db8a4287fb4a1c1fe49e9a39a145a4f3cd3f1a8a18646a749d98bc6390a259c4b30785275630f904693a3100c088c1110f952606095802887870eec1de802887830f041e14537809a14da1e1c3c3005116662b2859892cb187430f8e34919b2334760495ba7d238fa4a0c0a52639242e4f387fb0f920ffa15ccdd51b8a18646e542b5892a125c89540ff81fe0a242118bd4854f104c2148bc4853f0a7c15c82b5054e3e82484c64524fd23360f881ce80cf192c03348c9a88e145244ec09903a121ce2fe80d3013229ca432cbc11c4521762d5863e8ffb026419c450f8a1e37122c4c61d1b89))) (q (ReplayFast.packedGroup 6 0x7ac0cc4a6194a62cec479447b883e1034615847b18292976243847f182a104c6154a539d1a11445ff83bf081a3052119c34904650b1e07e82c683530ea4234825519c60b847d281a907ad29468ca83f121c129163df87c305ee29145a88454949f183c5a14a4d8c9242d2525c62f0bad291639e82f70e6928ae133813707bd28a639d8743008105060f58add11e604240a04a258fa2509a4a0c7431281288e2a881e911d1287e1b3911a942318d49ca430b86164684187915c86170c5418591569413364481d8d9b1ced197e339865e940700cc4e5459f8b36167c92e42bb85760cea4fbc6d9229d27c607a807493db153c989459f8b36190c2cf49db86b2127c958455783ba155a36fc6dd0dbd275e41087bf0e5d1ca6394851a89d71b3c27548e38542306242dc2c5229d090e12183028bbf177c60e865f122a238a27cc0e310b507e62b884f882b307e40ac490b81f24722385c90b02a504463c786d9174e4b44385410f821e04424e9c1ef1739272e071806a852f0c1c14b837a938f15ac54e423380fe08ca0a8c3f902a126f63bd89bc938b02640ea49c381a6196c98f85650f3d25963fa848710461d7c59a495b92ca256a4e0c9c1084e107c6ef49c1996e10b467045f385c230822f5c5f30bd61f2a4dec0e9237922264448290937726ec18783071fbd26ee7ed830b2135038607080e3216d222644482d89373192c29f48f582ee059c844426d8fb208d413648eb8cc64c7a286c51f13721c5c47a88eb0a1926e628f8c3c93670e341c880ff8faa1f6407f49af88ca49324d3c45503ea113a3c9ca430a2a34443e5468f8d1e4a722ccc1f703350abe07885390b310aa6849879322410a8e151820f040e2c9a151cbcf040a2caa14dc29b055e0aa4151829b055e0aa47cd42b1970618445c042af85360abc158829d1f410a8e1518f969347119422c8b62933f118c2328b36933326ec56f8ada931f009c270498d8e7220348c6875f19264e4c3cd864f0d0a00d24c5c2092101226e09a889a93132824501845d13a5226e3248f9c89c711641d7846f22810ff62108a0e8613211c184430d8afa19fa184c4670122049c0db41398b4a183c2e24015802a345c54c86f91549023e3e682050043258443d81b0803b169c09085c4802b345c0438309002a2bd457c8aed0dde2bc200ac98907fa0c3468b801d001a0ff4041801f002a00844c48ae30c8a0c244d98085039a04d408b87cd060a023c09c846312c224048c6926f159d04e6043813915f229ba184c01d001a0ff4041801f002a00844c48ae30c9625e404281cd026a045c68b830909c60c1422e808f085a299c52e8a61254e29a2271c3fd13120c3668b842d1136262a184c00d0042138c0448087149a293c5258a510c3a169c26683090a0a469c8ac8249061a27044eb498987fa481400e408f801a007c4e3884d04d6471a00ec3fd145600748c689791312226c4c5808f133e263c4d18999134e0b8422e850521f1226e68b92f5143e26f437e8a68811f023c4bc8d170f9a257c49e898b113621345378a6714ba29a49238a449137270c4c68aed14a2226c585498d9a2e1bf44e289cb248e26e24c5cd1713e2276c37e884d135d26261fe8a2b003a46344bc8d170f9a02240428989143e262c5088c4113ee27b44c689d69423288c04380851566292c5088187040a43aa511c083010a02445128a2314a608140c38fe6944b020c0438d21040a3fba511c0910112020c28282051fe5262e4cf898f134626644d3898b08b21a8428282e11129287e04180870e8245ea4c4cd171386287c4d186fd1311287e1fe8d170112021450f86fd138a272c4c689b8943f02240428aed14a22c2c4c6c187040a1414877489b85c2263209ccd1714d21bbc535401d94562ad41fe8d17003a003404381391446226c3778af91449284652582e1157126360448083010e02140488fff1fd614140c38a529137287c4c68a111452141444d4a2b94562ad45074a2b8e7e02240418a2b0a8a0bac3238d1c811f25e4232846b08be291404789d69457345c81a8a91162e15dc4bc87cd132e307c52449b39a2e021c5838af916061bbc582489b8112020c042889b136643bc0d68fec936702240418085113640da1fec9b307fa345c5158ab5884e345a515ca2b0df2288a504c45b08ce275a4e1cd17156a1bf44e149b387fa345c4d98a089383020c0438fb0936726cc006801f07fa4bd413786eb163a345c54c86fd13812c7605b800d163926ce1fe8d17072e26cc37e8427144526ce21389b2941310b42138a0887fb0ff452d842d1a2d2c3622c930487fb271c1db89c7011e471c68f80c1003a003424f914507f91bfe4239080811f345c97a808f0dfd271e4bc8d17000a34bc97a86ff9a6e271c37f8b0c9a6f461468b4d358c9e27fa699c505284618e24d2c7cf134934c63a192409a5f25e40478004947b02240438a3c9a5b1f0c3e386e09a570a1c16b4d298106021c8e842b79fe206a487640c5818a030431386230cd50aa615482b705624532690ca4f05c22bd268fc4810941346e68d8d1f1e7e0c1c7a24d1f86160c3c7cd40c38186030400284909a3b008400684e092f3021c04289789a373d0c7cc83151f5932b63f886a91959345e51f8aac9a23009c01283c89a1f1d0493f4841908228ca686c263066d1bce3e686f3129d) (q (ReplayFast.packedGroup 6 0x301e34f86ef0c1e301a69dcac11606068a658c4cd0c3232c21a8c7cd0c320d4269cc6ef1cd90d462d3896127aa244c1a886389a6f1ecc2204d2fa7e63492690c6770c7215dc27d89b886db0db43a787809a3b1d0432e482b9a620102352c69f0d4a20aa68bd2771ded341e3b18f409a071bbc96b4cff83fe11e2603cc0715f5339e3f783aa99c7083c30d867899c31f4442c4cb78c4e175a649c6451ff6218a642c7f5105a0efc243907298f3061c2c8495d8b4e49b431d811712b92ece3e88bb298bb19146834a1f8ace287a45bc3af116d30ee232897a980f43dc35c4b2b8c864e7a513c09d037526ae26685a5024226aa4f0c6650cc64a8c40f8b470cb5263e642859b0d2509be029898f04dd26ee09381b0920b1374270804d24d522d635d92f70b7d21d63b480b30e6e1cf444f48678fea289a3f7d24b10320abc19e47a38f9e4f9a365c26307c20cf47f088708c2f185c30e8e3087e7339c3d14315862a26ec7ee414787e630540a385e7881a2ffa2dfc3a908b60f5a1f9c14717fe1fbc4f189df083e16a46154147a38e051c60a89e10e0e30ea0a3c3f318a2219c62188751856471c35683db182a182c1dd89e1266631243f68807011a051c1b484a1094e4c44167836386c60a4a1f9c3f310ea30aa1f9c867238e1ab441983db074a182c622862b1852305462185a5022e2cac431846d1636052c3f385bf116a241441b83f30bce105c3658baf011a3132595cc430b4a045c2df8b3708be2162433c117026a2cdc35688331012182c3138c29188a31241038867188d278620b8bae90eb471c63c4867a10221d461f46ad8d5a0f6a2dfc7cf189516a64ff8481165515ee489890d12c2246c0d7867884f7120455c417f965620920a3c7d10dd60a5438289df13c63134625869f18ba30ac0a381ff1dd230a425184a709020e5460a8b4d0fca0ebc3339393188e1d1c2d38fc4828f278434f87d1192611fc2408c29182a1f9465b86790cfe193c2bd858127261d1c3c0894b129a24944a8895910ce249c80d84d3099616a42df86d3045e09ec603814702fd32de3e8891b12b2169c6234c93a57a3c443a3864f0f02507c33c4c5d8fda317463cc413182931761078c5d18ea0a246144c758fa22c34a0c92cc98bb413c22c91c7076e30a415f848707fd315e2088c14987b1cec9204c1d88fe2cac62f4c1988da31a25f9c46d10511b7e021873108da1b7a4acc3af12b12fc601c84d518ba02525a2cb450d751c563e9861b02462fc43e9871497e31ecc42c4bcf8be22afa5bbcb771c792e9e2d287df10791e2e3c58818973b17c40fd4b93871a1e723dac69f0fc61ed25aacb4d114a196a5a8c6d918ad2cee3f88663166b1dbc4104b2b894612845ab8822896701942594b278fa248b258ecfb90a423eda58bcfd921812c2e0288b5509c10c5604589bb21320c548564b078852105c6934b05869613c2581c36322512bd605e93b095e3335466584cd19992bae5758be095df04c409586aa95db01448094aeb9b6a2f62571c705136902b607680ac95bf1d7c7a04add8fe22092451c8a310490dee6d2820f1b310d4628f92d28093074402481ce8097013c02581d285430d443bd82a106f52b6e38d91c3087d2b6639e927e8dff117c37f4a678212299a054c0ed009202a2567c75f00852ad63db925c953b1fc43f4870e94df1c045c945398a724b1252ec023001e09aa3bfc57d0efd140e3238502929f1cfc914486191e64afc08b860b0b9120060988a5c8ee31d7c41144578e820e443d1418388ae060c3f08d791e8210b46fe46df85b610fa22bc18302ba1f7c3f08d6b0fb6208c240842d1be10e3e36f840283071d1c4308a6f0ec6060c54e838f0fc235e42408dfd08ae0dcc1ba8c7517e21e5c55a44578fc235e42438db7090237f422c87cd129d0e3e400886114de1d8c0c18a9d1d9e1f846bc87df1d661dbc3b887470f521f344528acf15b21e044a5883b12721c6c16d84571b6e0b8463a838f1bfa11644af4ad98fb62b6463a8ab906e637f256cd1c704c62fc41ba838f1bf92b3e5378a9d159d2b5e3a1833c959f109c67f4ab9876e471c96184a107fe013c8a2438f95d62a3c069838f09412ad62108cfe94bb099c4a145f98bf2297254ec7710ede10b43ef87e1156a35ac56b8ad9153a37c255ac7e11a8619844ff8dc89567120488a4a9d93fe1994069821f0902128a537c7dd1ca5218640087df0fba1f843d687cd0dd6005443081830ec61d9c3b28d7d1d9a2bbc75a8edd0cc244544ff924308da123c7008db901a611642ca914118f20e4c3a087a290c31be472848018e8e1f7c3ee87e10f5a1f343b4875f1dbe35f47668eb50cc244544ff924308da38046dc8459107220444a588bf087e0b6c43088010f0121863ee836906e60dd463c8bf30e7a34342108d028307060c76845a190c219dc3d585a094d7194489c430b861640247fc8307200529a6534902902e23dea534c15f02ce3d7a530c1f7289905de0bb909102ce3e4a0bbc17702ca3dfa52ec7c10f921002529cabf0c5e1fbc200447b8d521c22144c28917fe107c213840d084611ec6158c53182a2ebc3f789b5077e0ffc16184a0851329744798833009e0ee43ec89df13c6294c22b8109046e00a45308c2b082610b460a8c530fde100459a8abf0d5e0a22530c8f314a604245308f0094cf) (ReplayFast.packedGroup 6 0x1e5679885510f224dcc89e4791893e274a2f6d16322c23fdc850916b22da167e2f180d887b3002c09889808277043c55e8dd4821f10b4083c4131a9d02e61e5842111a901967b882951ed60b3c63084751edd018e3828aea80c33e2c0b781651eb23dd4083815280bf043c0a940358d521cf439b889f22c9005e58e8f468017002c031806514ae2aa43ea8017006a28341f086ad07b6189c3e187c70216384c4038645043a218c02f808d22ca207c2cf869680bf2aa4506801707c200d435686271c260f6c3e188071bf61e54386805f1066182c08b9333150e291c54089df0b4a117467040359552018400b83db006a193c4c28a8f151619445434061955200d43278a19118a2c4a00bcaa9002e04ec55480350c9e0f6405c80171c2a092452b806500c228c45438ae50fda18244c287911502168c1ee86eb0fa2045c2e288ff11f224a4a028a47075e17b454d87e5106e1a7c54a45ed9be22a547e98a9e87b32c4c05cc017155202e409dd333150d02e65548ae9006a17b450c40179552496400b8aa90c4e2a3c01a86511515006682e81d2802f38545548a0d15a22a042d2801701720f6400c8b14802f2a0452b80170016087409d899311e6291c22f8bb295a3177458c8aa8941b295c506840d15a138562988aa88033295c55483dd094e0b2400c88170c8237ea704c4ab09a92aa65548e09083628c2709ca57002e002c992813a8bdb193c462432f826a17b43e485d68033295c005801910e2129c197826a930b019403089849c23117c63c4e0f9f4e0102706c61d0242363a6aac64f0a31017e52b806300be0e2c6aa4e0b8492266a568cad1146138265688a5696630ee45984e078de2031a702c61115f5153e2a784e89c07020403e907e9c0324a47f44dfd814a2b5a6aac263059d2316032806300c235544624af7826a28ec6464a5795ee295c2168aa895ef295c6fe8ae915ed37f6518841314ad37ee00b800b121204ea6fcc11724d937ce3a088709be3019403186a90ed232ca6f7c69f0dda1ae244ec2191139014602894149bdb1f3c7824deb96b2103c5a04c1d88fe42a460e447b8fe211ec3b48ab7261e1ba251bc7df146d37a63288cee9bcf1f9c7264de597d239c43788e6a97eb0afc5fa4de388ba117c59b4de19cce46ac6254ddf88da05fa6eecbc70832348a64fc3af0752327a5cecb9d18aa3c422c3c4690b0d376e32485da9baf1fd46eb4dd9891e22923cec7f30476010c3cd879d1042122c9cc4b5596aa2d340214dd78082121c3b84dbf804a005c961825f238d2cfe5da842b1969093e1278b3e9b731be46dbc40f1a990c8e1918ef3207a3bea349c8150d25000e3bd80e9000536d64508afe85ff36d417f8df91cd136d673b8df90df62fa2338c67118a533be2d58c788b0f302c0938cee812f025c2c34db39902393215ec2bd268536c62b58a428a1b1dec074850c8aaf19cc2ab4a118a3e284204bd359012d35e690e85d8962f117c6bc4b0189822c023c1cfd9162e3f8c29290d4874303e424f83a08d2b15f43c287830dd61d1c40693930c16193c7d940fb904a1a5407d86929b371f4c3f182530f6a3f1c9964d978c1e2d8259cc4870ad22ce44114d958faa0bdc43789a70fd2217c3e54cc7885a109c66349718b2a1e7a453cdd3171e082473046858d0a165a24bc2f7114d125613183e0856f125c2368495056e3c0a06cc97101b200aa3ccc0871f81076e03e81da8aaf15340738557236d167e3cc80fd248a159c2cf4ba98dde1f744204b3188fe113a596cba916621bbc5964ba98de21bf45d446718c323122337c671228e19bc74846718ce23a422f3c5e718292d5e4118b571049364e03f8341263527562ee89d50c2a398a0a4c1492716298a6c8c4a117ab2dac2534847908e2f526c7c4cd25263fa2010c4650041362e4ea8e4c9b131f0c3e386e296bf15145af853e8a9302943a185489b0f193c91f4d858c9e3c7c2934d83a42649b26c0c2070c3621da6bfc7cf16cd35f63af93929af706740cd904d022a009406784f30c1126ee45c88bd11fa21ec489926d137619c49fd4d798b4e061c51288590ce21bfa6bbc08b066935d648f864f166535ce3f98c19104935c630c926c81671da40594d6fa7f624645994c7f8446335a006c00d18fd35b608f8b6c9ad7022c1404d698fe61984412916903de228a6b3c1870b4e2c265848c689acb11bc6344d63a19e33725bec427083e2df26b0cc6f0bb1357e5b6820f170d357690985be99df484c1eb4bb98852107c5dc4b9b9b9a2e6c66a4ba3a3662e8a674c66721b12e4e089819c943f1f0c41048758d5221d207dc0fb143d26ee23489ba905730f441546058e0e2e4a0f8c60503e11d864bc8b5a8aab1ce43b042238446068a0a4c555029132de3208cb680db03d40364ab58c862ad24b8c54f12e10fae19383ea855f1a0c15744078c8e101a62cc0c119dd25ce39f8972855b1aa41564a658722316251cc739147107163a08a64815307140544a678372299a3aec7f319d107ce39c875c833f07cc0cf41e588d60792516c64114591466308851896c31f745b04d5b88c63e426acc7d1264d1fae3f5935098671f4c92b4223844630ca4fac64921cd06d623481b48c2f1f644fa42e78c2e0b9a153c42d054d01b6166806c9aaf07d48334d558f823a726a9c6410c4e1a4a6a8c7431979)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c4b08901081a41544478d4686a7002c54c87e90b52351c92c8b1502fe0ebc305870d08da0d4a1abc00b16ba0e546c84353989611742d3897510b24cd408b844107c2061c13293f917110d3e51f845d0c0e15f472d88391296258448085a7281e1d1c9c9815d0c9e391491e851f1c090d1e1b98839129628fc3c043459bda36a215ec15912fa475415e8e2f1b3a387c6208e271c5211743ee861d1a050af68ea897d09ba0b043d18a090e120b2c15e8d9f1c7a38fc71c8c4308ba257c494901b04920d0e12a8ccd238e0cfe20d8d3e857b1c4c2d384cd23520a7488291ed09fa0b3421d843d23a6207c39b91fb0d3a1abc1a68d05142e479c36682bd18ed0b362668daf1b521f746588c071b4a19846d042cb801628246d38a991c6e312c7358e691cca11743ee8d9716c23494722860b1cb61fcc33082c581f6057214bc4591bd905660ac82970faa4af4150c72510310a5e0ac82ab052e28241508e2f1b3a387c6208e271c521f7422e8d031a4a183c71291151c410a860ac829705560a84160cda31ca238cc72b8e53188e0c4422e8dec85430a84155c7f10ed2208a150c89f09ba1e8c504870905560a846cf8e3d1c72310c22e895f12523bdc80d8bd9049209541688ccd19362b2a150c89f0e2613348e991ed053a460c27e8501069e0a84392882323f61fcc80891e70d9e13ac15ec8e50eb50aee6d68e771cde10e43ee869f1a090ace67c8da8855728246d38e37189639ac7348e6508ba1f746cb8d251c8a445472d42978e7a02cc3848a090f460a5c7118e2f1b3a387c7138e290b4e1f7434f88191e324de479642978e7a02cc3848a0909ba0a5c6d18e511c66395c729831123a644142198dec852f1cf405987091412137414b873d01660aac6cf8e3f1c721f7440c8f191e6e3cb431b843908664232155c73d054b1334150cf2f10310a5e3848a090f46369c73488190f6e3c6479b8f2f1e5a208c28f8433195d05661af825b10261cf463e82fd0fea1fcc3f887e924a22074011802702b213d45048296844f089c665429da3f247b431a9104853333746668cd715e233546038cce852f0b9c316920f21c2482488c920104eb178c31a8e4084b749fc26e88190f721cbc40f876914121c2479b8f191e763cbc31a8e51062238ca119c08707b20f7c0e9826307d508a612481171285084608b88f283db38fc3588e6a83cf2d0412a8b8883bb108466a41db9cde25247144169801605a20ebccf51c7d06b63b48c16831f103465a411182222f720a8ca610e5d04762098d42822310446a1410d8d5e30c207ac9d51b15036639c8a40812f049c5bf407b958236a203bc40f195501ce2078d2280e3109c655406d92362cca02ecd311851016e3f88add104211b43a3843f0f621c6a02cc769156d015e3fd81d4807311942c8402b8e7e08aa007c0390c9e01ec2bb85510056149406e884f109621544709337110a236443488d311ee0164007805d01b227b425585e11c12160c2c286c109ae19cc32886590eea1bb434f850b11d21d3c02b805b0f02252c4a6892511f6249c7ea8fc90da608bc8918275023a096202dc74f0eea1b042ee834306d60d141a086d3139624c447d8fc9031e01b402d8f1d223e44bc8a58abb224901b686b90e3053242ca02dc05b00da465c42d8fcc80db0a648c58f351576476a02dd1a522ea43f41fc807680af0cfc32790e10cde482490880890ada0a6448591bb0682473a007c00b00b200ac42a88f71096234c42788d9110a4cdc06e85250aa215dc01c84c7011643440079201002a160c2c286730eee1df489e9203238a03e40f6835b01a60a742b6918705d647f412d8c41095a322c8b184d70caa0c8437686fb046646b2007c05921a200ac42a88f710a620d44288881109e4cdc42580dd0a4a154401c807b00ae461c038805b238a043403682cd01ea4194007913d03ba19cc0d6809726da0842007c64f03da0d740398795001e1c2a086cfbf054a280a02dc057230e016c02c90d10056213c99c933710960374292855100720d0c5e181db03ba442489e810d11c63efa086c07707c609f48b182cb056501c6005805b0aa202f4068833f03b6288c88491d71aae0d641b391ad238a480c150877b1f7e0a5c92a916280af01c41ab80710aa20164868802b109e4cdc160885511ee212c06e8525011601ec086805711d21e5408891d706a6480a02bc05713e23efa086c1dd03c607a489e910923ae03e424f89db07f20e8c80782ba80e300ac4279337058201648688853106a212c06e85250aa200e403d91c500e2079c0ed8a2311d244248eb81d7021a05420f3d1c500e203742a8808b00ae3efc0f392030ef6025c1be866d0ce6124c114913c83cf015c7df82bd22c6471436c914f066a0aac4d64071868e0d1490191d707f22d4202cc02b10aa23dc4278885266e212c06e85250aa200e4045807b00b2079c2cf88e900e2461c14e82c1058a47141a38341240627dc8d642c58a4a0374015884f266e215447b859f1096079c03d855100b223a40458039110a01c48c3829d058a0b044f842c582ce3efa160c295058a17b214ec551240216143be91c5053a0a5416085ed94063efa14ec775101a0bfa038c33f028a0d3c1a191d700e2471212dc22f0d6e0a7412d40718aee131c3278795052a280c7df8071059a17b4900822f231d) (q (ReplayFast.packedGroup 6 0x4841028020857b4af4399872f08da0b6c3e38a5f174233520e5c81708ba116422d845f1896373466a8b89162a1c341318dbb039612520f4c00b02b2205440b81e90fe21aa43b48a3d016601643e588230e62493c2b581fd1a5a0a2c833835f18f632cc5fa82870586124415e8b2f0c9907a60ac87a3141207a47118e2f1b3a38b470f8e271c52169c3ee869f054a257c8468929075e0ea480d8d3d09d730d466542a58fba116c22f8ccb16fe19147128619215e20f44b3811712b24b0c69e41e98e1228240ac84dd0f460a947198d9f1c7a38dc71f8e3909d637142c184fb249e16445b08ded12ea4ad499a85510c9a2e0433681870c7e18f488587b30ab6177c0f484408b2338e471e845f170219142cb8e350afa445c8ff8437086646e48f0872d0902483423a86cf2325160e71e8e3f1c66205c2858b611bda15443268b81030e444c28f91171e2a1a0c3a389d68aa319144ad450b9c7a117422d845f188633345c086450b2e38d42be91f3240e445c2918437202a46e40e5832707c113ae22c895f082a24a469f842120360df661a8ccc854b1c2450484dd0f460a9427d924f0b221334882837d1b46154472b437d8b06169c26684eb030e142c261837c8b231e8c7288da71cd639a473285a70b0a2d846cb923d0c1639143278baa8b0b39a473587091412117c5c486450b2e396c2be86190c62482a152c709141213743d182a5099a441427e8e570b0736b473b8e6f030e1f745c78cb10c8a398227ec4cd09fa368c2a8ce591ca61f746f68cb108be393c3228b8489fb133488291ed0b4e0a7431a82cd030e13f4261850b971619142cb8e5d0afa47ca261c69f018e37b4261892289fb13341be8e711716373c322845906a239721bec0c7052e24a41be8dd512da42ba261c435086620dc8e987dd0fca12046a7437d857219145b642a58e1228247288da71cd639a473282a50c8a2e2422f81da854b39a42cb8e5b0afa18649039117215e18d44b7891f1f65076e30e8b6082b31e8c0ac84fb249e0a943ea87e926ae145426187cb074a0d4c0ed8e231b3a38b470f8e271c52169c376869f15b2310422e83571b86206439193931e82193c69e86010c710d5ea17945324790d4e3ea87e90f961da48b292bd011a32820edc00b26ae1fa43ea808909f61e8c0ed8e331b3e38f41fc8ad91886206439192bd2726193c1a98dc5169a2c543868357072a38d4253857d03fe25da1a9ce3d0c0e48f4a0d85ab1c6a4ccc71841db8f46076c6d18e511cae394c1888def12422b641be8c4683b713ec3d185a709fa0d4c26681db1cde0fac34f860b1ab229e43f288ff1a9a24a461c80c683b713342d38ad9068a4964305891714f2061c47f88f9125223bc95a8def03b6149c31c8b8b1cba12662bb849886a74d5c28a84c30fd21f543d18e6915b2312c1a78dcd10321c8c1a98f410f2514063058ce089fb169c6d38dad1b521334376869f1bde341449587e51202348c4478a78854b056492784fb0f460a947118e2f1b3a38b470f8e270df213f43ee87e11c5234f43548769196632b4143871089fb13f4189c45d18821cf418944fd8b4e349491e92d709af0d0c712864f0c161dac4c743439a4a4b5c712860f02ba3882189c45b10321f6466542a582b2493c1528cad0e221aa4927876919660a1c3f8808900b230c42b5802510462c0c0fe83570c620c4c33542bd80161fc455b8b3b10462f5458142a582b2493c26e8a090e120a946d18e511c66395c72c8e530622301c3ee91051bda390465884371c9e46a4396815c854b1e8c15282bd1b3e38f471b8e3f1c720fe44af89292036092426b83431885135e39e84d70e8e2ac437943f988ba0fe439e8c42857b0a943848a0909ba1e8c2d382bd1b5a39dc7378e6916ee1f7434f9105235210f468242bd8b4e0a943848a0909f613743d182bd099a44148d484eb086e27346f68e5d12c24f5491e88f10c163612275c4cd1b5e36a41668c071bde368449587f316a617fa15ec5a70e12282426e87a31b4e39ac73282cb0fba1cf415e88190e8e3c9c78c8f2f1e6610dc0c48d2516c248f478a85510bbd0a963848a090f460b6c3968727054a367c71e8e371c7e38e41fc881112be37b445089292036092426b889f18863bdc5ec82d106d23c4c292831a89af10e46e288191e824fac6764439882a10842158d3f199a1e5c5ec43f988b621c466642a58b4e1c2450484dd054a0af63848a090f46369c7358e6510321f743ec8f3d1e66335436493a482b305644be82bd15b200047118d9d1c5a387c6208e290b4e117492c860b05810d6612a812311690b067138e1f0f46257c42c8929022e406c124825507c2332a000c97d15b20b044be87130f460d641d18d9f1c7a310c22e83f91b8a002c22e8e39150a1fa44ba895f266a24a480d824904aa33341ed85a9074a0eec0bf8d3f08da0d8c3f28441000218dc84643f992fa38e437683730c0e204441c8ded0a4a22844a5831f281e092412a8747199a4c5439b43a3899a0e8c6d68c511cde11741ec43eb9cde1a7c40692d10dd635347f483af0fca4bea1ecc95f27aa24a4305948b018d0e8e92c860b14f223fc47e89291bde36a4626837d88ba25ea1a2c34506ba0dae29893d486bb117422c8c2a868b30a46cc846306890d664be87a31b4e38dc6258e6908ba0d3c6e6835319aa) (ReplayFast.packedGroup 6 0xa9451292d71a4a193c3078e251c4219143f98d7a82131f741898a2525ae349426b40358e122824000819f0f4600d40848e3d1c6e38fc71c815908be0fe45c08645038206f42cb8e350afa4374838815b228d056600587dd1c660604042895f12ea24a499a901b049205646e2819d211a11042d5846d1c621fcc0bf419d874a0ea42184159882a108469f91c71999042600080350e1228240cf84dd02b2133479790c90566076c1558e531ce205847f486bf0d3a1ea41248cb11cba19140ce8b93021204548b9906307be0f5414c42b3899a395c7378161018d076e0cf84cd2192060415981db0f822ef408a82c194ea2092159c00b099a3cbc04282ab1ca639c42d381611fd21ea46588e5d05664564305860f1a02391a159c45d10321cf462642ab899a37bc494896d02c239640f4c61d215d058649589010b4e29e40b085c683b7076c7298e711b9e169c22c9159144a182c307864f2656391a0edcdef052e248c4958dd51b924ad44808c070b4e18ec53c81e91b8d0566000803503b605620f4c60b0c9e4caa0acce6b05961f64043c42719a900d650487a31b4e367c6d18daf1b5213342d387dd0d3e301c1598cb11a0a36846d283a5079a44546558a7502120f72000c1590f761f043e287c903d2096c0008ad30ed202cc43a82ab12fa00d439e922b069617ec2b787ea800305640f485a3000236742f08086854334f42068cca810f38a47168d9d15b24964620860b08ba0b02000c15903d2096c3e282bb0002205c39787350ed6021c15082bd05ea371215ece391c6e38f43d1859f0d150a860ac87c503d2096c00088170e6a021c397876b05761f042d187a3057a13341508e6f07d6182c2c885c285430a8417ac3950d150a8626682bb05420dac15d845907461bb46e742bd9ca23d2c15e42cd8dda0a5c303851f06ad0a8672982971b9100060ac81e904b600043dd8ad924b20a8495e9393245617a401193dc8577369c2c18d9e83d305643e487c50f821eec0f4876904660aec43a86e900b20d2c2fb847a85771f046d88820832311740c88c4a853b367c536860f02ba3682119ccad055a493c43a41e982b21f242d187a3141207a47178d9d1c5a387c7138e290fba1a7c11982a512be423449483a9203613946654233801629f43e087bb0466349496b83431c4a182c30780fb0cc23882119c45d032231020f4c7091412056426e87a303d208cc71e8e371c7e38e414e83f904b6142a14ec7dd0f92168c4af908d12520ea480d84e5199908ce0ac8a090e1207a43e285a309ba1e8c119881703b61334882825b09fa1cbc72b82bb053a207c8e9425b8f82290c6d8875683b739ac7348e650b0a076a119c15914121c240f487c90f76168c26e87a3059613348828345086e10cc22e82cd2352474c8a791830466120440c873d182a2ebc13b8c4c8467117c22c81590f923b641ae8b6d0e7a096c17a84c104650d1688285ed068a39dc73782bb0fba1a7c8e98d0509020ebc6a64345868a0d4a2f6c5ed19f239ba2f6c5ed1bda373a2f6c29706a7456430e8e708597064416542cd8e1228243d1845d059a206439e82cb18a23134266834589864412166ced917420d720f4c4dd1b4e367c6d18daf1b5213343ee8c07059a32c46d0829d1b4a290c3b5815c82b3056440b81e9068a1aa4059924f06a50d160f48159068a36742f0c68b038f387c71185a70f46071c2efce271c521a7c716895f12f625d449488fd203609242808ccb1a2a34f42eed3d925a114061f086ad022e14020e3c45d08b2116c22f8c411b86332c0e38b7e868b07a40ac87a3068a38f471b8e390d162a146cf8e330fd2205440b859f1b8a0e543b5948f26ae1ccc9c98f4108da31ec3338d3f0bba38c41d788bf0b561ed22cfc00b069e1bb4719881712ea257c4b09335125220ec43d891f203609242cf864d1c6a15f43bf869524361d1c1b48c43257a4e4c19e846d03fa02642ee83370ad6419a2eec7330e5e0b6c3e38a5f174233322cfc34f0c8a2e040c382051aca06c469f8117023e4b0c666434f88ba116422d845f188637146668b81038f0e2c13183e1038e129a1a2c1e90f460d3c2668583068a395c73785a707d6182c53c859191fe24a451f80c6868b07a41a784cd068a394c376869f1bde24ac480891f24b2182c6c78afb1c821894727816f06190d160f48a3f03d20d3c1a2836b899a0daa1a2c5a702b207a41a78583099a13741d184fb01124d5c1a2870d101a4414305843714f246a447c872d256a4ffc9c94345899a16441ca83448747133426e87a307461644386880d053a182c342868114f247cc47f857d125237bc72e45918f46160c22c85a7099a205440b859124b20e2c30584a728ce1a34124864d112236ea2c8cdcf1db21a7c5d08797074a349c3f28d048b0713346d18dad1b5237bc2a8c92b120214c453c434f83d21fa47a5815903d2369c0e58e510b4e39a43d182bd09f60d3a1cac00b0fd205fc5ae8395094e2dac10c864c869f25d44af923d256a20ec327863f2726061c3a38b890efe191472d42bd8396169c7328e69102e0af46e69259162a002c54c87e902fe12046a383af0fca0d3c72d86450d1a18945c484a71c8a31540c38ac9029641da1a7c8170afa3c5491c87471f5d0af6734834f12ea257c625933510761a2c15e87470efe396c4618b89030e))) (q (ReplayFast.packedGroup 6 0x4263758e3d1c721c343a4838b18464c94a0d8e3481b7016c0008035032e137471d8e7327b6169c06d81088263002c59d87e90faa24241598744821314c48ac40db801638ec9ed8aa1270e1fa43ea845d08b2116c22f8c4f1ba233645c69259162a05fc30586eb090a519c53c824911fe0f841ed892902621f243e3905d1bde0f0c73684c5009213bc315405b800200d40cb87a31c6e399c0848e510a0a169c7348a97152625d44af8961180a48fc99a893711de20ec48f81870312062c32789c917124e4c732874700b6058438c82e505c6396c35389cd0ca60a0c34a84cf01b64c02084ce510a0a39a454c84591b9a06446a381091cca023420b8be082131a8c3f28108832f36ac6d38d9f1b4603a651f84cd0a0a0f14a2989e4806b002c00087a3006a388c7178a7d1b3a38b47158e1f1c4e169c37c81db12f625d44b4933501d2370c0f48e290fe2065c15287e1059b16a469e4197944a193c4ff8add183234f2074c5a703b625d499a86f9032e03a416687470e2e0d0c3d68444859b169c0ed8975266a03a46b28d3d12be20ec37c8a13174a31041ba8bd70f2e0af62108cca81d3065c28385a703b6258448f855d09a6132c37c8a7b14ee06240c58635054a1f7c71080e90e8e057467189ea81d3257c41d86f918423c545d282e505c603a498042a58d420d0c91c8747087a30820cbc5a703b625d495a895f127a157426984cb0df229ec53b85b9032e063431c87470e961d341728189031610ec1a181cb10621f7c1bb89151e26197c58641db8d421be453e84591b86064469e87e112b2259c30e88028323002c64c41098e92169c4e49443127610d44994035800200d46cf87a31c662a0c71d8e3d14fe38dc71f8505021238e43f8819100162a143f88dc50b520cfa0c8c6f90a0a11644ba855d21f2269495a93350992134417282e30e8e1d2c0c881cb180a18f43d9864f17e611020e5c18903164c020c8c57f06ee3c4a084c00b1c7a1be43508a850e920cb44d28c230c16116422f941b1b8a2e0471a8c5d043a324a01ac00109ba1e8c01a87f1021206440ed8e571ce639dc1658dd303960aec35085050b4e133415291588577141426682bc8397395c22e845b08be314466d81cb05750b2e35085050b4e133422c9159175a0a9660290f90ffe4dda0edc00b0f46000426e80350212064426687f103b62a3472c8e550df21574519845908be24ac4928dc9170a24044a585a9149e350c72087e11962393c330811483b71e8c00084dd006a04240c884cd054a076c16582cd06461414155c95f134a23bc15542cd8b4e13345d684cd1cea15848ac42cb88ba116c22f82bb0dd61be417f8d63038e314a15dc4cd0fe20aec28282bd878a184c4f242bb80161fc45508e75189e33645c687d90b52352c3f08cb11cbe2cec159c049169221cc05d81f7190d0a962d384cd0f4611644ba895f22b224dc49488ef054a0c8c28285b905571ddc29342a5899a28cc2b08e7483b713346e88dd50a0a1be44f283c50e8e07063278ab68323399c73581911b9a070473541cb8dd60bfc0e3c26307160f8416c9311094d07060058a990fe216a40cfc41b1a8d06763a392308093002c59d86451032087444e8049192e2d3480684a4832339a472885050b4e1164602895f12f6258491f8181030e23bc47e891f0c9e2e240b08e5b0c3235c41868283022e07fc04581cc82c3002c54c87f1156e2cec412836716f617f4638859b01e229ca08ac00b0fe22adc59d88250e8e0d9c59e8b7a821336ac6d38da31b5a36bc28284cd0b4e1be44f29465010b1d1c14e403594121c240428109099a00d472b8e731cee39bc2828c07175227947258633210d00d600584cd006a04545468e591ca639543ee8c070aba1d2465888411c82117c8fd8e4f0c161fcc5c2817f103e191407d4115899a00d42d381151cda39c41e294650aba1864327860b08be397462e8b8a822b169c2668def098644140b0819f219100d608a8297006a372208ace6d1ce2373c22c855c806b0a5c6e88505006904267288e671cd639a473285050c3a0cb2042cdab1b4e368c6d68da90a0a133401ac74913c900063d18001006a06440e080851c3e04240c88e230227169c2ef410988ba310458a8ad9038e1c32042c035000206440e08109022a044c6e28e371c7238f43f48181010a1e8c005895f12ea24a499a901b049206746ef8440822b0fe41a7868a8227042471b8001006a064471c8e3d0dda38cc0e081810f46116415e897515b24cd46218d65059a50bc69f87b30e8e072c4fc4109800200d40c8819f09ba042426681131cae394c6f7892b1202247c92c860b0b862d0c2d18e4120d6165c727857d061a0594861411382121334000803503221fa43ea819f0302169c92c860b14f223e495a863b0c9e4e4c788876b14ea07d40128113022a066c27987cb0c121c84484862a821307040008035032206043d18e511cd2042492c860b12ea28949ea92b50c9e06349c98a3f0a3e32ba0e5c46d088104260e581088383000401a8191057636720c8c7e90faa2b4c3548bbd03ee41743e5415b882a34f201ac001006a1da435487f11042208c0fe8bbd14ea417401287cb1862204c3974159944a193c02c410988b606443ec8cd4806b00040c087a3141200d47118e2f1b3a38b470f8e271c52169c3ee869f0212) (q (ReplayFast.packedGroup 6 0x24ec47e861d14f10ace2d384cd068a0a0ca3282bb0e8e183c3fa87f30566391a1a2c4cd1cda1a7c3ee8c071a0a32c472483af1cbe2acc6a542cb80161e8c3af8739231a0b2c1a285ab1c621d740ae8b55073603643cf8c9d0e1d0d1656f8d3f1c7e38e434f93ed0f4625644b392b312b60bd63af815d05cd0b2e56f87390ebe13342d382cb1ce2353c34f83af0fca341437588991bc90b2e56f87390ebe0b2c37586fd0dde22645f142cb8b4e13341598d49075e1f846828cb10d3a3974397815d09f6391c527860f11fe23e448b88ef256a061c2938bcb09322e2a159c4cd0d3e1f746038d0519620ebc6a2815d1a8104563d18e511c6e39ac2d381151cce14141598e650ec62b040d18f41010a193c2368d470c720ebc487896922061bac5fd8de0856714142d38e6b0d461f7415987471e8202146a383af12b2255c4b3893d0e3e0b8462588030dd62fea159c5051a661c64327893b13fe24cc1d78d46822b1d7c56f81150fe21aa456081f3034630c49278483004f009c9ef41158e721d7c7358e65022a1bac37b889917c104563af8739022a39ac56f8d470fc238dc1598d251cb50ace56f8d471cd60acc20c8be08567002c39c875f15320e5c9d089710b1a2d349d486890949045622e845b189633545fd839107561b2c38740ff8016016c00084dd0f4603fc5468e511c6639641888dc908b225ec4b488fd149e39043ae81151caa2eb437586fd0dde2f747298ac103461124111864f0cd2393c3a083870c324b34623827109360b848cd411586221d7c0ae8e4f0c324acc6978e530dd608ca07fc05b00021e8c08a80ff056638ec5428e3f1b8a14143508459112a0b8462181db0e8238e41118703286d0ace3d185a705662b0432782cb1ba2296c28283c50c721bac4888223127a1d049238c2a85972b0432785a7099a116417a850505960f1431c8aad0dd62444111893d0e820cb69238c5285eb2b043278e7506a24f5472f84490dcd0ace26687a3056637546e88dcf0b122ea2159c5a708b20acc17a8e751ce21a842828895134a301421e86c324710c4e3a389a485eb0b2c69c42b388b2169c26682b30a0a1a841e28a330506193c49189290e8e208495a89370fb64fdc38f843d12ad0ace67c8e6c850714144f240ff822a016c00087a301fe38fc6e28459102222fc0ed8e39158207cc0d18af90c9e13ec23682db247a1ecc21f41db88b225ec490869f0dde105435d8d3f026310841be40ff80021d7c09887f10d5207cc0d18233249e096c38180ff051504c608a84cd00021d7c0988dd51b9e1f7460386ef1b8e32c40ae8dca8263133400087390ebe016c3d1845902621bac3cd8577032e13ec94b419780161ce43af879b01b246344eb872f1e4a05863df8770826311643af84cd12f64f544908fe9018e1ea47388cb10c1e39740ae8e46822b016c00087a31c6e39ac6e685a708b204547338505180a48fc3278ac11cca1f74351937717f1045673584590b4e1d7c39c8085022a399456081f3034608cc32784fb08da1bac31c8ae717a504563ee8114810b39ac8cc8084822b1ce43af8459153220e44b381130dd603643cd8dc100161fd44fc8f251041044e4018d25010b183c72d815d1c89016e0008da71b3e368c6d784cd0b4e016c0428dab0a0a044c6d4876315820a743278a79256e18e2089c4cd180e1bbc6d087f3057502166cf875f0e722b7c14e8d2314f224044b787e10832200ca018bc680b7368c6cf85a7099a016c6d5850502264f5404289a4822736646cf84cd14923b644d184630fb230a43a08b9914da2ea4a328da900c71bac111405b9b32368c6cf875f053a4f5453c8ed912021f644b792b3082a36a469187f10d5207cc024c3b7006b096c3e540018f46000401a80491c4638b47158e1f1c4e169c02d8113011a2f5c37d946b0492094c66586ad07c2182c08b885880b7002c0248001006a388c6ce8e2b00b6370c70f85a71c4e1a8453e87e90f46117422d845f02fe31046658b7f24b22c54240860b1a7a0ebc0318131022a036c333862a81b7002c0bf848501b62d7208ac00b0fd205fc24293930ede321c06dcbc1161d018e714870d0fca125441b81171635016e70f8e271c5a1e8c02d8a3f08b2387c4b0891f175a496406d89eb00c604263278ce280c711645d6895f10764e4c3a3878106ea018c58a40db8b4e182c42c895f107629f40908b7f022a193c3228975256a25ec47e860b0d0e257202dc459022501260008035270e13743d1819700b6012471983111caa036c51f8bac81b7002c3508a8d0fd21f5422e845b188e334492c8b150c161bac6c786c7022e168c2d2849507c20f74720870d0472099c3e383bd258200a2024c05b000200d40cb93870f46036c084804881cb24cc32783af13fe34fa024c0e91c7a05846e28a85150614143f487d512be25d44b089a521f224f441d92b5123e1d1c3a5874905c2504c95e93931e8238e46218181030e0624241864f011a2e0431c8bd90092168c37d85971c6a26a4a35857d0d2a19ec072918882c303a453f8a830a0a25d44af8961134a43e495a89371076247c3a3874b05ca504c9c981890316193c31c8bcb0b5a38c40ae8e35139a1a542688377105e364a084c03500b6036c0748a850d421414000819708ba116422f8c431b8a2e0458a81911a7e0424046841717b1) (ReplayFast.packedGroup 6 0x351a122cac113fe39946a381458d4605120d2c7e90faa1d7c39c918d0ee24e4c2428483021a010c56c83ab048a19342b280da804f00243f480010f46009c7118d9d1c3e389c6e185a7059638ac15981a5054a4d8471442a5a73a2f5c37882a4865b36d449641a59b8636743f487d51a7a069471488050ec61c0469d8d89076215bc2f78b048567002c35084590b4e29f49c98f1115822fdc3a38e29034a34f49ce848f17ae1bc43aa946b05b60b8412482b31881069622c83af03490b2e6e1898d0e0e33ca152c45912f6248420e84eb1fa9091600588eb03920fea021c35f048a096c63d4027801200043d180271c6638dc0218e3b1b3e371415287b30a0a0b2c9ce831388522f62165cd9f1b8a116469f846f23562694621874708221d043028bd8854b11646c382a485671d041c18336854b141422c8313272505161d787e512664d3c49d94108087367c6e284590fd21d7c02d898d0ee24e4c71c870708da07f408682db06be453c24880430f6613b2021c75f2726193c3f4877108da26343758043074a1eb41d48ccd25a2182c20181450be238c42f28907124a13947ea404388b213b2013c00b001200043d18027099a010c02482a5151a372472a82b31ca6201453781a30c161d042368c470596170c3d991aa85970b8447f88f912524cd4742921904a2350c9ce8bdc8567010c02482a51b92116472a84cd05664e745ee86f117590ace6a184131b910a9626685a701d2374422c82a51cda4f8c40242a588b20f6208ac69f075e1f946ac8d191a0901266d180e91b55010e26687e90faa1d7c39c805b131a1dc49c986eb0e0e11b40fe810d05b60d7c24880430092248c4958551266a24046e48459087e4b443d9860b0b8501262668fe9018e1afc34e8be304a61cbc0248cd68087368c6d48551018d009e7288da71b9a169c22c80271582016c327923f1ccd009e6d38dcd08b239442d38e65004e399c35180431b0e4e4a021c50508b22c8a013ce651b4e373422c8e510fd21d7c4c6877127261c1c236864f021a0b6c8a780270f5a1f8c21f8e45117a057448f8ce31cb5009e3af93930c9e1fa43b881fd08da1ce46d38dcd08b2169c0138115008610fc34e88bd0e5e244c3d241158c9e169c1d283a919aa4b443058403028a17c472285e5120e23eca1685c4821b4c340868a38804f11b46d38dcd08b2351c24883af06be010c34e8a38801300043d180271c4638bc6ce8e1f1c4e169c0048dc3051604543b18ac10346016c7a0864f08da38ac69e86a10fc24d3c49988b904da1bac5fd8c4108ba2b0a136c6a1106e248c49988b905063f4c38b8249087e297c22e8ccb18821f643a0839119cd045614585a71c4e38bc714869f0dde1f741368e2b05061d1c7a08114851729f41d781911a790a0e49988371276248c7528fd305b60b841248a65188109b67178adf022b106c69e40098016388c2d38e271b3a29f4717845900121d8c56081a30c9e11b40fe805b1c561a844ba8c79266a2dfc08a87ad0fc21f7c21f91ab1a7a388416d8c41091a1d743a083830ffa034a08ac00b0fe229f41a192390dd61bf41d783a917ae34f4665828701ff4b0c57786e280b7002c56081a303fa1d8c3f887390d5207cc57c82330dca493c12d851520ce1c0c6598b210516004c1c9826d26fe1e7a004ce2f08b2169c7138a7b14ee38a434f86ef0fba016c715946b175a25844ba908d06860a9496b803f0996244c49783b507661d1c30780090c7e1b444738a6280b738bc7138e290fba1bbc22c875f0685010e499934f117213ec21f82db2619009e00084dd0f46016c07f811500861fc43b18ac103463d042368483004e3ef41418e551c6639641888d430d420ebc3f082b30dd62fec8d58c46856732c46828e4f0b4a112472042838016068c241848508da2b0432787631e820a0c71d8a851c7e34fc28286a1075e1f849a785ab1c621d745aa92a32356310c3a083ab01e20714981833885072b0432787630b4e0a0c73a8505068a18e4375891117f624f419642838b4e13340d18483090a2b0432787631e820a0c37580150dfa2fec18082b30a0a1a8431c91a7121e0b8460a82bb875e1f8449942b380162fec3278be5189e0e5c22e87a106a2072472f42838016068c24184850ec63d0456087f105762a846a587e11962397c2248b3b03921b9c95183ab0f42519c627870304a22f92013c7390d5207cc372924f004e1452021c00b022a010c5468e331cb20c44729869f0dde1f746038cb11c82393c3ae8b550cc216547d18e0d1709010e08a87a305960acc71d8e3f1c72141437787dd01ca3d0469f83af050616ac71887f302ba010c4108e3508da193c8d58c43075615dc4ad85a085071a84282893312ae24ec494871f248e3f5416d8c4304922992072c00b1c761a842828a7f150a2a0c24987470eca0a0c2dc85170992134449d893f1242249c4788fd50da21b4c11780e50b5616bc718800916aa239c05d839b09d2153c2ad852907da061c5c09289179a207c8e540e581ca34ca159c5a7056639d473886a1068a1bac1a787470d863d045fd8d4f18a60ebc9659246869f1a842828d330b72193c49d89ff1a9e0ebc1a5c7e512650d1635085a7099a28cc15d89230fb61fd441b83af1a9d0ace15986eb0dde39b428283450e8e2fec626845d26e10d1628284cd0b72)))) (q (q (ReplayFast.packedGroup 6 0x1f640c892291a8e396c3f08d248263117422d845f189633545c480858fb234c2013c001004e38f46e28d9f08b238dc71f86f9082a34fc0428e3b026251aa042ce371c7e1be422c84151a7e1e8c4af873b010a310ca17874701ca09248e38255199903960808929128a1aec16d869d0e61021621c8e3e80931084666402780021e8c0138049010a394472b8e591b92395437c84151a861164210895f175a3344080883b098e0394623837305c2486c18d90f90aee03fe04584fb05d503963cb842b17b90216024802700021e8c2d38245010a1bac19182ff14120694350845912be25844088101127a240445f80e51cee03fc6a7828704da314c1b982e115fe1c6c12486b704aa1d1c2e38cdd1b1250f2136c1a50f2e107c6b140ff88b20ebc237826d2356314c204826319b903960058459102222fc4af893d14121fc417f86a1002a1bac37c84151a9a0a1c2108d63076e1e5c1ff8c5108da0b84221871b030e1d1c07f8ba2810b1e8c00080270092091404280e51cea51ac1248dd5102222fc1368d4f238e4f1a136c3af08de48646b291ab05b6061c6298b910e86029419d40858002012407287a3004e09142d380851ba63744350895f12c225ec48082bb1a4e09f465a83a928e624cc61587df0e86371c12c874702ba372c15c8d091ae1096641d8cbd0f0103961ae874301c902160138049048a11640428e7328d610541248d4d238e05d2042c04908b21e8c0008027048a169c28e895f1072040446580850fea108412c874304da1d1c4fc882108da193c512923d0ab209f466c8a0b17fe2eb43a6871706e62da4147c31b09a60fa213ec3b70c3a09f2136c7a3285e2ffc6278c3528d5096622c842104da39ec3fa85a7076e09f430c860f04b2287472f426d8842257c41d8747285e1e041b4837504da33645fe8bfe84db257c41d87470f020da43ec83b704fa09b4a358c2104920b6c9b592290ce109b65f28797189d021622c895f0202105428e8d4b145e02145d6946b1a92134c12487f104da1d1c3a5874d08423254147874310462adc60a846d0c9e0dcc170831b161a0fa4512428f8b4e0a2e3ec922913ce266c42c426d92be20eca1787811aa23052122cdcd030710b47354145882a348a013c0010f46009c02481451cae39646e486f908b210546a182451ca61da414187ab0df2257c14189290f52060c35d86190492216468491c719a1091622c86f90fba09b412287470507349496b8e4f02ba0eb2136c7dd08b21be414b85bd25ad091620a87dd0d3e116437c895f052e1bcc8468929126a134c1ba83a90766406c0e086d2836b10546a641458f46000401380490e76051437582ff141232b415686a901661da4830828705b6069422c8811117e48646a686f91a9d06966e986f91ba905162d387a30002009c024873b028a1fd40d2895f102224a445f81b5048a39c435480b30ed21cc427d82db247a193c414846d087e1ec44d0826c848b169c3d182451ba6373c3b48273050509162d387a3048a09cc141908710b2108408b92c319b50a0e73d83b712b609f62d38859251a1b12139c00b0a261fd439d8643205e27e4410848d091e193c0ec923d09f6241429f424592be20ec3a387691cde50bc3c08c4d06ea2f8c3cb842119ad06d60248145034a2584480895f1252169c0638fd5098e09241228e771baa06d4136908d0fc639340ae8e6324de092408b887f19ba09540eb8c5304f2019c6fe80fd22cd09b61d491c719b906d64b0887b12be20ec3a3942f0f02314c1b483751bfa2b5c5f48b9101161e5c0c381b519b909164af8929018e134c7ea869f1072259c95985890b4e1f7491c83b307520e9430787f50e7609144ad825982ba2084667864f07de38445c14245801610ac30587dd12be24d43fa83e30e8e1b4c13983ff103e070455290870c8603ea0e0c95f10760db4a17827d110609620d2c45906ba3b646ea8797085e2f220a2c5a70e76051407288391022259c45f81a5038237543f085891005070690c82db082a330473841a59a9202cc3b484fb038248f20a2c5a70d3e02141d787e52472039622c845f1db20fbc5b640859a4e353c22c87dd1a4a4b5c6a2860b0c1e190c6b48d40809336bc2168d98804f39446d38dcd08b243ec6a380271cca1da4042800b0e7602cc28884fb0ed21aa439887f50b4e056491e885927aa06040c3864f022e131c5c488290c96123c83393bb039d009e6d384591cd239ac88787dd004e021496b40279cd61f746d384590e8e002669292d71e2a396c305860f0aee190c25e8e448003002c3d1800100121fa401381a5009238ac7118a7d1b3a387c71382cd0b4e039495d8e2881cb0a2c35087e926d22f5c37881450fca0a0c3a392bd272611b413640498012000401381a50f4601247198d9f1c6e38ec3508245136a27fc7a086eb0e02193c3a38e391a661eac07242458fd24da408acbd9082e34fa024c00b0012000401381a5270e1fa426e87a3048a01241528a8d0b52002c02482a51caa1a843f4936917ba2a3426687d51a864aec72981150de209dc06385a30b4a248c1478e41125e45fc3ae8b55198a02f438b824322dd0a9626687e926d203a45f282a51a9626d496884810dd6182c85f946704a2313a152c5a7022a4aec73642458fd239446d38e670b4e1414122864f26de1a8c0a28d331952) (q (ReplayFast.packedGroup 6 0x5bc4af897512c224a441d933512020a3c0c38c790c9e4e4c788874708da1e0422084430f621aec183805d18290a3e3ea816f12c224042d3805d0faa05bc41c88cb12be04042d3851d1a4e0a945178b59285e0dcc1ab83ef0e8e156439d92bd2726352c236864f05c22eb43a68b69051e289219dc5a70faa05bc7348dcd189650bc4ba896110721d1c95a890111964af49c9846d0c9e2da470881ff17124964325860b12b9071e1e587d502de0c143a19229038e395c6e482ad1c9e08244ba93350676350c2379219161a0b6c20883691a1a2f7219dc79725a22f74305837518e9071e3ea8743245234c40e38337971e360473041c78b4e1f54698816f12ea071c19b933506760d0e0c38c79067f5064634433b96da104459443378b4e1d0c3ea9229060a05bc4b081c71202017469382a51a8a2efc10483750a6231d2191cb89063b360472d416f88b20d7422f8d3116d9044e3ea8da71b4636b46cc85a7004e257c494816f195610745e382cd024e2d8c6988b1518521c1412a8112859b14c442c416f8faa009c41c88cb12c224042d382cd185250bc1b98747257a11b424e92590c1605bc2e242cd8faa009c02e8d23038e07c62088bc6838f098c280405da5a2517496140279346118c02e4009804e002471f8a8503220cfa0d7c8b71701021622e845b08be310c66680851701002601380010f46002400a8a09035e07c472c8daf059a353c73587a30dd6005417f8a09038e10346b141c780161fc40c881c71a9e05fc62983af08da0c745c881871ace193c41080590e8e39d43509082863b11b40c88d4f075e0fbc39d828ba35639d20f8c1af14120bfc00a86eb02b207c437c8e570516358c6db82cd8fe209f2145c00b0b4e1fc40c881c71a9a05fc628846d05162e3c0c38d6718d2193c45c805905761a84739428b88da06446a683af07de1cec8d58e7283e31fc40f88cd5081e351c13ec00b0b5107c600587f10322351c0bf83af08da071c6f088110e761da465686a9016622fc36f84ba835f06bc0f88dae835f0564098845d08b6117c37c8c511ac602148d941599b4e1be46d64009804e00043d18009035e056472c827d05150ace0058483090a07640058483090a11b410e8a1b0c9e198c584818102d90a2e66e828b081a353a145c00b155a326213ec1f11cee169c55687a30fb206446a783af0516314c1598e6312c2204403c8913117e39d439d83ef1722061c63c8c0f18d2193c13e8e4c85671e8c3ec8aad0322353c1458c53075e07c42d3864310321cec73a86a105c20acc23691151c9a0b9c3f38863106e2e44165c8f900390ace1d7843f15b622e43a3893302ba379a03cc6a1142646ac91c874700f10a2e0f887431a6248a45c88e63030e2894408864f0ca222fc6b98e4c84fb1fcc75041f188ba116c22f8c5319ba02145c8415980161e8c0008027001206bc13e815903e22a9466d840f193235320f8c95f107607c42408f410e8e20fa0f8c00b102222cc4af892903e2001414587e1081e349496b8cd30c16183c3218d01199d0a2e60a8c9504aa015436285c10b7d07c63a182830fc2103c69292d7141e334c305860f245207c46674283884e32520acc1af0fb2056472b8aa50b4e06446a683af050648a439d87431ce6314435082e1057622e4222843f030e11b44318b8e85071f846928e6082b3056454681911a861f841598c4705161cec72a82830e8e284a145ca8d0322350c3f087d905150ace3ec8743051748a46928e4e82b30acc0ac81e98fea09ea0acc00b056625ec2d3800503d21f8415d8d2525ae1a843058159102e1cec72f8d010dcd05663ec83ef245205620f4c2b31072259c60a828b0e76352ca3581e9142609246a487470fe2208c1ed846d074a46aa159c7d90e8634c4914815905161fd424092c3076e100464784a282b325ec2d383af0fc20aec8468d250d4239745c38e5f030e0562145c7d92452169c14589e704921b1213ec7a30002009c00481af08ba116c22f827d055b311c6688085170909f6005845f08b6117400085a704fa283c5ff8b410e86029469887b70396334c9f087a710061f840bf84811929072e00581ca84fb117c3ec827d0fea064413d8d31132d09f63ec85a708be11743d1827d054a1f841568c4f0d4225644b3831d10050ab63f0845f0e8634c49148b8d170e1a8430c895922690a9660a8d3116b109f63ec85a708be1cec1f7922916b22e1c3f086191006259c48689590d3e2e2c05988c100b106be6d18dad1b5e169c0d7895f125209f43d487e10fbe1aec6918da1049212048e39115195629b414ecd0910b109f60058a491a4a4b5c6d2860b0c1e190c6808da0835f368c2d381af00e1072e10e8a730176033c3328c86835f29240c88d230fc206bc6d5827d1852284c3a3829d039509f652481911a461f843ec8743245229b40e5cb251c1620f20d7ca490322348c3f087d90e760fbc9148b6314da369441e8803022e06bc4b39095124a0f84327824900b2044e80d8da88013009c00087a31ca2369c7358e690262169c54b8a9312be258441d890104fa399c00487a90fc21f7c6a38e4513fe3d04330864f0e8e396c512923d1e2a1e043aa86191ae21604284850706820b949ea803d0395002641c896700121d1c089427d8e7609b466a840f1a8e3d043a3876900121f74732426d9532) (ReplayFast.packedGroup 6 0xea412a932c849b002c58a86eb24b2182c3f487a30c96261c617817f0902169c12683af081a06345ff807919b106ae92c860b266606ac12c848113fe1a1c25142b39b0616fa12cc5a7031a09342068b41199e0a3ca0c9030849b305464a82550246357482a41ab8c862c5437585a7031a4a0c4318c2f09020acc6a58c15192a1a841ac418d88ba116c5ff41479ca233542d381471712061c92c860b20aa23e420692b51a8e34d431d414780162a643f4817f090206346a341318f46000400480e5014604743f4827b000a051c09841a783562d620a3c00b0fd209ec002817f08da2c5437592590c161f540a381a7188e350c1d7824d1caa1cec1f79229170a393c090820712be25d44b08ce112524cd443d87af0d7610fc18781b6849b1a84170843f15b622e43a489211ca63f4c046825117b9069e00581470fd209ec002817f08da2c5437592590c16169c12681a716b20ebc4af897519c209644949335022e1cec21f83dd07c20b6c3e382490e62406c3b48b8a852f24cc45c8c68851f061c00e886b18d109661d7832d166e01e45c6424d828e1fa413d800524b2182c095824d0c55012e17086c7087e131c45c804b11fa37e2126c5a719c24f542638117009504ae00587e902fe120c2428b152666076410e932502ae3e8c5648663133205b40958a74828f002c3f4827b000a05fc2418485162a1bac92c860b08ba378c6238c150c96169c6178c4f0d8e131c126862b0096045c0a3926d04920c1a025c00b07de192c0bf848507ba0f843e383bb077a417402580292536074c5a6853319d216da126c00b0c964ccc0ec821d049a3112098c00b0fd205fc23692590c1609ec72881311a8e0ebc0c68b89030e110499a82ca831b0ebc236864b185e378208ecda71b4630a42d3811d19560954233812324b22c5430586eb20aa23fc481892911662d1208ecda318524964305811d16c611ac0c6411d8c9630bc08e8daa849b35547d1411d8fd209ec6918c290dae36a40468417178d028e00580e500121fa400087a3023a028c1268a8d19a205fc2408af2849b169c3ea8d3102161d0c91481a7038f2d045c3861b02463382085c45b2275028e00587a300020024072811d0e861f549148d31060a1fa41e59259162a042c54682ad032205fc22f8d4308da25d41d79335087e0b6c8298b4d26ae002c546817f08da0c141e582ad08be06446a183af0f4625d499a843f05b6414c5a68e4f0c1618ac0518c1f0cce33a438685770ae9042e0d3810a8357117c1968e111a8a19446a041a7a4b2182c22f818d8b4e2eca085c7d51a62265c0c88b590146105c59440a38e86098c24a8dbb0146042a0c5c3231ca104763ea8d311b462d8c08e8cab08d2049c0e341898ca206249368ff511f2069c50a4189835615ec9fd411d801629243f4817f0906121458a86eb24b2182c3ea8743245236946d38d3116c6368c00e820711fe23ec41d891b0cf2193c9c987470f0209641b48dab094e2b4c3b581790e1a098c56b40e580121f54000851d0f4603947198d9f1c7a38dc6e28085023a33340c48b811a62310c12a841d12be2f64494901b162a1c1471c4189875229fc5418187187610744ba892117b24cd42208c1308da34fc7888ae30c9e38e47088297203600fc126897e823b37140008d9f010a38cc3d180e7188628fc6e28839285e232c3a392bd08da2da408e848d076e2c5492c8a85040a083c2148b811c6a2f641ed862515c636fc8968866823b3714089c4131a7d039e04287d50e8621c46988643170225d44b08e35030e4cd443d898b1aca045c9618d3e81cb002451f80090faa00043d1811302de047414780e71ca2395c6e48cd1188e0954a17895f28e61d1c72a873b01c9039e3ea816f01ce39a46e98c5119b609544af8929081210747ea8d4d17ce2b8c73740e78b4e0cec3ea816f0a3a20444598189031a039a0c4cc2b196a095409185be81cf039c5ff840d01ce258448085a706860cfa073c8391196257c08085a706e60d5ca178607010213ec2a687470aee4af49c9846d0c9e127451280e70312062c92c860b27aa131c26584d305d6022c18d831f05ba0b7c12a8a0b26010d0e2d385dd17fd0cfe4af89290faa3254152835704aa51cc27d8fd51a96352439d80b286771f540b78dcd189633541ab942f075225d427d8747266a4af42368de1069e297a147c7a3023a0a3c9eb8dc8851f1e8c08e828f1ba60b3620f8cda851f1f540b787a3023a34c42d3828f059a0cb60c3897518f24cd419f42cd96da10245a0428f8faa05bc2d3851d0f460a3c0c6c1870b4e257c4ba896118f220ec95a933510f6193c0c693931e221d1c2368f150f02303422183411416155c0909080851f1f54698830502de2d041528961120217720e3c5a7059904763ea816f038e0a3c7288e571b92311c08e8373076e0cb45c2942f0e8e4af4236820516190cb61f783db0e76092472a832d1fa50a3e3ea816f0b4e0cec1478dd318a20d0c6a683af08de138c739873b07de2e3c0c38d671aca193c45c8ad31cde1a7c1a54343a5a2182c2d3942d19c10a3e14785a70faa05bc4ba933506860a3c2d383450faa05bc4ba9335075e2cdc5b6942f06ae01e490c874709f62e341a7c2db0e761cca1a2c28f075e169c3ea816f07de1cec2098c2b00f23742183c8ff12523f4a147c5a70faa))) (q (ReplayFast.packedGroup 6 0xe4439f875f04e61e7c40c85930b1614b45a681610e5d03fe2d392f5060a1f640c8812301fe05140a3c97b1c2225a432792b31582352473686a1057505161528b8d075e1f8475640ff8e7e117c1528b8d0fc21a844ac89672566200c0318b8a8173109c5a540a397120c7473585a70e7e1e8c2c78643028a0eac4388e670ec633545638e6507524d5493640738002002400987a31b4636bc039813114d901de03b8d2280e736bc0398da51b4e028c67f807a8147002c0398da504b22d8c97a8469031232ac6d081230eba2d5405e9053013a0c0c11b81c480e736bc97a873f0c862ad44388cab04fa01ca009c00100121cfc3d180131c66367c71b8e3f1b8a02142108ccd07de2e0401c81db1c7100e64ba9335030e2b040d1864f08da34dc01c404b92f64b344b4864f25662b0471c4013801200040258013014602e44ad835d0f4603fc7288e591b92311c7278b851a1608244b38215259903fe1ae87a30b4e051c07f8dd518562db46858c7912ce193c0dd40ff83e6398c5c88b1703ae03fc66e41f38b4e0d744bd896112d2247c9598415051607cc165864f1666108407f8b4085972b041568c4d1cda1d1c2f941f392c2247c3af82ad0c9e2ccc91e8b8b09f607ca156cac110421fd46a4428b970e39749fe8c78828f0d746e68c4b1cb62e240c38d6f0c9e19445608e451cca1fcc41087470ebe46bc73340b98002002439f83ef028e0004004804b0146004c3d1895b017103ae8cc8e5a8173169c1ae873f01d602e46ea8dcb27aa25d44bd8961098e4ad44b4891f256634849fe8dce8173169c39f83ef06ba0ab466e8c531cc60ea49ea897512c202e426392b5123e1fd4690864f104220943af846d05150ab62d393d512ea25ec4b084c7256a25a448f92b3084204ae39f83ef19a6335c9fe8d2081d71cfc1f78b9a8147004c02580090002028c0958ed9028e256c3d180ea84e7002c8c6875f0e7e1edc3dc89b30ee2208451c85550f3e07f41af938084b334c43db89b31bfa26dc11b825906060d841af882284b3002c69889b31a5226dc3dc87b70e7e1d7c3b8855505e21e7c613882081d7169c12c864b01d64cc45be42598b4e096466e93d512ea216426392b5022e09340eb42598b4e096465a93d512ea216426392b5022e049c1268b6c84b3169c9ea897510b2131c95a8117049a1084075424d814a019c0e984fb16e504ae05183050f460f2c3ec816f025639646e48e4f055a1864104897b259a25a410ac64f25662b04729412b8f46256c07fc5a70fb205bc39f83ef025637545c88e63030e26bc9ea8975102215dc26392b510fa18fc07f828082571f640b7873f07de04ac5b68187144a071e4bd864f12d206ee56092b31b9d04ae2d3873f07de4f5442c897b12c2131c08b8969123e4acc20a812b0aee06ec63c89af0c9e2b0472e41bb970e2e2c9fe86768257204443e8975256a1cfc1f7812b030e31e431f864f09f62b041758d6b1cb904ae9618b58824737cc3ec873f0ebe029c091879f0a7214b419e81f304c61c3a091c00b07260e343878ac1034607cc57c856b19f9029e3af873f032e14b43cd40a39ca239ac6e68e5b03ba1cfc1f78d811711004e025800900021e8c05181ab035e2e6c009812b028d004e1ae86430b1e1cfc091894f0c161a4c34d81bb01da2d7c00980a68257190c2c7812b06ba002c2d390350b1e1cfc8ac84c713722e5427d923d0c9e4e6c50d821519d618b20d7c7d9129d004e00992728357002c81a86430b1e1cfc3af851302ba1e6c3cf81ab0cca198c27883870e1e2a743548b2083571d7c34b93a910421fd427340a38002190c004858f00961e8c6f98ed90146039409881238246051e72c83171b9105162c7873f0ebe1e7c4d9894e8263190c2c7812b8c1612f417341238b4e03ac5be8187024e49b447c8903256a21f431d90810c9e17d2075c5a719ba2d046418e1112ce193c9598ac119ad03962c7873f1a6202944a089b3239a454c07540a3801200043218df31735012e00080090e7e1e8c6d38daf1b32012c6148463014629b46d2842119560fbc07240a39b4e1e8c0008009009630a46d185a70b1e190c051812b0842048c655412b8c16183c25e8da08247368c2318bc512ce169c39f841522b24acc69184c71b5214fc5608b0124e5028e2318da3001200043d1875f04e60512025c0a314da3694025873f0fb20fbc01380e596c6082403dc97b259a25a432792b300f5028e3218df300971084655400980021e8c00480e50096367c0058085150a38cc3f4819102fe34fc23683af0146310c4ba91ab266a38ec634811d030e2e02051c00b150a1fa40bf846d032234fc04287d51a6206ba025c0e500120004051804b1cd104763258c2e8097395c6d6811d18a211743f4804b19b60ea40918255100e0f5c37588ab116222d499a89010d3a1a8434f8f731ce639bc725873b0ed21b7a025c00b1b5a395c08e8c5108ba169c55287e904f6496458a817f1a9a182c375846d075e0a3c5c7864b025630bc315804b1ce504763ea87431a6248a419b40a381461e8c000800901ca0474098818d028e06ac6688c470752048c12a83d7115e24a4080901b1ca602345ee8b751ec20dc472a869d05b61cec65f41ab8f46000400480e5014604740988147031a169c92c860b035609340e38d81003a04846698c491206) (q (ReplayFast.packedGroup 6 0x1282095c00b0fd24da439f8bb714de04ac6688d4308162f72095d447029e05840c585a7025604a42058cd683171fa49b4840d17690586a23816116b1053e3ea894e8257102c5a0411b8fd24da466a842317c1039e3f487d50e7e0fbc4a7818b01ce120485f827a81cf002c58a87010fd24da42ce817f08da121424180e71a86105c5ee40e7962a1c043ea894f0e7e0fbc0f985a7162a1bac3ea894f0e7e0fbc3f493690d3e046c095814f030e039c0b0416f981e51bc77b414f8e7e0fbc20b8b588257002c39f83ef08be378c5ac8479075e1f9494081791f8e09240e2411b96522efc22f818701cf0ebc3f28296810b002400980270fd24da45e38a490322105c69140278026000400487a3004e38cc6cf8e371b8a046c005873f150a29bc71c8085271e2f640738d171885046e66684091a7e4e7420e8bd8804f004c004811b0256009c0a7816f273a085412ccdc9046f334420e8bdc842b08549ce82371b0203fe07f8cd2846f4e740ddcb41083a2ca20b7c00900021cfc009811b0256009c0a78ed9018230043f487a30b4e05bc6e68cb51b9e349c6e58b6d024e0ea434f87e5030e26ec2209419158905be2d387a3271205bc0c381bb028a102466b41458d3e05120ddcc95100e10743838bbe82df2d042048b58829f366465584091a464e7409cc41d178d009e08d812b00261f5400080090e7e1e8c9c7802702de06ec968860b027239446e48b851c9e2f74104814f188e0dbc63a414f80162a344da87010dd60edc968938f0fd24b0c8e3804f04920984a35814f1ca904e63ea816f0f460c8c09c82159b9636045b64139936a1c0409c81f39cba36045c5413983e6061c2d389b50dd6017496191c711fe23e44818117049224a495a887d1fa618ec4c581391cbd07ce9c78b2903e6345c59b41f38016265c4da87010dd60edc968938f0fd24b0c8e3804f04920984a358b8d029f1d7c289877100520a340a7862a83774e3c06081bb022304446e441bb8b4e0c8c0dd8dcf1a4e2f245b681298d3e0ebc3f282770de22b14a298128837706ec0ed40c1801629bc0d180c12345076e6a4841117c506ee2d3869f0262061c0a281619b0235120a2c3af0fca487c6b24131965210445ac402780164e3c3ea873f1492369c6d18d991b4a2d8c5e38a6f0b4e009c6d486f10262348c968860b00ba471c47d8249123651ac5998dab0273193c6be4131a71e07c2095c0130faa00044a78008824b002c81a858f0e7e19941c1879f0ebe289c32d411b80260004a23800881ff10745ef4071883a2f82025c4131929004e005800100121cfc3d18013009601c47198d9f150a38dc71f8c43010a03fc71a89611226046c5c08c0f1c621d745aa859307361e7c3a3875f0be638ea08dc00b150a192c1f78819199a1edc20785a91a7d03fe39f864310e2029e2138ccc80e3004c000800900e2256c005860b0c8640d468082e680e3012c009800100121cfc3d180710256378c0538a8d1ca239644bd89692566394c3b182230e063d045ee84191a85029e09581390f4600040048013009601c405381610f4600040048013009601c40958139014e169c6f1808701fe05142d38de3075e1f8496b923727a903fe6f18b37168204c45c340a7814e03fc5c840a783d2378c08d81250e7e21c42d381450fc2029a0a3c7c30f8e0eec3b8922b1471029e2d3814725ae1bac0534145978a06ec63c89670ebe193c95982ac824b169c6f18997032225ec9ea8b5912d20aec3f086b51005046e6f18b891cb62a640c88d470fc20ebc54b8a930b4e1cfc28e826d162e4f5491c86eb024a046c25786a50446399209cc7a300020024009804b00e204ac6f1873f0b1e190c43881451ca239646238b8519a2095409383a90b0e16fc26388b1005621ec480808b036e04e40ff8e410cc22caa0a2c0130002002439f864310e204ac3d1804b00e205140b0ce6b18a633740eb825505650516009800100121e8c0258071025605840a2840f182a028c5ac41618e7e190c438858f1682051464a8de310ee0a3c0ff846d0d3644543164145801640d44ff89e11e8104ae3d180010012004c02580710e7e0fbc0c680730256393c7288c4702623342095c0010012004c039873f00961e8c03883ef031a04ac7358c531cc63374098c2550e2904ae39f83ef031a04c42d380730e7e25844bd93d51226247c4b484c7256604ac20781451a42193c56089ff1a91051672e8d071a8901ce81a807282631cfc1f78cd50b4e415a038ca491b4e368c6d78c2900e22d8c23580a319561f640c8894f1b4a01ec0ff884d1bb9028e23585a7266101c639f83ef00e101ce005873f0c9620643db858f11d608747d1866525464a9440f879e8097004c00480010f4604c40398d9f1c6e38fc04280a31c6a33fc02540a39c6e051471d8e3f02620e4439f858f0756115c3a387630dd638e45fe8c2c80e700040048013026209641c8873f0f4601cc0518e511cb22e1422f81611c9e25844bd891f12d24acc72987631582502c3cf41619cb24bd439f8643156a21c4668827d140104c6098895a8147028c5c8818702c23374093926d11f24cd485f846d181905863ec894f01ff360473140a38146169c3d180ff021605842d381450377051c69a8e1082c32d046f58481197621640d18b2d0dea2e2a051c0a3026203aa0a2c00b25ea) (ReplayFast.packedGroup 6 0x56e0da802702b504ae05280010cc2490c76a8e6a814b00043d1812b014a2bf40ce821104e637545c88e631cb211946418209123630fa139c21106ee0ee41ca897b04e611946e581891b9109ce1dc839512f60e4c48787df0b4a2e3c5c38b8504e64d740c0886e833b2bf47358dcd1c8a396c5c48b9b1ca208241dc8c3f072a2472052c12b014a00043d18643033a0c0c7268e4b1b8e2e0c71083711b661be423284cd057e33e47234303814a190c000812b033a1e8c2d2830706da39dc6ea81ed1722119461d8ded11fa39c42e382bf19ed06763d18e6b1b9a39145c48b9b08ca0ee41ca897a82570294325864506a502963d1830315fa02940ce812b0423393472582111b8d04ae18180a515fa00043d185a5025637545c8846510b2045c0eb88f319b904ae3d18001014a067409583770fb20ee41ca897b24ba0e4a139c6f91006259c7778dd118762e32136c3b9286904ae18180a50c522bf400087a3002604ac0c583071c9608465c1846503e504ae7348dcd1cb62e24713820908ca2552052c30315fa00043d1812b06a628a40528e4d1c96371c0f9846107de333a052c5a506060d4c0008a2902562bf43d180a51cee3754731816182c20fbc66e416188c220448ac88591142131c08b827318a609541b9840906321b6c6a740a58b4a28a43ef826d0772084400d80a502c21be440189670f4e3bbc72f426d998e1be40f9880306fa32d46e5826d06ad0df6210904f04da334a108c3b9072a25ec1088dd308c6314417b856903690d4e095862915fa004c216818a8027165c26e8e771c5e07b40098e6284231f7c2d286f9042220f2095c00115fa1e8c7358dcd1c8a396c0958e27145239ac0958e270b4a1f7c2108cd507720e544bd8463189602943d3880317420bfa095ce69084233541dc8395123a04aa181c0010f4606741a98303071a0df47268e4b1b8e2e0c72486f908ca51ac9918db286fb16941c683a306ee375473a8b9119ba1a8461d8c3306f90e8e3ec83b924ba0e4c4bd88391022232c45083951cee37545c88c53040a356a1cac5a50c1e50ca1c9c99f16da11ac615438d8e7620643ec8db30fb20ddc6ea8cdd08120df66428d4e86ef1f7c30783771ba62db465a846903e50dde2108d631682119496b430386a606743d1830306da0dc67268e4b1b8e2e0c7108e4908ca13342ae436d80021e8c15583078c1e0c1c1dc836c85571e8c72c8e771baa38bc0f68e751722141423282ab17590db62d287df286625ec1ac8009034a11948d943599b8630ec5bf430386b20c0c6d9435986a6067400087a30fb20afc40c873d06e20db46e38e21099a0d621b6c5a50c1e0db21b8ca090f4637540f68e71133e33e21b6c36d1c5e38b46e1899f03e50db62669159133e251c0138dd486a7002c0ce800106a60d7c3de87b715c2064c23e81d906d718b41b4c00b0e390d7e92e8c3d00350d4e0ce83531c8239347258dc71c421be4266835f1c9233c41acc7d906b220621afc4cd0b4e0b9c36343599c9a392c37c80010f460afc39e8e4706b231121a9c19d06a60b9c183c9c10b4a13348ac83071baa118466e4307804e331a181c19d00020c0c3f88769182e208c24383070c1e2352183c5a5138213348ac93ef209e009c6e9430389ba06743d18a090e120c0c79788190e7a0a641ab896124f2240412a830686af11849be435380161694000819d0fb20ee44bc881903260d5c3a283530fe22cec23e85fd01a6271404c811703a218b41738181131e171432788f9256a18ec72b8e59004e388a1a9c5a509ba282438483531c5e38ac714860f1dde4ee21a9c2e706a50d5e000873d06ae0afe1dc87d90fe22cec3b486a9160a32b43748711057e20ca1abc4dd0f46282438483570c1e37540f68c531ce20d662318cf886af0d4c7178dc318821f7ca184353899a18b48fb419d9cd63734722860f0b4a00043d1819d1c4e0d462108cd50fb20ee492e943327e2312a0cec0010c1e169473487a3084233543ec83b9103250cc487893b12f6118c625873d1cce39446488505244e193c4e481811cca115455b82db03390d3e6a3840b19a90d2e30685a510b2045c5f28be316521a843f1812724722c545da83a50dd60f7c1a2c24928d50d0e3789464867f2c54383947a867725ec19bc92111fa0c3c77b8aeb018d0cb662090b118890c8e6e2831f885a38fa18ec4cd13d62ccc5bf431b88b2117c5b6431792f6456447e85a5190238bc726945f1cc50c3e7148e5d28be391a183cc531882293c622430383da133457884211b850b7e3ec8fa6811b02345ef42dd84a20dc20f2c1e508850b2e34f87e3074d0ace20f8b40855b107c6674297a18a47bc8fa91e5223a2762147c41f19990a2e00580cf18e22dea13dca3f022909e62098d4684e7401413c81ff276d09b605287a6842b0da45d241f38df21b1496b82490f561f843ef88591a82045c684887f199d07164bd92d712421ea43f08fe91a79009e37c84cd004e00220c5cdc31baa0ae40d280851b9505862168dd2829f01646e7412b841e0c3208dc74324fd045626689511236252c7d994530efd042637d946481cf1d1c0849392810b133465880278f521eac34c86b8802715f48f74009a79e44d2000c00900261fa40139369029e045404280010012004c013814f0f46039c095811a829f26d42408f410f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x29402a8b77059a1fa408a8c5108c605864b0890110c10456716803502c1015600487d50002019c41580a50f4605d40d6904f12f6204449088a104be09cc51f84cd00aa045430d8c4884e7334c9d6944917fd097e6658c4104aa10244a286db1a7906b60ba80090faa0004033882b014a06b4126c41f199506b6000825f035a107c07541ad85ee06b42b4824c84bf13343768ded022a11849f0424d9a92103466b4211883a2f5a08ac4cd022a06767278cd308c24f520bac0090faa0004033882b014a165c26e87a3077205d40208b190316065492c860b19e613340ce84630c0e4f542be8e4e833b31245f68114832b002c4bc883304be23ca0c5c6af288905d61dc87d510562e8401a938719e6133407d857d23d205d437d861b022905d69c88be481f7397c0748e4e806b20044bc83b90fd21f5439e82f710de06540b480350e6902963ea8001105639a472d8e27290215f41dc9449011f023c62540678002002405280670faa19141af890901f61d140da813f8826353207dc7d50c8a0d7c0ba8e2c80cf002403380010faa1914052835f266624243d1818b01f606d409f819c836b121c2b487252579067671093a3199504fe4b089010a62067207dc9611202244c3ea864506be4ccc09f80fb0c9e04242d281b5090e20b42b492bd03020b6c3a3863b184239520dac2a1099a381207dc00b0fd24e4c92180fb0c160a840cec4cd16860f3c0da418b80ce00043ea8645014a0d7c48487e90f460ee44bc8beb03161d140ce8211090e4b444168bcf08010846005800117d625e43ea864506be4ccc3f487a312c224040ce864f0cc617f443084cd0622388428c8d3c836b38146a0419d80164e4c3a3876b147e47645bd418b8016230c00083b903262fac4bc87d50c8a0d7c99987a312c224040c58663021217f406989c5022e49a20c5c00b00020ee45d088c312f21f54322835f26661fa49c980fb0212182c2d2915908522baa033c0010faa1914052835f08c6019c7168c5102eb230c0b0ce7301d2395a033c46100021f5432280a506be019c665904f118603ae66c80e919a1019e00093330fd20ee4033800108c60a24000933307721f5432280a506be230c5d0841301d504267108e4901d23902075cd411a7a352c5df85a50c220422052c0012666029472280eb27463352075c0010fd20ee420980671a8d0296230846319aa312c1dc808f974251ea033c487105a2afc200402580162a64322864f0cc639442fe8518801300043d1800901d6023c6e98dd5034a0ae46e580250d8a349412487ab10660a7465a40258012023c6e5806716da0ae407581a5072611a465a80251a4e1e5c3888631044a081c8a440258002023c0338b6d08d232d40758009057206946ea80a50fc2200c4b38925121a00946e88107a6463f4a012cb6d08d232d41dc83930fe60bdc4378dc9209a269c0c085a70c76217c0cc864f004a208402c8ce4811f03ac08380670012029400087a3011e39dc731895b1722119464188cb187623f440882090fe626bc966864f029e058466e81d724da39620b0c8a1041211941dc8d5b18a61d0c95782f705b6308473a414f8e8e1dec414846d0939023e0338001029e2e3c23284151a9a20b40c08121011d053e07580090002053c4ad86c5049220cc73d414f81d61be40048067072611842328b41170e186420a8b590f2e1c4431882251abe4522075cdcd1cd6019c5c480091cb6108466a8465041203ac73480010f4626bc9668c83102215dc32788cb114210546ad8d4718961e5c38882ff0c6208947484107831600260058067014a1fcc000866102ba490c0048643020e37346ea8a5b034a349c07d87e10c164b5c2078393030a32d2083c0090c860004052866124860574033812b020e1d1c00092430f4637040da86430df250bc2108415192a061460a412b87261184232874310e22d02004c0a500021984921812b1b9a37540d28dc31a4e1f8430e80088257019c052815d085a39dc73581ed17220aac23287691bda39c2033c0670c9619140c540678256029400087a3033a28a410881611ba637540d282b91b9637242d38067196a0a741ab814f1ba20f441e98fd321ee35c20a7c2f70ad22812033c0010fe6019c1dc87d9029e1f743f08dcf1a4e1da43548487101e17e48b9414f877237242d38803107a50cc4b38117121e247449289511286131c1248d212036193c0a74161842204ac000819d145205d473b8e6312b6000472c85a70f4605820bac12b12b608440958001033a28a4052824d07de05d2033c0670035093600086f9049a1b1496b842104921f744198cd7210a1fe459f424d80021fcc126801b1cf6019e3ec83b91002404c03384ff0a910936230824d209e0bdc2b49084849b28a41f74211825600040ce8a291cd639a46e680eb1ca208442d38e5b000228a43d1896112f64f5442c8913123e25a426381171a4242bc20a824d0c9e39946a380410ed2203a108c46107de33520cec12b031709140c5842d12b618c4009415b885a3732095c00b0002029488a848b09121984921815d0256056c1af8c5903b22dec2b6876b1282006a0adc00b02560004052866102ba1fcc3d18a991cd6373472880fb0b4e182c1a8412b814a0004330924302560674305815b020e37520adc15b1ba6009c6e1419d82ba198425e8567131d) (q (ReplayFast.packedGroup 6 0x158c25d89fb23de47ac88e8e4f0a0a312408c8e5e8037006c999802480572f242058cb4804b002c0128dc70b4a296c6e6801b0faa0024000850f01922db409085c511fe24a4015873f0c8606bc92e80cb14de30ac3278dcf20623bdc693939d179100ae01280010012373400d87d50a1e03245b681211b8e16942e288ff1252370c266938f1792381c95d8dce804b006c999801b0fd21f540048001032a1cfc2c78025077e121c95e877107ee25cc25b8904804b0004004801b01460654065864f0faa190c92e8025027a049404780670fd24afc30585e70d0e0ab409085a50b8a240c43e802b04de0814818903904aa3252065c00b0b1e1cfc3f488eb04764e4c0658f108057163c015808b040a06da0cac0a3024a0004004801b00ce09342668121004a023c3f492bf0c162c9a092c0a30002002400d80250565028e03380010012006c01293330145041e72980e91cd902965bf80a51709028e0d7938f2576028c7238b831c422f6c34f86f10242133435c892b1202171c2d38e4081474aec0d7938f020e04943278c85014640c469e40a3899a40c47028d4901462efa092c5a5271e0ee49c992430e8e1d7c0928bd71c5234f471586110d3e1bc477789311989049623284cd0242081470288ff120624a449e887d0362060422a82db1d4a39b47038be4820f2dfc59482b1171613345a180a3a1ee381a033c009067e006a012c7e90faa00949a680c8804b520400593331c8a2a643ea8b990fd208ec08a8247004a25946a3401b801200043d180671b9a375400d8b6d020e06bc65a8589081e349c3fa924311d6372409280a31855032e595848b0ebe05e4065926a820f370c266861d0242172447f8929020e371c2248dcf0dde031a083cc071b9e2b040d1864f090e40c4693401b94b6006c02a8cb51b92169c6e18dd5020e187482a8dcf11fe1a7c3778e0082eb490c636413f811e20e44b38421199e2cfc30792b3210a1fe466b412b9cb225e45b281191cea28cc37582231bc904663af82f7148a044e086882081cb0ee441c897b12ce0e5495984151c8e0f9c6a040c98c8a2e647d380c880cf019c9e3401b8016253c07287bd0f6e1ee400d8193047623ac3b88a3901a6112c94f4107801619143f88ac1089208ec33281c906d5019e00480010fb2253c0c1805500ce1e8c4b08901085a07b45c881210b8e169c72c406788ca10b45c84055801625e41dc87d90c8a2e640c982df0192182c1739169043633aa010d2431b81002600087a3001238f46e2802100ce2e046e28055051d019e71e8e3700021e8c18f8e350faa20ac70f857d041e019c5ec8107199a118451f813e820f1f541dc8ba1032a4964020818b0c55019e2be83750df61e144a9891f0a620c32010c0091b8a00043d1802117020a3c71e80558772081423288391022232c4508d5b00aa310a010c0091b8a008414780010c8a38dc3ea835f1212019c3a281b50225019e1dc805597420c4a010c323001300040108dcd00aa372c0048b6d0c36081c0338cb508d210342a08d270c9e490a033cb6d0c36019c1c98bb30b4e3722033c61b077204845d08bc91b9249bc47d891b25ba193c9218b068013008402a8dd31b9a00240008dcb0faa20ac6e1861b04f501560108dd31b9a00240008055196a041c02a8cb516da11a43d18eff00cd041e4848107036a103469341078faa19141af8dc31ba203a46e440559b9a296c3ea8001147e01545b68121025613346e186432452046439d8dc71ba249a447f8929020d04ae03388ff12524c8c35f406796da048493493331b8d015600081151b9a28fc3ea8645266624241af8dc70a1e13746e185a5099a2d0ca3288ff1ba224a446181b51bde1afc61582f902ae373c12890c90e0a2f22010c0550042019c095416192c22404966926d0c9e490c6a1413f92ee514c78a412b811e0acc3d1896112020484095841f24de3342095c41f19a5008602a806700422e3c730861b08ca2ecc2d38e56804300043d1812b0042119440888a11072232c1028d5b051100861dc8ba1040a04840108181105a2c1c2098bbe8257015403380010f46357c095839322ee2cda095c3b9174210a459441158772122c1bc8f1080cf0154004800100ce0b345c78e69154a1fa43ea8121022a190c91481190e76392c73992690d4223fc49e8b39027d04565c78e691c5a04549998e4a822b08141dc89ab18a22e845f7406780aa00243d180672666023c4b08901022a048493482ac822b2e0c9d18b40811f118487440678012015403387d500021e8c4bc808f0c864974914873b0256045408cc00b0fd2198431282c4822b258448087e910c2132c2698811114220e446589611202046451f8114823308140908d5b24d2311208ac811114220e44658961120226544c88b37171a2e0c3038d5b285e51ac93485530402082c3a6824b02324c02047c00900aa1e8c0478b7f06b2048447e926926663882047c0550012000403387e90f461334047839302c1023e004805500ce133400087e90f46023c61d88fd10c1023e004800107722e8459486fb2666023a052c0e91719023e2668b8305621694702946511fe2e344948d950d3a3fa2033cb8900ce335423280010812351c243911527463912033c0010f4608141dc84651906204446588a11ab6023a02ac0090faa00043d180671056) (ReplayFast.packedGroup 6 0x315a114cb8b1dee2cda051cec717b9017600087d50fd204544bc823b01a60274415873f04be4e3c1dc87a31cb62f845c48e651ca2312c10485a706de028c73388df0d4624041f2805d1a8d028e10487e90ebe028c9c98d75119d02762c9873f12f20ee40ca809d0f3e0cf424b83f704ce404c1754125845219aa083c01b001200849c787d5000200d441581151bee121c03389790e7e097c3f4823b0f46041c1c982290cd64e4c3af81151bee121c9c783b912f6248447e80a5048e315c77b84110249091e1a58bda845302fc1ce8246820f4e3c3ea8001105604546fb848700ce25e439f825f01ca04c4232800107721fa43ea87a3190625ec408891b124223f405289af255e2ccc2bb864f106623cc9c9832715da0fdc17540a597be397472786f10ef23f52033c2b517c100d600d8009004200043ea87a300ce0cfc01a80990726039c05240fb964e08a435e40a59072246c32680a501f649fc15e8b3281cf19347d340998c9a343a01ac75d271e00d4020875f27260bec0864035822a25e43f4823b01a603549c783b90eea1d0401a81950132097c19e833904920b6c07d80e714f629dc5eb8e291c56388c378820f0d3e169c7ea8eef1246246c49b8ce30cfe1c6c32986550ea6215a073c4cd020e1a7c35e8923125624dc480891f14f23954073871a81f703ec71242bd962a193c3c39392856b10446a34067803600843f4800900021e8c15a8067057a25ec49088fd100e20cc43086eb0e0209242668fd51c510af69c78979072611943a080e517062dfc594825f171a16941a18b8a80cf13740008115271e019c3158157101a201437582c5057a118c3d1833a857b31146208c15099a0af2162c7e904764e3c4028291101a1bac08a8157006a04242d282c506062f5c9708e288607203437584cd28ca041c8c0827717c90b1669e94651a950afe72189eb1a8a0af60a590c4856b006c0108009271e2f847228001022a1fa411d80670c56055c6a3814b100a399414890aa8043006c4ad80208017002c6bc42b180161e62156c00b16b90aae0058c1c854f002c5ab42a580162d6a0bfc00b02fd0a7600583f2851f002c1c3427b80162dea139c00b0d5509be00587f684bf002c537424d80162d52123c00b1385086e0058cde8417002c643420180161d820eec00b178107660058b4c83af002c32d41c9801628b20e2c00b078506f600581d88363002c1e041ad801627d20cec00b220d0656005838282f3002c0bc4175801617f20b6c00b02d902d600580b4827f002c9d3412b80164a8a069c00b01a500a60058028804b002c90e40218042009400d800900021e8c0958e6319ba118409f81951722075c0b0c20908c210240b0412b80420004004802500361e8c09581dd02ea0656005873f0fe608ec3ae882b0c961ef43dc8ae10326034c2c9809b172a151425a851b09c21dc451c844b00a104ae00087a3025607720bac08f023104ae089812b12f625a420a92b3024a193c3c48487105a068c0c08a251ca504ae230904f141e332c3a080850dd61bbc63f411393d60672065c75f05ee044a010c01b12b60082051c00b0e7e08ec3af877108da122c883849d0b260e62010c0a30fb2000400d882b0f4600845c88e5908ca169c13640218002002400d80250fb2028c41580210f46032c1c9811992f620e44b4891b082a4acc092864f02322ccc5ac83e7171504666a283e71cb9032e00087d9105600844bc87a3060a032c232883900161cfc3f9823b0eba246c4b384152566049432786691666034c1c18e5d0b261d8c3cf40cb8fb220ac20a8c85054900867358e5b17123944010864f1ade06044168dc08147006c4ad801b004a002400087a30146032c08c839312f620e44ba896911fa246c49b812b027f07b49ea8e5882571f643f992b3082a0494327831d0c9a4f542e18fa71caa350c3d78b38824b2b049218d48823319346f940cb80021e8c7358e5b1712119410484250041028e00080090306028c0f68e5927aa29e423188ff11f2314c49492b50e8204aa051c00b0306006c0008979004a00243d1806d0082375c3af87390f3a1bac0e2846318820214624406d8016002400083b903261d744bc83830e821fcc11d80d301320cf41318df30c620a9c243882d037a0ad2012c01b001200043d180250306028c6d98afd019604fc7318b9119ba075c7e4817511f6193c03640e58ebe11cc17b87c70f7e4c3422a8a611041032e41587bd0326019c46a84212109028e0c18009004a1cfc00d8afd00021e8c1f780a31c9a2e0c23280e481470094004873f00360fbc57e87a30146398c5c88e590412119487240a380362bf40008009004a16940c187a30fbe039439f83ef07720e4c232812316ca2e3459486fd28e23f0a031c209187d009600d8afd00121e8c0c1802500c6388466784cd08c20c5a031c5a500c60af4717406395fa2e7c230904f19ba334c50782990e82018c04240258306006c26e862915fa00240008025044a028c7218b711c42133489b40a38b4a028c2168e2e814708942669159226e11946af40258772064c0338025085a3932033c7f5090e490c5a78822804b0ee40c98157004a38bc7128d3d072a083c0a5891d187e0c4486240258b4a13345a19159218a23e447d8463256a246c012864f085a338c7314025958247d42f191e509ee))) (q (ReplayFast.packedGroup 6 0x3ba2009c0010012004c02a802708fe42a465c8ee9250204aa02ac0010012015400940218736008202ac47f215232e4774839b0712085c0eb81c301a501260cc8fb514ba250a013c47f034642a4179802707360e441cb804500821c3c3b8819727521f0c530928e804f11fc8548bbb004e01163ae824c804f11fc85484a51776084c0eb801d008a209c3df85650aaa2dba010c12b03ae070a009c00100120084009808515f9007623f8d8d18bd004e0008009010a000400480210026009c024801d1c9a2e4466e85a508d22eca00ec01d0092000400480210026009c23f90a919723ba40bf821b24a2015402e4049804200040048013004e18c423f90a903222cc47468035155e1c4417f823d21c2478c8ca83f11a9e2d646a08121174d009e23f882b14521f643de87b7089e064c62f8823056208645dd80fd01362e545858aa2802700040048085004218c4009800900020074013804900de1fd41554087829634f2042c7f30555009e73080271c4901be02a8085044d01566dc8d62809300843188013003a1374000800908fe42a40c88b311d1a2afc01a82bf0e220bfc11e91e3010a43840249194803b0004004847f2152064400e40218002002439582e700420004004872b05e6015438882ff00b901b623493cc80bb18b409e806d024241d202ac0550012000402e800100120154179864300421cac23f90a90c5a04f403681211e1e48a439d8df5010e41d45048add172e199403781bd043e1a6a043c70924a22b7441186651fca06641e38ca280db2e442138b4080bb190c23f90a9156a49741c58c5f0f7a1294331866508fa087c069405580aa008400080090e56017438882ff05e61374316813d23ee41d4266809715e10176000800900aa1374010872b08fe42a4179817f190a0bb43f892510bce18b4504829923ee119c12a81ed0d8a2dda02ac021010e39aa010c00100121cac23f90a90f461f640c88b311d1a18b41738aaf003a008402a86432452497439d8c67006a1c4417f919523c643841f88d4d1a9e2d6460a846b03e5015600480010e5611fc85481910c5a0b9c7468aaf003a2cc426e80350e220bfc11e91f7232a478c87084cd00930fc469e403588fe3a3459883b919723ba45d083850281008610e864518ba19f434d8355027d00760cf8e6a8013007430592590011006e962864506d100263d180010012006c71b801d12b6371471f80491b8a0ee40d78e1f00aa2e042328961122638cc01082f51c75008628290f9134a0b6c3a3845502ba060442e8e30803b006c6e2801d00124e3c189401d8036371471f804900420004004801b1c6e371471f87a30fb200744158b8108ca046200ec01b004238d400080091c6e371471f801d12ce24343d18e1f107211942318b81188601b40728e311c764c8471940218002002400d8e371b8a38fc00e89670f4600846668461107100866e2801d12ce1f6406488971701007620a92b31a7e0f9c71c401b804214c401087e90faa006c00e8a5b1b9a0024000805d196a00d46e1873f1056097c5b68dcf08d24e3c5e482530de251ac6e88771090e102c6934035899a00d45b6812708d22c9a01ac035271e2f2202ec0210036007452d8dcd001200043d183b9271e2f2402e873f04be373c6e486f10b4e023c04e8dd10132345c615409da8d64a3442c40998e7e04549c783b90fd208ec3ea80710ee21d7404e819c811f007402e8009004200046e4801b1b9a4e3c5e4803516da04543f4823b0faa372c52d87a3072606246e3875d013a034a02ec0010012006c00e8dcd00424e3c5e480350f46370c266805d072630ac5cf897b164e094449089f280bb0074000800900363734010938f1792026401ac7d51056370c2668dc901d229e46e888ff131a03ac49486eb133a30aa010d3c7003a006c15c8dd51b9a002400087a30fb20ee40108dc3105637242d3803517921bf402e89671dde374409183931789017695984191b9e0f9c69340358b4e2d941c9826c8043372c52d8085099a1bac3778dcf04461ce43a08dd100820e4c350897b124203ea00ec0210a62017401a8021003600043d187d51056023c4bd88fd0146007405282b2803b334400e8b40814b049c0b04063999e33440318b408147334c7278cfb24d901c63f4823b0ebe463407287712726122c092405d803600d40108009014601c4052805d0faa039a052c08f0f46396c7138cd51712082404c8309189501c63ae80010fd208ec3ea87a300e2029402e875f0e7246344c6877127261bac245864f021a034c089897b259a4b4c223844b124223f40ff857703161e7c46480ef0e5e073434e81170d7249b4188405d883e0172052c461209e03ac02e407199aa029403840eb8ebe0bdc0869392814b4e7465340a3803600d401080090f464e3c051808f177225ec49088fd014a03ac95d830e81d71bc47038fd504a62bc2052cb2915d6302c5da40a38012006c0108035271e2ee400087a3014601048278739231a2634089897b04be1bac19b832c8147039408485a500ba11845cf821080bb03ac66540358002002401087e904761f5400d8979022a00d441581070eba034c04e839300021f543f4811512f208ec069809d10561cfc12f938f07721e8c02e897b102220e449088fd11a2246c05280a304520824599864f1e2211b424e836f2486) (q (ReplayFast.packedGroup 6 0x482480b851f095603745f84087846621d423d404b800203d43178133025a19243eb88190e8a165c0df80a9015602ec05f8153160a19ac02c829714121c2490590e12402482488c8a11241d00360298001001e19243eb88190e8a01bc07a862f026604d42cb8a4d194a00340d6808702aa03c43f892511412482c02590e0810f0644003406f80a218bc32487d7103216c46468c6b00ab041ca0b40518c92175c2ed85b50b66137c028804d00ad003e0298597000201bc099800f0f821fd43f987f124a2055431780f5149a282490590e1194a06b4025d2090096405c29080871c41012e05493452292058c7e5400f800201bc099812d00aa0c140298597000e192402587c50b6216cc2e685cf01ea029c0778025001e04260e880e994ea2ef4412400f84324c44310800f104a428c411400f83b2003c2b7881f01b6039665986e1050a1c4206dca090e123f2c0b390e0801f20845bc876f14121c248fb920b202e003c90740a7814e0002025c00100de04b402a8053000e192407280e9020e074406d804b1a3e03c206dc0010fae0e2c1c080da820f29d445292e481b71e4407782a68097000409680070c92036c02581d081b7001c68f800704260864000812d0fae222c00f866701b603be5568427141d007e3048ce9097e17ac105801f079103a63178a4d01e2003413e40e5800201bc053c0070c921f5c40c80a901c901be02980010c9201bc05340e58662129a053c0530002192405385d901ca376a053c0010c923e7405381d303aa31bc3fd40a780aa001c00087d7013e137c13e8c6280ab00043248053026a0154037c7c10fe6292a02ac001026a192403781d303aa07ac3fd905d00aa273a037c001026a19243eb881906660f82029c007000219243eb881900a601bc3e0805d025a04cc10e80a71f46199440e92e52692074407789ee814f31c47868ad480bb2c44646853722863e8c05e80bb017e0172037c0a70c921f5c40c8745043a01bc096813301d2199408392e50b9a0744786869a820f03a4332928302d220645a4821d18fa1f2c0848d1120ba12040834109a50605a410e80e90cc6199475c905d103e041e0e8900d269103a610e8fa3104a3c3453a81d0814f19243eb88190e8a04d47dd806fa5062d240378663014d01be410828b0ed601ba053c66500b9014e00080070c921f5c40c80a701d23e8c638821d00a629ca074d2830cc6199440e81dd2691029e32487d710324a0c0e5805386624c92025ca750949001e000800700a603a4404804b014e349c95c818e814f0efc24381931bed012e00087d7000e014c074882b0cba012c0538745036a353420492b919b5029e0258001000e014c3f481070599012e02980010fae001c074882b1012012c0848119209e1f3c0534119800e4ae40004113988a311c624847118290426000800725725202025c0e90002001c02987e9020e520492c841f0c16197439e87d710561fa46658cd319b2083c350830d123624e459c804a820f0ee409a8055128503a6074805281d7194484a40e58b6218ba029c00700024ae49e3400780a6001c00080e50f9e041c6cc8dd3196a0ea40758c2b04aa103421188091a4e2f246e38ae31b9e0b2c2d58dc881d703940838dd301d6372c0298cb514aa29646cc87cf1db2001c00087d7060a34c432e873d1012370c6e88dc7283a185441c897b14e24b4c48d894b1242080c106864f0cae1a545ba939325e21d1c1718c20820f107c003853100a603ac669820f0002001c0728ed91012333c07eccd319a219442a040a7883e334c665927d014d03ee20f804a81e319243eb85d70baa04cc63184de81d7001c074c00101cf189c92c40e5a906014e00380010c921f5c09a8c371032014c05987cf0012193c4668bbd0bae176430584c70026039c51f80e481cf04d432485d70c16039c6e98dc32696372a073c1350c92175c30592cf08263512072c0991a621cf407284591ba6370c6e58dd11f660e7c51940e59b5a36ac6ce8da506f628cc1cf830c80131fa47888009114502ce13c8dcc80a704d43248627196e0cbc6ed85b300a6137c29a853d1aa62ef40e940078002001c52d8aad11360ff204bc73d0165014602884de800f4f1c0008135012e001c32483dd119a07dc82e40c999ba333c8b88404814f083c4aa40a5a46a09c4414408f811e3372051c24105260d8c1b28828812f025c9e3409d85aa260c1684097800e0004324813515ee4b0c1ee83e100a61f243e184b30bae025c304862e81330d746cc84631851025e5578c5a812705646d74007800e4f1a02ec6490fae20647ce805d02ea28840e7408f84aa314a037c27b02ea034c0788092801307d486d4007800219243eb81351032001c00486651476017632485d70bb21a1c04981cf0a7a013463292e48013000409a8fbb1049001e0008007001100662168e76800f04d433292c30c921f5c40c8135092202f400c8a3b0c92175c2ec8687000e024a00cc1350c921f5c1f083dd0af20062004c001026a4b0c0044055913604d432487d71a62099c130947f00150026000889b026a0f743e487c3002600244104013826a19242ec889b080e136c0e283dc8013206c1b3828b11450006000800908fe42a41528012804f19940108b4703ad004e0098e3f00020024013842f17b1009e01a80a68027000400480131986) (ReplayFast.packedGroup 6 0x864109814d002244cc06282eb26ae0ab2008d39317623c4429580890ace0baa005c003000a1fa400086490fae20647ce80111546073c050853d0016176401180e88023000400380050fd2000c00886491f3a189c311811b023a14743eb8819092616ec10c8213003e005c3e285b50b96288402f8df700a6120413880890a6614ec9a2854b14d200b4911881f002a08c4014816702be3d3c7ab8f6500fa077c1bf402980523dd47bb8f711ef23e047b784b10a1900b60008007000a000c324811b0c461fa400b8627042637dc58a85b500a64d143eb88190a7614cc10c80890f8a017c51085cb0b6614742dd93930ede07e4386829514d200b40b3802f02be3d8a017c15f1e9e3d6c7ae86350bc60522016c0291e9a3dd47bf8f671ef200f431a88ec8053417c071806b1086235c01281712049009626a8e09095a433200bc007000a1fa400086491f3a007c13e8016803f127c15340178002001c00286491f3a000c3eb8819191a14f40e98623157e06043ac92630fd2004408d80f70c4e04740bf82710226346c0b3831480272ed42068bbe802328ec00940038002001c0018011025a192400b81d114ea128a00bc0010006004409980070c921f5c85d88188023001492c8011000e08742cb80050fd2000440480030c424c440548219026a174c062817f055a12049ab801705410046003821d0b2e001400086491012000c31093110152086409a812d022e1f5c40c93931e22127c92c85d30b9a00443a2876b0111004658a86eb000227fc5d887e90fae2b641219387066a092411c83c90f961a7400880178f06059c00b878d0a3e14947a440119c4e367445a8cca8007001400380010c9200342da8003039e2ef4007ca751e21000e0008007000a192400685b500a64d1402885cb0b661f1431385971f3a20243eb881909260864109901f0ff637dc2418481093e076457b935714d2003c40f80110006005621184b880231d14055873700220bf2001c305013e0ccc1958029045a000c0b3815f1eaa3d947ab8f5d0e2e26f2001c0151ee23de47b58f8100063dba00ac0e302e2409c8109023205a1c5c0b9400f8002001c9a2859714d24d5c2a58b150c923e7440487d71032124c9c985710ed61dbc3a2870d060a027c199832b005208b4007816702be3d647b18f4f1eba28447ad400f852a08c4701801f001e4094810901d205640a47a69023203200fc0f1834109f1003e0078014803f02c405780e11ef63dfc6128f70802b41e483e8f6720f60f54018400f852a08c4081800f1efe434c863802f0956300a007c1e302e20192006c6490fae2064646800d03aa013485d400d991a31bc02886270c9220243eb800d0ff6074a006c21304321fa440c804d10da137c6fb84b709020f846884005800e000432487d71032003492e873b001e04b40258025002a1f042d885cd0b9e03d408487c104324c443108005138e44cc175400593fe2094410800503b21dbc06d40158002001c006800f025a012c32487d71032005400f87f50fe61fc492881550c5e03d45268a090cea480429a90e1005a2074251402d9d222764907401f8002001c006800f0c92009400a81d1025a0b040fb92e4802b00940008007001a003c096804b026619243eb925d0a3a20640d08037262200543fa87f30fe2494400281550c5e03d45268a090cea438488c8fcb2402405c26c852f046201f408280d7005a00a49048095045a26fa00ac001000e0034007931104260864012812d026a2f4409986490fae206439d925d01ee01bc00f85d5098e136404386670112208c4438083002a2a6455089891759020e00087d70052034c1538241172e282438482d30105022624080c303b1021e4ff88930c05007e0008007001a003c03787d7026a0864012812d0ba6007c333913305d60224156408386160a6c5d7406f80021f5c003800d001e04cc09a864924ba03dc9888219004a04b402588190e7618bc07a8a4d09b201bc93380d124f615cc180824110460e841678acd0e220a7c5d7406f83fe27fc05288251042001424183a103b22b343b78c53188a311c6248a0918e603aa012c001000e0034007812d009604cc32487d724ba020c976809b268a01bc3e087c50b62173401280f5014e05fc003848118aa076440f856f01ca021a053c0f513fe208410581550ede021e504870913f901be32487d7103214f404d925d25da06fc0418135025a29342ea87f3003e19a4333816d03b2208c1ad84a4803f1fcc4ff8825003e1214445404b8c921f5c40c873b043a012c0e88a7525ca01bc3328adc80df29d497280cd019e19943b9882680af29d497286651049012e941809b0a763e8c33181d910c5003e32487d710321cec7ce800f00ae3234025853d0fe6074c0ea821904261fec82e87cb254201bc06981d9172d01be3f986671669015e32487d71032003c2da80530a7a26c46ed405380ae074a025c6491495003e324821d1622073c29e853b0bb22ef47d1400d800e000432487d71032014c007874500de04b409a8133001a16c402587f301de041c0b481d122e608641098087104a208c333876d01a5021e0ec86670ed6287a025c1330c921f5c40c80a9217500360008053001e19243eb88190e8a01bc2cb81a10b7618bc07a800d0f821f242d9825b0b9e012c0438a090e1213d4905920123ee)))) (q (q (ReplayFast.packedGroup 6 0xd40c88be9082e353a018c01d08be11ac002802d16620a244198321197100b6524841b0322348a00fcb3108fe42a40c884751d1a2abc17782f7003e00b43f980f50c5e29448f1402d9912208a00fc47f1d1a2cc43eb864110320c9419484a514ce250a00ec003132e2e44002819108362d6200cce6b000a002e54c8191033d0016002925900323754001802f001500660029259005a002e002800b24b24f1a005c00524b200646e98dcd0f9e000c5b68a5b001e001400087d71baa069400582251b96081c30f86c525ae452420d82490fbe1c24693887f1b8e0edc09b812f0b6209ba005c5430016371a00cc00524b200040c187cf0006003c00c810f278e1fd41db842d1b5e2e44102842917d21e5c6298373003a0894586846d08020ffc034889f050e28243849127087643c200ecdaf0a86393472c85ab18f2306c58640179722187c5c34005800600043eb860b000a005c6e68a5b16da00c43f486230c4e371c6e58207003a11a41c98cb507722c544798ba114561c342e6812f003d00763e7801c80633754017c41b190a349a00bc0050c16000c00087d7002e1f3c01787e90c46189c58a86eb006611940188209259a257c327924301f624a41dc883311e609242e6930b0d7500c6209841f1a8a00c466940338826107c5ac8b4100630efc2438a531d1900be002802d8006008e642810e803f09cc3e54017800a00043eb81830fd2107c66a841308520ee44798d4717c22e842e68487194627e2002c60b0006000400780170c46189c0028dcd16da371c6e587cf040e007696686511b91001600080170c4e188c001800f0c1600143e7801d114e392c73092cd0ca2395a00ec00300461f3c58a87e9001e007c10489af259a20e432788cb12364e4c0a78347005a007420f8062803b0f8c37587cf1072252c3c0837512f62484498800107960edc00e870d0f2e3114626869f0fc637b480d86d3007e08bc0e0402d882600a66a086511a8500966d086511b45007e3e78b150dd636941028413083e10a46a28cd317be1e5c00f8c4880471f3c58a86eb001e2d8c5c78d5f0826107c2148b5916822ca43cb801f166d001600b8b150dd6000431386230006003c0028da71cd22e2472d80b30412107c2148cd517c20edc3cb8c4b06e6007c78d82c9058621fc0978866802f008c001800f0c1618bc00b93c7004a37346e98dd50836349c61a86c4804b00042d887f3021e006430b83b703061f3c2168daf1cc6081421489af259a2fa46bf864f0f2e232c4a58c5316d2053c236940f02fa0ffc36e8a088047000c00780010a8609143e7801702764f1c0118dd51b8e0694005c55f0016259a011c3b70fea1f3c00c802305fe282404986f90f2e0a1c62983ff040a0dcc2368b0c80471f3c2168daf040a10a45f4879718a6007e1b98b0d1e4250ba00bc003002b2e442168b6c802307f46898490801f268c18d8d9880172db45b38d98800b000c1128001000a191c00187d70d0e2bd40058017001e2b744228772801f000c0008af5001e494c34380170016001400a81ef1036004411084910e7603cc3b993c70fae0edc96183db003a173409b82391a5609aa007c0030002001432380150e86003a008caf50d0e005c00586910fae07bc40d8221092205e405b926b045612d42e584db03621ca43e54005800608940018001002a00143eb86410d0e2bd400b801100b21aca00ec6d90daa274200bc82703de0972008c001000600543848a090c1600143438af524a6002c2a187d70ee6005c2e69311002222243fa8825048207bc14683f504420b643e593c7016e013c0978168802f000400180150e12282430580050d0e2bd492985430c82005c41287c10fea176465280470526004200bc001000600543848a090c16001457a92530a861f5c0f7881b044212449e380b701e60edc1ef8011046a0a34132947f039100563138224800b000c00080050c820892002c003000a0892008c2d7053e2ca45e38be9146e2f6a002c0030d0e2bd40028add104e002c0088772800b000c0008af50d0e150c3eb81ef000a097411084910b9a02a4310881b017e03e400882430ee60cd490b838e80231cf4007c871278d002e05f80cf0441001e1218338800b07bc0018221017a124496193c68007001c0018001000a3ba423f8649043a0864109800b03723bc494784530f860ac4411400b911a175c3e0801c800b001c001847f21520a9400180071dd2001c001821d010a18ba001c00524b2001400380010c92000c31186270016174c008801703a2003c53082eb058e129a007c001000a0044324801703a2002c096800e8027005400940178002001c002800b026a004490286490006046c3eb81330fd2173407b85d3025a188c28e88190b76026c299853b268a007c9b18b15094e128c1568485103e00ec2b782950586005c0b3816500c23e347c48f9504fe3e1a00bc0171eee3de47c08f6b1eda12c4608401f8002002c2e681bf0c92000c00387d7103214cc00293450a76026c09a8011240a046c3f485d30c46047428e85bb27263c444ff80a5041631543b7857101462c54386829502ee007c0b381651f1a3e0c13a8f8e803f08c400b8f7b1ed23de47b78f6d0692155a00bc8f50066009446d8849140601ac06f908e8023002c002800700021924001811b0fae1fa42e9811d1032) (q (ReplayFast.packedGroup 6 0x31c20786bb019200fc5058bff04962b3c4bf924719b101462078cd680870634021404f8002000c005802d007200dc0c6841b0f9a1f5c5ac8c150c923e9c25489751a9634f449b9246807300dc0018005005a00043a08d1d05d237ac0c3841b0071005646e83910e82005201cc10b07221d043e68c9512ea42f499a82db0072303201bc003005a00c40058001004a00dc6f1841b0085011e3af87d70fe616c4567882118f60432021c7cd16b2351430f820716ce4b344b3864f25662b046a440158fe21d8c56081a3002a0eac24185a3055e001a01bc031005a106c0018001000a00943e68b591a8a117c30f820712ea258460f92cd266a21ec2bb864f006e115c560870e8063002c0028003008600b4023803101722a340134031805a010c00087d70006001432088dd0a86002c0278adf004e265c81a89e3151229f40188aa0809f00b4001800b0002150c02180470c821f5c46e8257083631cc3e68c9516b235041d482550b5600546a4869f140d011e00087d70006001432088dd0a8607a44a78fa7008e013620d8d42808f1f5c46e81e9008e106c00e8d411a7a352c018c1870b5600c2023c7cd166e31146208c4f182a061c2d592270d420aec487402d805a0012021c0010fae000c002864111ba150c005807300463e9c0218077008e103c14140478f9a333c5ff8ccb19a2336464a85ab248e1a8415d893a80874a0c013c48113fe009c7a0403994ca0ce4236930701da1292005c00b000900be28285ab030e36f431f40238c8237cc3eb894f043a04d402e81cf0f8216d402b401f9a3a00663eb86491c1d0056560864f1c21003e04c8d1d001d001600a81a1000a007c0028019002900169e38015000a00bc7318dd5040a39ac3e781a1001e0894001802318a62f1421488cb17d200e43ae881110fa25d499a8daf155a068472c81870dfe359414081171a9e022c6ec819b051e0adc0f24039802a06840078005005e39ac7318bc51236375410280f51c9a30fc72c4023802a00140178e631cd61f3c6d78dd50342003c00180011be6191c72c8187108e25d401c8117256a4cd49ae8d651c9a353c01183b70f2e39d41ef8de5068900be0ad87cd002a06840078005000610b46e582070c3e071c96640238eba1fcc3af918d159e016c410810d03fa0bc40ca849101b21e5c3874005a78e000432080150342000c6f980050032007e0118dd480330684216802e800b005412280010a86000c3eb80051baa314c6d78e4d0096043c3fa80191cea39642d58031129e38ba002c245002a00042a180030fae007c20d8005085a1fd46e38d99003237446e481870b5600c44a78dc2806305ec92340258fae192409a82df1be62064020873f00a218bc2d885d918de015200ac0150836151a00ac015278d007e615842d18a500663af873903561dc44108043021900560008005186e0052002c10f1a4d000e00080191012000c012801f0062011c002804f021601342068ccf19a649f410380fc800b001400c87e90555013e2068caa809b103466a4047804a007c001840d1681009600f8001000a0064023804d004a0ebc22f87cf10124964313860b009e081c60f89750a824cd43278f1108da11040c388650c8e06146648c4723563952027c3af08be1f3c3f48a911c86393c0bf81870b5611b463488bf0f6a105c0468e5c804b013400c8005003e000440492590c4e182c1008da51b4200946d192dd0b5625aa026c0470032001400f800110124964313820100062e1c5c18b63170a1f9c3e786510b564a64483890d1072256490a8de30d421a7c27d8b8d012e2e2a023c0010032001492c86270c162024100801f00062e2472d8da71c8a394401ec18728d1007e018801f0002001400c87e9000600f43e78047009a4b4424089ff018a05fa026c7e91a8a325402682ab1a45013608f82070dfe350a023c7e9132e09f45ac403d803e001400c80031712351c72d8cd5040e4b444ff87d308d2182c21240318002039c00c401f8002001400c8003040249644048627003e00ec3e780311a8500ee92c89ff018a0642018cd231a8216ac0d3401f953206446a3401d932e06445ac4019803239dc55280050322302200cc0190f9e001400e8031102222cc00f803b19ba047c20684231a9e2fa43fa8cbb0556023c2df8dae80771f3c4af883b083600ec141401f80321f3c018895f125225d499a801d000a00f455681911a9e007c6d7841717d2011c3f8817f08da31a4025c1871cb1011e0028aad0322006400087091ce2406c12483db07c21f0c1dd813702fe0d8c04e401f807a00643e78031102222840028001166200d416d871105fe2fa400f82dd18a5007e59882db08fe2ab40c88d4f05ee007c73a87f1146900f600280190f9e00c44af883b007600cc01e8035005900f600280190f9e00c44af883b000200ec019881110fa25d499a801d006e00f420d86f90f9e20e44b38c150abe35042a18d45040e187c96b92cd0f561eb4327807900b2352a01ec005006200643e7800112be20ec01d86f91072259c20d8d492566157c30f8d410a863512019c41b006500ee2408f4109421d1c10a40378716098c1ed82ed092a129c1d2846d022e07fc21f81b705b635da019c42f177d00c600e800508d2117c018806d19ba32ac23f842f05da2ed2018c01d08be00140188daf155a) (ReplayFast.packedGroup 6 0xc00287e9000e4da4a2380011a3a192440487d71f4e2edc004800b001a36946248e4f1c86351472f8cd3049e389464f80118fce008a006c34f17c1002e09a8af724b2172c00640098c921fa43eb862710162d2400d4007800a00040048007090e490c073800b1012121c6fb400b877e07dc2284007800a00044048017004e002c00480050fd2000c00087d707720454003801f009200449488dff128617347c240118e7201c2005c0050002202400287e90006002400080270fae237468e8641044a002c05d848b00ea3c4495f81fb0ba22662005c0050fd2000c004823b00021d04017802705221f5c46e864701964e1c3208d1d02ae002c3e7800f002237246e78bc91a4e374417c8dc304ee1414853401188ca2c1c92c860b0021003e0168b848017019c6e64009800a00040018009000e00c4013800b001e006465a84231791003e00792d1186e26d430586230e0200546cc8dc71b92373c5e48dcb185605bc5b640158f9e10a4008cbdf17ba2f6c15190e48013009c004801d005603ec004c001000a001c0188027000600440078033002a002458380248023000440480048013192409a8009002223340fb8df6806736640f88d22804b2ca45ee8187004900c6a3e802780064e3c0024015958200440d1400b8002000c00280150015006620f84291769005e07d818f1a4d00563a0802f01ce347400c8015273a202400b80270062371c6e48cb51b9e2f246b685ab07521bc46cd4031846e03fc20f8ccf24fa018c48c8c0e805f201456080c504bd009e6cc81391955005600c8d1d0e82003c0608809002a4e3c00b801d04b2061c018802f004900766938c95083a2efa00acd23271e005200cc0e71a3a1d040078df30032007496185d125a100769c7800f018204449c7801d006220240c387cf004a00bc013403183b6373a017c7cf082204a42d58dc6804f35140148cef1a8100963e78bc9177e2f6c5f185ab028900760988b6c80334e3c3e78d9914922f1c12f8da912f61a7c37889210d76092420891c71a45005e0dd8b6c802b32ac2058bc68017002c7338dcd0002000c68e8b89000e396c10480050e822a6412f8da70fd2140c7138e51270e061c282822514d643bc72285991af5002e00180050e821d7c302947c800f00040738005800600043eb80050016001c23f80150042006400b8df5003a33740128d4f276a102c5f4402588fe1fd44ff80331e8100760038005002a000c23f80010042005c6fa800b18a612a471780191722024473181a31ce207a45988035155e353c23a8be91bca1c3c1038277055202b47fe40178ebe1ce4567877127521f0c3df815108a100560018005002e001e00580251722001c629801d1cc636bc7358005000600042548e2f004e337404780151cea2b7c0178d4e802b0ea422e82e1002a012c222402f895236bc3e78e5900b6011c7388e4d0d3e1f9432885ab1589009e005800718a600945c88e2f012200747318daf08ba39ac0028003000207a46a782071cb2061c23881b31c9a21e4023893d248e39d2012c00b000e314c00e8daf1cd6001400180010fae19242548fa71c5e39d40128cdd011e009c0218d4e804f0b8400a8a5f08da068c7388649075e1f9472c802385c21a8422e87cf248e141449d816b26a5005635088b911762484080893d0d7a3ea4291871e800f002c00e8e631b5e39ac3e78aad000a000c00087d70e820e4468e80391cb212a45c88d4f002a11dc01180271c9a1fcc02285b1017a03b4003402788be37a2011c4770ebe2b3c9d488c7075500563e78daf1cb22e4400a8e7108be061c236848518d2066c45c88bb117a248449e89130045005602d801480472ab472c935d1c9a011406a87f31c5e0e443a08305154e2aac24987750d3e008c73a89e90a0a16e438f90ff0c7a0d343a886551151008e1c887410ebe03641d588210dd626843f7401d801636bc5568005000600043eb8641004e23746a78c53075e00745c8845d0a86393432087d7129e3e9c7178e7505c200bc72c401d8016000c0028aad004e353c0008023081a3372005c005000600043eb800b08fe0074010801f00621fd44ff8f41263200ce226900a80630014005800308fe4ed40194021895211fc85487d70c823e9c6fa803100424d2442f81991f6a3582018c47f0cca330c413878b094900b65bf8b8b16b22e345c18b290a0a052c13b90a6803b000c002800b002f11fc85f400b80161f3400280030062007401687f515be120401c8ab90086005c036897512be25ec99a8101115a00dc6238cd10352395200bc003000a1fd401c84811572068c56f8b8d166e2e2c0f386ef0fba005c59240378f9a3694614846b0c3e081c03d402d809a0076018800b0f9a0014001802d006e2b7c24089ff1e82068c3278747007200740f4818d030e25d44af8c79256a4cd449487af0f6618f42228081007e420c66c8e6d04aa078201fc7af13ba313c62682e507da1bbc063897f007e1aea00ec003000a00e47a0874715be0f8c00e818d00862cdc2f98b8c8087000c7a0848100021f5c324878b094100e67a087670902068c4ff874125ea32ec23b870f016a0a7200ec00500060004012801c806f00b4018800b0f9a000c01b8039031a013c0d0818700861f841d7897512be4cd449b8929088a31a403f846d0346014434f86ef211a))) (q (ReplayFast.packedGroup 3 0x2efc5ee803d17b5004e6d38d471ca2396c01e8e4480231f5c0a38fa70ba20f72005c001000600140038009001600363f493690025002e3a081430a061f5c46e839124b211e42e8896325021a3c1f080ed0756098419c875f06c10026003800300021f5c3248d1d1f4e00240108040801300040018d1d000a1fa40039369288e002c13487d70c923e9c404800d001249649c38d1d0c922e7400b80150022102c00ccd231a86350469e8d4b0052491c58f8c90802309545e38bbf17ba2f6c5f28bd70752004200acbb5192a333c6688cd91996094400a4017982a311c5ff8c45175e313c6208253002b052c282909e8013) (q (ReplayFast.packedGroup 1 0x340058003000a0004003850324b200440048627176e1fa40bf9369047e2c543808809173a182c9c3800f0026005420b8d450032305200acbc717be) (ReplayFast.packedGroup 0 0x1000a001c01d8005000e1fa41558003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42415 : (runProg 6 (evenMask 217) (s42415,get4 s42415 0) p42415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h61 h64 h76 h94 h100 h109 h114 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42415 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u28 Z3080 28),Z6978,(R u1 Z5 1)⟩,⟨(R u12 Z764 12),Z4254,Z7828,(R u12 Z764 12)⟩,⟨(R Z1390 u92 92),Z5197,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2237,(R Z5627 u109 109),Z2237,Z2237⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3472,Z7183,(R u7 (R u1 Z207 1) 7)⟩,⟨Z942,(R (R Z4474 u36 36) u100 100),Z942,Z942⟩,⟨(R u127 Z1586 127),(R Z5292 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2481,Z5718,Z2481,Z2481⟩⟩,⟨⟨Z387,Z3713,Z7364,Z387⟩,⟨Z1073,(R Z4644 u109 109),Z1073,Z1073⟩,⟨Z1876,(R (R Z5391 u109 109) u114 114),Z1876,Z1876⟩,⟨Z2697,Z6030,Z2697,Z2697⟩⟩,⟨⟨Z599,Z3879,Z7608,Z599⟩,⟨Z1210,(R (R Z4992 u36 36) u100 100),Z1210,Z1210⟩,⟨Z2050,(R Z5485 u109 109),Z2050,Z2050⟩,⟨(R (R Z2900 u54 54) u64 64),Z6763,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7041,(R u65 Z30 65)⟩,⟨(R Z805 u76 76),Z4286,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u28 Z1407 28),(R Z5216 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2269,(R (R Z5654 u36 36) u100 100),Z2269,Z2269⟩⟩,⟨⟨Z291,Z3534,Z7211,Z291⟩,⟨Z976,(R (R Z4500 u36 36) u100 100),Z976,Z976⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5321 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z5768 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u12 Z453 12),Z3763,Z7421,(R u12 Z453 12)⟩,⟨Z1103,Z4722,Z1103,Z1103⟩,⟨Z1928,Z5415,Z1928,Z1928⟩,⟨Z2746,Z6426,Z2746,Z2746⟩⟩,⟨⟨Z652,Z4096,Z7641,Z652⟩,⟨Z1232,(R Z5043 u114 114),Z1232,Z1232⟩,⟨(R Z2082 u100 100),(R (R Z5523 u36 36) u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z2929 u128 128),Z6807,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7075,(R u65 Z62 65)⟩,⟨(R u65 Z853 65),Z4362,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1470 u61 61),(R (R Z5247 u36 36) u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3608,Z7266,(R u71 Z324 71)⟩,⟨Z1002,Z4548,Z1002,Z1002⟩,⟨(R u65 Z1703 65),(R Z5346 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z5803 u114 114),Z2613,Z2613⟩⟩,⟨⟨Z491,Z3809,Z7475,Z491⟩,⟨(R u7 Z1132 7),(R (R Z4940 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,(R (R Z5445 u36 36) u100 100),Z1972,Z1972⟩,⟨(R u126 Z2813 126),Z6718,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z685,(R (R Z4144 u36 36) u100 100),Z7706,Z685⟩,⟨(R u121 Z1276 121),Z5093,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z5582,Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3390,Z7146,(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z4432,Z895,Z895⟩,⟨(R u62 Z1513 62),(R Z5269 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u127 Z2433 127),(R (R Z5690 u36 36) u100 100),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3645,Z7288,(R u7 Z340 7)⟩,⟨Z1032,(R Z4600 u114 114),Z1032,Z1032⟩,⟨(R (R Z1762 u100 100) u114 114),Z5371,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2660,(R Z5830 u109 109),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z550 12),Z3841,Z7542,(R u12 Z550 12)⟩,⟨(R u71 Z1171 71),Z4966,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z5467 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,Z6744,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4207 u36 36) u100 100),Z7789,(R u7 Z719 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5132 u36 36) u100 100) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2206,Z5608,Z2206,Z2206⟩,⟨(R u57 Z3022 57),Z6909,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3120 u92 92) u128 128),Z6990,(R u1 Z18 1)⟩,⟨Z774,Z4264,Z7838,Z774⟩,⟨(R u28 Z1395 28),Z5201,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2241,(R Z5632 u114 114),Z2241,Z2241⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3500,Z7194,(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R (R Z4480 u36 36) u100 100),Z958,Z958⟩,⟨(R u127 Z1594 127),Z5303,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2489,Z5736,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z418 65),Z3719,Z7379,(R u65 Z418 65)⟩,⟨Z1078,(R Z4676 u114 114),Z1078,Z1078⟩,⟨Z1888,(R Z5395 u109 109),Z1888,Z1888⟩,⟨(R (R Z2713 u100 100) u114 114),Z6138,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z615,Z4052,Z7618,Z615⟩,⟨Z1217,(R (R (R Z4996 u36 36) u100 100) u114 114),Z1217,Z1217⟩,⟨Z2058,Z5491,Z2058,Z2058⟩,⟨Z2907,Z6780,Z2907,Z2907⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R Z3263 u125 125) 127),Z7048,(R u65 Z34 65)⟩,⟨(R Z809 u76 76),Z4300,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5223 u36 36) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2289 u100 100),(R (R Z5658 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨Z295,Z3550,Z7222,Z295⟩,⟨Z980,(R (R Z4506 u36 36) u100 100),Z980,Z980⟩,⟨Z1659,Z5325,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z5777 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z465,Z3780,Z7438,Z465⟩,⟨Z1109,(R (R Z4909 u36 36) u100 100),Z1109,Z1109⟩,⟨(R (R Z1948 u46 46) u54 54),Z5432,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,Z6510,Z2757,Z2757⟩⟩,⟨⟨Z657,Z4110,Z7665,Z657⟩,⟨(R u57 Z1242 57),Z5049,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R (R Z5527 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2939 57),Z6813,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7079,(R u65 Z66 65)⟩,⟨Z864,(R (R Z4376 u36 36) u100 100),Z864,Z864⟩,⟨Z1485,(R (R Z5251 u36 36) u100 100),Z1485,Z1485⟩,⟨(R u126 Z2393 126),(R (R Z5676 u36 36) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z328 71),Z3613,Z7270,(R u71 Z328 71)⟩,⟨Z1009,Z4572,Z1009,Z1009⟩,⟨Z1718,Z5350,Z1718,Z1718⟩,⟨Z2625,Z5812,Z2625,Z2625⟩⟩,⟨⟨(R u12 Z499 12),Z3825,Z7484,(R u12 Z499 12)⟩,⟨(R u7 Z1141 7),(R Z4944 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R (R Z5449 u36 36) u100 100),Z1976,Z1976⟩,⟨Z2826,Z6725,Z2826,Z2826⟩⟩,⟨⟨Z693,Z4172,Z7719,Z693⟩,⟨Z1282,(R (R Z5115 u36 36) u100 100),Z1282,Z1282⟩,⟨(R Z2162 u46 46),(R (R (R Z5590 u36 36) u100 100) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2963 121),Z6873,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3441,Z7159,(R u12 Z158 12)⟩,⟨(R Z912 u114 114),(R Z4448 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u62 Z1519 62),Z5275,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u127 Z2446 127),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3661,Z7294,(R u7 Z344 7)⟩,⟨Z1046,Z4612,Z1046,Z1046⟩,⟨(R Z1787 u36 36),(R Z5376 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,(R Z5839 u114 114),Z2665,Z2665⟩⟩,⟨⟨(R u12 Z555 12),Z3860,Z7556,(R u12 Z555 12)⟩,⟨Z1182,(R Z4973 u114 114),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2862 127),Z6749,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4218,Z7803,(R u7 Z725 7)⟩,⟨(R u28 Z1346 28),(R (R Z5136 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2216,Z5612,Z2216,Z2216⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6919,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7023,(R u65 Z22 65)⟩,⟨Z782,Z4272,Z7851,Z782⟩,⟨(R u28 Z1399 28),Z5206,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u12 Z2246 12),Z5636,(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩,⟨⟨Z267,Z3506,Z7199,Z267⟩,⟨Z968,(R (R Z4488 u36 36) u100 100),Z968,Z968⟩,⟨Z1600,Z5310,Z1600,Z1600⟩,⟨Z2498,Z5754,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z428 65),Z3738,Z7385,(R u65 Z428 65)⟩,⟨Z1084,(R Z4688 u114 114),Z1084,Z1084⟩,⟨Z1900,Z5401,Z1900,Z1900⟩,⟨(R (R Z2718 u100 100) u114 114),Z6158,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z625,(R (R Z4073 u36 36) u100 100),Z7624,Z625⟩,⟨Z1223,(R (R Z5000 u36 36) u100 100),Z1223,Z1223⟩,⟨Z2071,Z5500,Z2071,Z2071⟩,⟨Z2914,Z6788,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7054,(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R Z4322 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1447,Z5238,Z1447,Z1447⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5663 u36 36) u100 100),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩⟩,⟨⟨(R u7 Z305 7),Z3569,Z7233,(R u7 Z305 7)⟩,⟨Z986,Z4520,Z986,Z986⟩,⟨(R u1 Z1672 1),(R Z5334 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),Z5786,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z483,Z3786,Z7459,Z483⟩,⟨Z1118,Z4919,Z1118,Z1118⟩,⟨Z1959,Z5436,Z1959,Z1959⟩,⟨(R Z2767 u125 125),Z6638,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z675 u46 46),Z4126,Z7674,(R Z675 u46 46)⟩,⟨(R u57 Z1251 57),Z5066,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2112 121),Z5547,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2946 57),Z6833,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7088,(R u65 Z70 65)⟩,⟨Z877,(R Z4400 u114 114),Z877,Z877⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5255 u36 36) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2402,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z332 71),Z3619,Z7274,(R u71 Z332 71)⟩,⟨(R Z1018 u92 92),Z4578,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1731,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1731,Z1731⟩,⟨Z2634,(R Z5820 u109 109),Z2634,Z2634⟩⟩,⟨⟨(R Z540 u76 76),Z3830,Z7499,(R Z540 u76 76)⟩,⟨(R u7 Z1148 7),Z4948,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5454,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,Z6733,Z2837,Z2837⟩⟩,⟨⟨(R Z702 u94 94),Z4190,Z7770,(R Z702 u94 94)⟩,⟨(R u28 Z1299 28),(R Z5121 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2175,(R (R Z5594 u36 36) u100 100),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6886,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3447,Z7165,(R Z190 u100 100)⟩,⟨(R Z916 u114 114),Z4458,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1565,Z5282,Z1565,Z1565⟩,⟨Z2461,(R (R Z5700 u36 36) u100 100),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z364 71),Z3677,Z7305,(R u71 Z364 71)⟩,⟨Z1053,(R Z4632 u109 109),Z1053,Z1053⟩,⟨(R Z1813 u100 100),Z5380,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2670,(R Z5855 u114 114),Z2670,Z2670⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z3866,Z7572,(R u28 (R u12 Z560 12) 28)⟩,⟨Z1195,Z4982,Z1195,Z1195⟩,⟨(R u71 Z2022 71),Z5476,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2869 127),Z6753,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4232 u114 114),Z7809,(R u71 Z740 71)⟩,⟨Z1358,(R Z5165 u109 109),Z1358,Z1358⟩,⟨Z2222,(R Z5617 u109 109),Z2222,Z2222⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6935,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7037,(R u65 Z26 65)⟩,⟨Z798,Z4278,Z798,Z798⟩,⟨(R u28 Z1403 28),Z5212,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2254,Z5647,Z2254,Z2254⟩⟩,⟨⟨Z287,Z3522,Z7203,Z287⟩,⟨(R u28 Z972 28),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1614,Z5317,Z1614,Z1614⟩,⟨(R Z2505 u128 128),(R (R Z5762 u109 109) u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u12 Z444 12),Z3758,Z7393,(R u12 Z444 12)⟩,⟨(R Z1098 u54 54),Z4710,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1922 u109 109),Z5408,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6286,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z647 u109 109),Z4080,Z7632,(R Z647 u109 109)⟩,⟨Z1227,Z5026,Z1227,Z1227⟩,⟨(R Z2078 u100 100),(R (R Z5509 u36 36) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2923,Z6794,Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,Z7068,(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R Z4338 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1459,Z5242,Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5667 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z3593,Z7257,(R u71 Z319 71)⟩,⟨(R u28 Z990 28),Z4540,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u65 Z1695 65),Z5342,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u54 54),(R Z5793 u109 109),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R Z487 u76 76),Z3803,Z7465,(R Z487 u76 76)⟩,⟨(R Z1126 u94 94),Z4934,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1965,Z5440,Z1965,Z1965⟩,⟨(R u126 Z2800 126),Z6690,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z679,Z4136,Z7680,Z679⟩,⟨(R u121 Z1268 121),(R Z5082 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),(R Z5561 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2951 121),Z6858,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3384,Z7101,(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,(R (R Z4423 u36 36) u100 100),Z885,Z885⟩,⟨(R u62 Z1504 62),Z5263,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2408,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z336 7),Z3635,Z7280,(R u7 Z336 7)⟩,⟨(R Z1022 u92 92),(R Z4592 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1743,(R (R Z5359 u36 36) u100 100),Z1743,Z1743⟩,⟨Z2646,(R (R Z5825 u109 109) u114 114),Z2646,Z2646⟩⟩,⟨⟨Z545,Z3835,Z7516,Z545⟩,⟨(R u71 Z1163 71),(R (R Z4954 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5461,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u63 63),Z6740,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z707 7),Z4202,Z7782,(R u7 Z707 7)⟩,⟨Z1322,(R (R Z5128 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2187,Z5601,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6902,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨Z194,Z3455,Z7174,Z194⟩,⟨Z932,(R (R Z4470 u36 36) u100 100),Z932,Z932⟩,⟨(R Z1579 u63 63),(R Z5287 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5708,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z3707,Z7329,(R u71 Z368 71)⟩,⟨Z1060,(R Z4638 u109 109),Z1060,Z1060⟩,⟨Z1817,Z5386,Z1817,Z1817⟩,⟨Z2677,Z5864,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z564 12),Z3875,Z7586,(R u12 Z564 12)⟩,⟨Z1203,Z4987,Z1203,Z1203⟩,⟨Z2033,(R Z5481 u109 109),Z2033,Z2033⟩,⟨Z2885,Z6758,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z748 71),Z4242,Z7815,(R u71 Z748 71)⟩,⟨Z1384,Z5188,Z1384,Z1384⟩,⟨Z2228,Z5622,Z2228,Z2228⟩,⟨(R u121 Z3059 121),Z6957,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3092 u64 64),Z6980,(R u1 Z6 1)⟩,⟨(R u12 Z765 12),Z4260,Z7829,(R u12 Z765 12)⟩,⟨(R Z1391 u92 92),Z5198,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2238,(R Z5628 u109 109),Z2238,Z2238⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3489,Z7185,(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R (R Z4475 u36 36) u100 100),Z943,Z943⟩,⟨(R u127 Z1588 127),Z5294,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2482,Z5722,Z2482,Z2482⟩⟩,⟨⟨(R u1 Z392 1),Z3715,Z7371,(R u1 Z392 1)⟩,⟨Z1075,(R Z4652 u114 114),Z1075,Z1075⟩,⟨Z1877,(R Z5392 u109 109),Z1877,Z1877⟩,⟨Z2699,Z6102,Z2699,Z2699⟩⟩,⟨⟨Z602,Z3881,Z7610,Z602⟩,⟨Z1212,(R (R Z4993 u36 36) u100 100),Z1212,Z1212⟩,⟨(R Z2052 u36 36),(R Z5486 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6764,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7042,(R u65 Z31 65)⟩,⟨(R Z806 u76 76),(R Z4292 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5218,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2271,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2271,Z2271⟩⟩,⟨⟨Z292,Z3545,Z7219,Z292⟩,⟨Z977,(R (R Z4502 u36 36) u100 100),Z977,Z977⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5322,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z5772,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u12 Z456 12),Z3775,Z7428,(R u12 Z456 12)⟩,⟨Z1105,Z4724,Z1105,Z1105⟩,⟨Z1931,(R (R Z5419 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2748,Z6469,Z2748,Z2748⟩⟩,⟨⟨Z653,(R Z4100 u114 114),Z7654,Z653⟩,⟨Z1233,(R Z5044 u114 114),Z1233,Z1233⟩,⟨Z2083,(R (R (R Z5524 u36 36) u100 100) u109 109),Z2083,Z2083⟩,⟨(R Z2930 u128 128),Z6810,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7076,(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z4364,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1471 u61 61),(R (R Z5248 u36 36) u100 100),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2388 126),(R (R Z5673 u36 36) u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3609,Z7267,(R u71 Z325 71)⟩,⟨Z1003,Z4556,Z1003,Z1003⟩,⟨(R u65 Z1704 65),Z5347,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2618,(R Z5805 u114 114),Z2618,Z2618⟩⟩,⟨⟨(R Z492 u76 76),Z3821,Z7476,(R Z492 u76 76)⟩,⟨(R u7 Z1135 7),Z4941,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1973,Z1973⟩,⟨(R u126 Z2818 126),Z6719,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z687,Z4148,Z7712,Z687⟩,⟨(R u121 Z1277 121),Z5095,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),(R (R Z5587 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2957 121),Z6870,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,Z7150,(R u71 (R u65 Z126 65) 71)⟩,⟨Z901,Z4434,Z901,Z901⟩,⟨(R u62 Z1515 62),Z5270,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u127 Z2435 127),(R (R Z5691 u36 36) u100 100),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3647,Z7289,(R u7 Z341 7)⟩,⟨Z1038,Z4602,Z1038,Z1038⟩,⟨(R Z1763 u114 114),Z5373,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2661,(R Z5832 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u12 Z551 12),Z3854,Z7548,(R u12 Z551 12)⟩,⟨(R u71 Z1172 71),(R (R Z4967 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5468,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2856 127),Z6745,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4208 u36 36) u100 100),Z7792,(R u7 Z720 7)⟩,⟨Z1341,(R (R Z5133 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2207,(R Z5609 u109 109),Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z6911,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3121 u92 92),Z7003,(R u65 Z19 65)⟩,⟨(R u12 Z775 12),(R (R Z4265 u36 36) u100 100),Z7844,(R u12 Z775 12)⟩,⟨(R u28 Z1396 28),Z5203,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2242,Z5633,Z2242,Z2242⟩⟩,⟨⟨Z247,Z3501,Z7195,Z247⟩,⟨Z964,(R (R (R Z4482 u36 36) u100 100) u109 109),Z964,Z964⟩,⟨(R u127 Z1595 127),Z5304,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2491,(R Z5741 u114 114),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z421 65),Z3733,Z7381,(R u65 Z421 65)⟩,⟨Z1079,(R Z4680 u114 114),Z1079,Z1079⟩,⟨Z1893,(R Z5397 u114 114),Z1893,Z1893⟩,⟨(R Z2714 u114 114),Z6142,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨Z618,Z4056,Z7619,Z618⟩,⟨Z1219,(R (R Z4997 u36 36) u100 100),Z1219,Z1219⟩,⟨Z2059,Z5492,Z2059,Z2059⟩,⟨Z2908,Z6785,Z2908,Z2908⟩⟩⟩,⟨⟨⟨Z35,Z3317,Z7050,Z35⟩,⟨(R Z810 u76 76),Z4304,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u28 Z1412 28),(R (R Z5235 u36 36) u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5659 u36 36) u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩⟩,⟨⟨Z296,Z3563,Z7223,Z296⟩,⟨(R u28 Z981 28),(R (R Z4507 u36 36) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u1 Z1663 1),(R (R Z5328 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z5781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z472,Z3782,Z7440,Z472⟩,⟨Z1112,Z4914,Z1112,Z1112⟩,⟨(R (R Z1949 u46 46) u54 54),Z5433,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,Z6529,Z2758,Z2758⟩⟩,⟨⟨Z658,Z4116,Z7667,Z658⟩,⟨(R u57 Z1244 57),Z5051,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R (R Z5528 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6816,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7080,(R u65 Z67 65)⟩,⟨Z871,Z4380,Z871,Z871⟩,⟨Z1487,(R (R (R Z5252 u36 36) u100 100) u114 114),Z1487,Z1487⟩,⟨(R u126 Z2394 126),(R (R Z5677 u36 36) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z329 71),Z3615,Z7271,(R u71 Z329 71)⟩,⟨Z1012,Z4574,Z1012,Z1012⟩,⟨Z1720,(R (R Z5352 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2629,Z5814,Z2629,Z2629⟩⟩,⟨⟨(R u12 Z503 12),Z3827,Z7485,(R u12 Z503 12)⟩,⟨(R u7 Z1143 7),Z4945,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R (R Z5450 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2828,Z6726,Z2828,Z2828⟩⟩,⟨⟨Z696,Z4176,Z7720,Z696⟩,⟨Z1288,Z5118,Z1288,Z1288⟩,⟨Z2164,(R (R Z5591 u36 36) u100 100),Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u125 125),Z6879,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3443,Z7160,(R Z164 u36 36)⟩,⟨(R Z913 u114 114),Z4452,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u62 Z1520 62),(R Z5277 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2449 u109 109),(R (R (R Z5696 u36 36) u100 100) u114 114),(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u71 Z361 71),Z3663,Z7295,(R u71 Z361 71)⟩,⟨Z1047,(R Z4624 u109 109),Z1047,Z1047⟩,⟨(R Z1788 u36 36),Z5377,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2666,(R Z5841 u114 114),Z2666,Z2666⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z3861,Z7557,(R u28 (R u12 Z556 12) 28)⟩,⟨Z1189,Z4975,Z1189,Z1189⟩,⟨(R u71 Z2018 71),(R Z5473 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2865 127),Z6750,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4220,Z7804,(R u71 Z733 71)⟩,⟨(R u28 Z1347 28),(R Z5151 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2217,Z5613,Z2217,Z2217⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3204 126),Z7024,(R u65 Z23 65)⟩,⟨Z787,Z4273,Z787,Z787⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5209,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2248,(R Z5641 u114 114),Z2248,Z2248⟩⟩,⟨⟨Z268,Z3517,Z7200,Z268⟩,⟨Z969,(R (R (R Z4489 u36 36) u100 100) u114 114),Z969,Z969⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨(R Z2501 u128 128),(R Z5755 u114 114),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3739,Z7386,(R u65 Z430 65)⟩,⟨Z1087,Z4698,Z1087,Z1087⟩,⟨Z1903,(R Z5403 u114 114),Z1903,Z1903⟩,⟨Z2719,Z6210,Z2719,Z2719⟩⟩,⟨⟨Z628,(R (R Z4074 u36 36) u100 100),Z7625,Z628⟩,⟨Z1224,Z5009,Z1224,Z1224⟩,⟨Z2072,Z5503,Z2072,Z2072⟩,⟨Z2916,Z6790,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7055,(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R (R Z4324 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1450,(R Z5239 u109 109),Z1450,Z1450⟩,⟨Z2306,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2306,Z2306⟩⟩,⟨⟨(R u7 Z306 7),Z3570,Z7234,(R u7 Z306 7)⟩,⟨(R u28 Z987 28),(R Z4524 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u65 Z1689 65),Z5336,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u114 114),(R Z5789 u109 109),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z484,Z3787,Z7462,Z484⟩,⟨Z1121,Z4921,Z1121,Z1121⟩,⟨Z1960,(R Z5437 u114 114),Z1960,Z1960⟩,⟨(R Z2769 u125 125),Z6646,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z676 u46 46),Z4128,Z7675,(R Z676 u46 46)⟩,⟨(R u57 Z1253 57),Z5075,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5555,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6837,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,Z7089,(R u65 Z71 65)⟩,⟨Z879,Z4408,Z879,Z879⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5256 u36 36) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2403,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2403,Z2403⟩⟩,⟨⟨(R u71 Z333 71),Z3620,Z7275,(R u71 Z333 71)⟩,⟨Z1019,Z4582,Z1019,Z1019⟩,⟨Z1732,(R (R Z5356 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2635,(R Z5821 u109 109),Z2635,Z2635⟩⟩,⟨⟨(R Z541 u76 76),Z3831,Z7506,(R Z541 u76 76)⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),(R Z5456 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,Z6735,Z2838,Z2838⟩⟩,⟨⟨(R Z703 u94 94),Z4192,Z7774,(R Z703 u94 94)⟩,⟨(R u28 Z1300 28),Z5123,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,(R (R Z5595 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6889,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3451,Z7167,(R (R Z191 u76 76) u100 100)⟩,⟨Z917,Z4460,Z917,Z917⟩,⟨Z1574,Z5283,Z1574,Z1574⟩,⟨Z2463,(R (R Z5702 u36 36) u100 100),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z365 71),Z3689,Z7314,(R u71 Z365 71)⟩,⟨Z1054,(R Z4635 u109 109),Z1054,Z1054⟩,⟨(R Z1814 u100 100),(R Z5382 u109 109),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,(R Z5858 u114 114),Z2671,Z2671⟩⟩,⟨⟨(R u12 Z561 12),Z3868,Z7573,(R u12 Z561 12)⟩,⟨Z1197,(R Z4983 u109 109),Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z5477,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,Z6755,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z742 71),Z4236,Z7810,(R u71 Z742 71)⟩,⟨Z1367,(R Z5167 u109 109),Z1367,Z1367⟩,⟨Z2223,Z5618,Z2223,Z2223⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6940,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3255 127),Z7038,(R u65 Z27 65)⟩,⟨Z799,Z4280,Z799,Z799⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5213,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u12 Z2255 12),Z5648,(R u12 Z2255 12),(R u12 Z2255 12)⟩⟩,⟨⟨Z288,Z3524,Z7204,Z288⟩,⟨Z973,(R (R Z4494 u36 36) u100 100),Z973,Z973⟩,⟨(R u28 Z1623 28),Z5318,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2506 u128 128),(R Z5764 u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z447,Z3759,Z7405,Z447⟩,⟨(R Z1100 u54 54),Z4712,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z1923 u109 109),Z5410,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6305,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z649 u109 109),Z4084,Z7635,(R Z649 u109 109)⟩,⟨Z1228,(R (R Z5030 u109 109) u114 114),Z1228,Z1228⟩,⟨(R Z2079 u100 100),Z5518,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2925 u128 128),Z6795,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,Z7070,(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z4342,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1461,Z5243,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5668 u36 36) u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z3594,Z7259,(R u71 Z320 71)⟩,⟨Z997,Z4542,Z997,Z997⟩,⟨(R u65 Z1698 65),Z5343,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u54 54),(R Z5794 u109 109),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z488 u76 76),Z3805,Z7468,(R Z488 u76 76)⟩,⟨(R Z1127 u94 94),Z4937,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,Z5441,Z1966,Z1966⟩,⟨(R u126 Z2806 126),Z6702,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z680,Z4138,Z7683,Z680⟩,⟨(R u121 Z1270 121),Z5084,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z5568,Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z6863,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3385,Z7112,(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,(R (R Z4424 u36 36) u100 100),Z887,Z887⟩,⟨(R u62 Z1507 62),Z5265,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2412,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z337 7),Z3641,Z7284,(R u7 Z337 7)⟩,⟨Z1023,Z4594,Z1023,Z1023⟩,⟨Z1756,(R (R Z5360 u36 36) u100 100),Z1756,Z1756⟩,⟨Z2651,(R (R Z5826 u109 109) u114 114),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z547 12),Z3837,Z7518,(R u12 Z547 12)⟩,⟨(R u71 Z1165 71),(R Z4960 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5462,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z6741,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4204,Z7783,(R u7 Z713 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5129 u36 36) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2188,Z5603,Z2188,Z2188⟩,⟨Z3018,Z6903,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3456,Z7176,(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R (R Z4471 u36 36) u100 100),Z935,Z935⟩,⟨Z1580,(R Z5288 u109 109),Z1580,Z1580⟩,⟨(R (R Z2478 u46 46) u64 64),Z5714,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3708,Z7337,(R u71 Z369 71)⟩,⟨Z1067,(R Z4639 u109 109),Z1067,Z1067⟩,⟨Z1871,Z5387,Z1871,Z1871⟩,⟨Z2679,Z5869,Z2679,Z2679⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z3876,Z7599,(R u28 (R u12 Z565 12) 28)⟩,⟨Z1205,Z4988,Z1205,Z1205⟩,⟨Z2038,(R (R Z5482 u109 109) u114 114),Z2038,Z2038⟩,⟨Z2888,Z6759,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z749 71),Z4244,Z7817,(R u71 Z749 71)⟩,⟨Z1386,Z5193,Z1386,Z1386⟩,⟨Z2232,Z5623,Z2232,Z2232⟩,⟨(R u121 Z3060 121),Z6965,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3118 u128 128),Z6986,(R u1 Z15 1)⟩,⟨(R u12 Z770 12),Z4261,Z7833,(R u12 Z770 12)⟩,⟨(R Z1392 u92 92),Z5199,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2239,(R Z5629 u109 109),Z2239,Z2239⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3491,Z7189,(R u71 (R u65 Z231 65) 71)⟩,⟨Z947,(R (R Z4476 u36 36) u100 100),Z947,Z947⟩,⟨(R u127 Z1589 127),Z5296,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2485,(R Z5729 u109 109),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z398 1),Z3716,Z7375,(R u1 Z398 1)⟩,⟨Z1076,Z4656,Z1076,Z1076⟩,⟨Z1879,(R Z5393 u109 109),Z1879,Z1879⟩,⟨Z2701,Z6118,Z2701,Z2701⟩⟩,⟨⟨Z605,(R (R Z3927 u36 36) u100 100),Z7612,Z605⟩,⟨Z1213,(R (R (R Z4994 u36 36) u100 100) u109 109),Z1213,Z1213⟩,⟨(R Z2053 u36 36),(R Z5488 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6773,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7045,(R u65 Z32 65)⟩,⟨(R Z807 u76 76),Z4296,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u28 Z1409 28),Z5219,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2274,(R (R Z5656 u36 36) u100 100),Z2274,Z2274⟩⟩,⟨⟨Z293,Z3546,Z7220,Z293⟩,⟨(R u28 Z978 28),(R (R Z4504 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5323,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2522 57),(R Z5775 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z458,Z3776,Z7430,Z458⟩,⟨Z1106,Z4905,Z1106,Z1106⟩,⟨Z1937,Z5428,Z1937,Z1937⟩,⟨Z2749,Z6470,Z2749,Z2749⟩⟩,⟨⟨Z654,Z4107,Z7656,Z654⟩,⟨Z1235,(R Z5045 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z5525 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2935 57),Z6811,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7077,(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z4372,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1472 u61 61),(R (R Z5249 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2390 126),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3610,Z7268,(R u71 Z326 71)⟩,⟨Z1006,(R Z4560 u109 109),Z1006,Z1006⟩,⟨Z1706,Z5348,Z1706,Z1706⟩,⟨Z2620,Z5808,Z2620,Z2620⟩⟩,⟨⟨Z493,Z3823,Z7478,Z493⟩,⟨(R u7 Z1137 7),Z4942,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,(R (R Z5447 u36 36) u100 100),Z1974,Z1974⟩,⟨(R Z2821 u114 114),Z6720,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z689,(R Z4160 u109 109),Z7714,Z689⟩,⟨(R u121 Z1279 121),Z5100,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),(R (R Z5588 u36 36) u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2961 121),Z6871,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3428,Z7154,(R u71 (R u65 Z127 65) 71)⟩,⟨Z904,(R Z4438 u109 109),Z904,Z904⟩,⟨(R u62 Z1516 62),(R Z5271 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u127 Z2437 127),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z342 7),Z3649,Z7292,(R u7 Z342 7)⟩,⟨Z1041,Z4604,Z1041,Z1041⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5374 u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2662,(R Z5833 u109 109),Z2662,Z2662⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z3858,Z7552,(R u28 (R u12 Z552 12) 28)⟩,⟨(R u71 Z1174 71),Z4969,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5469,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2859 127),Z6747,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4212,Z7799,(R u7 Z722 7)⟩,⟨(R u28 Z1342 28),(R (R Z5134 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2212,Z5610,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6912,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3123 u92 92) u128 128),Z7016,(R u65 Z20 65)⟩,⟨(R u12 Z776 12),(R (R Z4266 u36 36) u100 100),Z7848,(R u12 Z776 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5204,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2243,Z5634,Z2243,Z2243⟩⟩,⟨⟨Z261,Z3503,Z7196,Z261⟩,⟨Z966,(R (R (R Z4484 u36 36) u100 100) u109 109),Z966,Z966⟩,⟨(R u127 Z1597 127),Z5305,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2493,Z5744,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z424 65),Z3735,Z7383,(R u65 Z424 65)⟩,⟨Z1081,(R Z4684 u114 114),Z1081,Z1081⟩,⟨Z1894,Z5399,Z1894,Z1894⟩,⟨(R (R Z2715 u100 100) u114 114),Z6146,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨Z620,Z4060,Z7620,Z620⟩,⟨Z1221,(R (R Z4998 u36 36) u100 100),Z1221,Z1221⟩,⟨Z2064,(R Z5494 u114 114),Z2064,Z2064⟩,⟨Z2910,Z6786,Z2910,Z2910⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z7052,(R u1 Z36 1)⟩,⟨Z811,Z4306,Z811,Z811⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5236,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z5660 u36 36) u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩⟩,⟨⟨Z297,Z3566,Z7227,Z297⟩,⟨Z982,(R (R Z4508 u36 36) u100 100),Z982,Z982⟩,⟨(R u1 Z1666 1),Z5330,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z5783,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z473,Z3783,Z7455,Z473⟩,⟨Z1114,Z4916,Z1114,Z1114⟩,⟨Z1952,Z5434,Z1952,Z1952⟩,⟨Z2761,Z6594,Z2761,Z2761⟩⟩,⟨⟨Z663,Z4121,Z7669,Z663⟩,⟨(R u57 Z1245 57),Z5052,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),(R (R Z5529 u36 36) u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),Z6818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7081,(R u65 Z68 65)⟩,⟨Z873,Z4384,Z873,Z873⟩,⟨Z1490,(R (R Z5253 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2396 u109 109),(R (R Z5678 u36 36) u100 100),(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨(R u71 Z330 71),Z3617,Z7272,(R u71 Z330 71)⟩,⟨Z1015,Z4575,Z1015,Z1015⟩,⟨Z1729,(R (R Z5353 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2630,(R Z5818 u109 109),Z2630,Z2630⟩⟩,⟨⟨Z519,Z3828,Z7490,Z519⟩,⟨(R u7 Z1145 7),(R Z4946 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2829,Z6731,Z2829,Z2829⟩⟩,⟨⟨(R Z699 u94 94),Z4180,Z7721,(R Z699 u94 94)⟩,⟨(R u28 Z1289 28),(R Z5119 u109 109),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2166,(R (R (R Z5592 u36 36) u100 100) u114 114),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6880,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3445,Z7163,(R Z188 u76 76)⟩,⟨(R Z914 u114 114),Z4454,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1553,Z5278,Z1553,Z1553⟩,⟨Z2454,(R (R Z5698 u36 36) u100 100),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z362 71),Z3665,Z7296,(R u71 Z362 71)⟩,⟨Z1049,(R (R Z4628 u109 109) u114 114),Z1049,Z1049⟩,⟨(R Z1790 u36 36),Z5378,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2667,Z5848,Z2667,Z2667⟩⟩,⟨⟨(R u12 Z557 12),Z3862,Z7561,(R u12 Z557 12)⟩,⟨Z1191,(R (R Z4979 u36 36) u100 100),Z1191,Z1191⟩,⟨(R u71 Z2019 71),Z5474,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2866 127),Z6751,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4224 u109 109),Z7806,(R u71 Z736 71)⟩,⟨(R u28 Z1348 28),Z5153,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2219,Z5614,Z2219,Z2219⟩,⟨(R u121 Z3047 121),Z6926,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z3205 126),Z7029,(R u65 Z24 65)⟩,⟨Z788,Z4274,Z788,Z788⟩,⟨(R u28 Z1401 28),(R (R Z5210 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u12 Z2249 12),Z5644,(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩,⟨⟨Z269,Z3519,Z7201,Z269⟩,⟨Z970,(R (R (R Z4490 u36 36) u100 100) u114 114),Z970,Z970⟩,⟨(R u28 Z1611 28),(R (R Z5315 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2503 u128 128),Z5757,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3754,Z7387,(R u65 Z431 65)⟩,⟨Z1088,Z4700,Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z5404 u114 114),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2731,Z6245,Z2731,Z2731⟩⟩,⟨⟨Z631,(R (R Z4075 u36 36) u100 100),Z7628,Z631⟩,⟨Z1225,(R Z5015 u114 114),Z1225,Z1225⟩,⟨Z2076,Z5504,Z2076,Z2076⟩,⟨Z2917,Z6792,Z2917,Z2917⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z7056,(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1453,Z5240,Z1453,Z1453⟩,⟨Z2310,(R (R Z5665 u36 36) u100 100),Z2310,Z2310⟩⟩,⟨⟨(R u7 Z317 7),Z3572,Z7242,(R u7 Z317 7)⟩,⟨(R u28 Z988 28),(R Z4532 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u65 Z1692 65),(R (R Z5340 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,(R Z5791 u109 109),Z2563,Z2563⟩⟩,⟨⟨Z485,Z3789,Z7463,Z485⟩,⟨(R Z1123 u94 94),Z4924,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1962,Z5438,Z1962,Z1962⟩,⟨(R Z2770 u125 125),Z6658,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z677 u46 46),Z4130,Z7676,(R Z677 u46 46)⟩,⟨(R u57 Z1254 57),(R (R Z5076 u36 36) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),Z5556,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6850,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z3380,Z7090,Z88⟩,⟨Z882,(R (R Z4421 u36 36) u100 100),Z882,Z882⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5260 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2405,(R (R (R Z5683 u36 36) u100 100) u109 109),Z2405,Z2405⟩⟩,⟨⟨Z334,Z3632,Z7278,Z334⟩,⟨(R Z1020 u92 92),Z4584,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1734 u36 36),(R (R (R Z5357 u36 36) u100 100) u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2640,(R (R Z5823 u109 109) u114 114),Z2640,Z2640⟩⟩,⟨⟨(R Z543 u76 76),Z3832,Z7508,(R Z543 u76 76)⟩,⟨(R u71 Z1158 71),Z4952,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2847 u63 63),Z6736,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z704 u94 94),Z4194,Z7776,(R Z704 u94 94)⟩,⟨(R u28 Z1302 28),Z5125,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2183,(R (R Z5596 u36 36) u100 100),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3452,Z7168,(R (R Z192 u76 76) u100 100)⟩,⟨Z924,Z4462,Z924,Z924⟩,⟨(R Z1577 u63 63),(R Z5285 u109 109),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2472,(R (R Z5703 u36 36) u100 100),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z366 71),Z3690,Z7326,(R u71 Z366 71)⟩,⟨Z1056,(R Z4636 u109 109),Z1056,Z1056⟩,⟨(R Z1815 u100 100),Z5383,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2673,(R Z5860 u114 114),Z2673,Z2673⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z3873,Z7574,(R u28 (R u12 Z562 12) 28)⟩,⟨Z1200,Z4984,Z1200,Z1200⟩,⟨Z2024,Z5478,Z2024,Z2024⟩,⟨Z2878,Z6756,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z745 71),Z4238,Z7812,(R u71 Z745 71)⟩,⟨Z1378,(R Z5172 u114 114),Z1378,Z1378⟩,⟨Z2224,(R Z5619 u114 114),Z2224,Z2224⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6953,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3256 127),Z7039,(R u65 Z28 65)⟩,⟨Z800,(R Z4282 u109 109),Z800,Z800⟩,⟨(R u28 Z1405 28),(R Z5214 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u12 Z2258 12),Z5650,(R u12 Z2258 12),(R u12 Z2258 12)⟩⟩,⟨⟨Z289,Z3528,Z7208,Z289⟩,⟨Z974,(R (R Z4496 u36 36) u100 100),Z974,Z974⟩,⟨(R Z1630 u64 64),(R Z5319 u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2507,(R Z5765 u109 109),Z2507,Z2507⟩⟩,⟨⟨Z450,Z3760,Z7417,Z450⟩,⟨(R Z1101 u54 54),Z4714,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1924,Z5412,Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6334,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z650 u109 109),Z4088,Z7637,(R Z650 u109 109)⟩,⟨Z1229,(R Z5033 u109 109),Z1229,Z1229⟩,⟨Z2080,(R (R Z5521 u36 36) u100 100),Z2080,Z2080⟩,⟨(R Z2926 u128 128),Z6800,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,Z7071,(R u1 Z44 1)⟩,⟨(R u65 Z849 65),Z4358,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5669 u36 36) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z3595,Z7260,(R u71 Z321 71)⟩,⟨Z999,Z4544,Z999,Z999⟩,⟨(R u65 Z1700 65),(R Z5344 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z5798,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R Z489 u76 76),Z3806,Z7470,(R Z489 u76 76)⟩,⟨(R Z1128 u94 94),Z4938,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,(R (R Z5443 u36 36) u100 100),Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z6710,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z682,Z4140,Z7699,Z682⟩,⟨(R u121 Z1271 121),Z5086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z5572 u114 114),Z2138,Z2138⟩,⟨(R u121 Z2953 121),Z6864,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3386,Z7122,(R u7 (R u1 Z101 1) 7)⟩,⟨Z888,Z4428,Z888,Z888⟩,⟨(R u62 Z1509 62),Z5266,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,(R (R Z5688 u36 36) u100 100),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z338 7),Z3642,Z7285,(R u7 Z338 7)⟩,⟨Z1025,Z4596,Z1025,Z1025⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5361 u36 36) u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2652,(R Z5828 u109 109),Z2652,Z2652⟩⟩,⟨⟨(R u12 Z548 12),Z3839,Z7520,(R u12 Z548 12)⟩,⟨(R u71 Z1167 71),Z4962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z5465 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6742,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4205 u36 36) u100 100),Z7784,(R u7 Z714 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R (R Z5130 u36 36) u100 100) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2189,Z5605,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3458,Z7177,(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R (R Z4472 u36 36) u100 100),Z938,Z938⟩,⟨Z1582,(R Z5289 u109 109),Z1582,Z1582⟩,⟨(R Z2479 u64 64),Z5715,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z3710,Z7339,(R u71 Z370 71)⟩,⟨Z1070,(R Z4640 u109 109),Z1070,Z1070⟩,⟨Z1873,Z5388,Z1873,Z1873⟩,⟨Z2681,Z5958,Z2681,Z2681⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z3877,Z7600,(R u28 (R u12 Z566 12) 28)⟩,⟨Z1206,Z4989,Z1206,Z1206⟩,⟨Z2044,(R Z5483 u109 109),Z2044,Z2044⟩,⟨Z2897,Z6760,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z751 71),Z4246,Z7819,(R u71 Z751 71)⟩,⟨(R Z1388 u92 92),Z5195,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,(R Z5625 u109 109),Z2233,Z2233⟩,⟨Z3071,Z6969,Z3071,Z3071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3119 u92 92) u128 128),Z6988,(R u1 Z17 1)⟩,⟨(R u12 Z771 12),Z4262,Z7835,(R u12 Z771 12)⟩,⟨Z1393,(R Z5200 u109 109),Z1393,Z1393⟩,⟨Z2240,(R Z5630 u109 109),Z2240,Z2240⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3498,Z7190,(R u71 (R u65 Z232 65) 71)⟩,⟨Z952,(R (R Z4478 u36 36) u100 100),Z952,Z952⟩,⟨(R u127 Z1592 127),(R Z5301 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2487,(R Z5730 u109 109),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z415 65),Z3718,Z7377,(R u65 Z415 65)⟩,⟨Z1077,Z4660,Z1077,Z1077⟩,⟨Z1885,(R Z5394 u109 109),Z1885,Z1885⟩,⟨Z2710,Z6134,Z2710,Z2710⟩⟩,⟨⟨Z609,(R Z3942 u109 109),Z7614,Z609⟩,⟨Z1215,(R (R Z4995 u36 36) u100 100),Z1215,Z1215⟩,⟨Z2054,Z5490,Z2054,Z2054⟩,⟨Z2905,Z6779,Z2905,Z2905⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7047,(R u65 Z33 65)⟩,⟨Z808,Z4299,Z808,Z808⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5220,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨Z2280,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2280,Z2280⟩⟩,⟨⟨Z294,Z3547,Z7221,Z294⟩,⟨(R u28 Z979 28),(R (R Z4505 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5324,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2524 57),(R Z5776 u114 114),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z459,Z3778,Z7432,Z459⟩,⟨Z1108,Z4908,Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5431 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2755,Z6486,Z2755,Z2755⟩⟩,⟨⟨Z655,Z4108,Z7661,Z655⟩,⟨(R u57 Z1239 57),Z5048,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),Z6812,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7078,(R u65 Z65 65)⟩,⟨Z859,(R (R Z4374 u36 36) u100 100),Z859,Z859⟩,⟨Z1484,(R (R (R Z5250 u36 36) u100 100) u109 109),Z1484,Z1484⟩,⟨(R u126 Z2391 126),(R (R Z5675 u36 36) u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3611,Z7269,(R u71 Z327 71)⟩,⟨Z1008,(R Z4568 u114 114),Z1008,Z1008⟩,⟨Z1712,Z5349,Z1712,Z1712⟩,⟨Z2623,Z5811,Z2623,Z2623⟩⟩,⟨⟨(R u12 Z496 12),Z3824,Z7481,(R u12 Z496 12)⟩,⟨(R u7 Z1139 7),Z4943,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,(R (R (R Z5448 u36 36) u100 100) u114 114),Z1975,Z1975⟩,⟨Z2825,Z6723,Z2825,Z2825⟩⟩,⟨⟨Z691,(R Z4168 u114 114),Z7718,Z691⟩,⟨(R u121 Z1280 121),(R (R Z5103 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),(R (R Z5589 u36 36) u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2962 121),Z6872,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z7158,Z141⟩,⟨Z907,(R Z4440 u109 109),Z907,Z907⟩,⟨(R u62 Z1518 62),Z5274,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u127 Z2444 127),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3651,Z7293,(R u7 Z343 7)⟩,⟨Z1044,Z4610,Z1044,Z1044⟩,⟨Z1776,Z5375,Z1776,Z1776⟩,⟨Z2664,(R Z5835 u109 109),Z2664,Z2664⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z3859,Z7555,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u71 Z1175 71),(R Z4971 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z5470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2860 127),Z6748,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4216,Z7801,(R u7 Z723 7)⟩,⟨(R u28 Z1344 28),(R (R Z5135 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2213,(R Z5611 u114 114),Z2213,Z2213⟩,⟨(R u57 Z3034 57),Z6917,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 Z3190 62),Z7022,(R u65 Z21 65)⟩,⟨(R u12 Z777 12),(R (R Z4268 u36 36) u100 100),Z7849,(R u12 Z777 12)⟩,⟨(R u28 Z1398 28),Z5205,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2245,Z5635,Z2245,Z2245⟩⟩,⟨⟨Z264,Z3505,Z7197,Z264⟩,⟨Z967,(R (R Z4486 u36 36) u100 100),Z967,Z967⟩,⟨(R u127 Z1598 127),Z5308,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2495,Z5748,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z427 65),Z3737,Z7384,(R u65 Z427 65)⟩,⟨Z1082,(R Z4686 u114 114),Z1082,Z1082⟩,⟨Z1898,Z5400,Z1898,Z1898⟩,⟨(R (R Z2716 u100 100) u114 114),Z6154,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨Z621,Z4068,Z7621,Z621⟩,⟨Z1222,(R (R Z4999 u36 36) u100 100),Z1222,Z1222⟩,⟨Z2070,(R Z5497 u114 114),Z2070,Z2070⟩,⟨Z2911,Z6787,Z2911,Z2911⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,Z7053,(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R Z4321 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5237,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z5661 u36 36) u100 100),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩⟩,⟨⟨(R u7 Z304 7),Z3568,Z7232,(R u7 Z304 7)⟩,⟨Z983,Z4514,Z983,Z983⟩,⟨(R u1 Z1669 1),(R Z5332 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2550 121),Z5784,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z476,Z3784,Z7457,Z476⟩,⟨Z1115,Z4917,Z1115,Z1115⟩,⟨Z1956,(R Z5435 u109 109),Z1956,Z1956⟩,⟨(R Z2766 u125 125),Z6622,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z664,Z4124,Z7673,Z664⟩,⟨(R u57 Z1248 57),(R (R Z5061 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),(R (R Z5530 u36 36) u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),Z6823,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7087,(R u65 Z69 65)⟩,⟨Z875,(R Z4392 u109 109),Z875,Z875⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5254 u36 36) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2401,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z331 71),Z3618,Z7273,(R u71 Z331 71)⟩,⟨(R Z1017 u92 92),Z4576,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1730,(R (R Z5354 u36 36) u100 100),Z1730,Z1730⟩,⟨Z2632,(R Z5819 u109 109),Z2632,Z2632⟩⟩,⟨⟨Z535,Z3829,Z7495,Z535⟩,⟨(R u7 Z1146 7),Z4947,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R (R Z5452 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,Z6732,Z2832,Z2832⟩⟩,⟨⟨(R Z701 u94 94),Z4184,Z7728,(R Z701 u94 94)⟩,⟨(R u28 Z1291 28),Z5120,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2171,(R (R Z5593 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6884,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3446,Z7164,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z915 u114 114),Z4456,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1554,Z5281,Z1554,Z1554⟩,⟨Z2459,(R (R Z5699 u36 36) u100 100),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z363 71),Z3675,Z7301,(R u71 Z363 71)⟩,⟨Z1051,(R Z4630 u109 109),Z1051,Z1051⟩,⟨Z1805,Z5379,Z1805,Z1805⟩,⟨Z2668,Z5850,Z2668,Z2668⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z3863,Z7570,(R u28 (R u12 Z558 12) 28)⟩,⟨Z1193,Z4981,Z1193,Z1193⟩,⟨(R u71 Z2021 71),(R Z5475 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2868 127),Z6752,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4228,Z7808,(R u71 Z739 71)⟩,⟨(R u28 Z1349 28),Z5154,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2220,Z5615,Z2220,Z2220⟩,⟨(R u121 Z3048 121),Z6934,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z3207 126),Z7032,(R u65 Z25 65)⟩,⟨Z794,Z4275,Z794,Z794⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5211,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u12 Z2252 12),Z5645,(R u12 Z2252 12),(R u12 Z2252 12)⟩⟩,⟨⟨Z270,Z3521,Z7202,Z270⟩,⟨Z971,(R (R (R Z4491 u36 36) u100 100) u114 114),Z971,Z971⟩,⟨(R u28 Z1612 28),Z5316,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2504 u128 128),Z5759,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z440,Z3756,Z7390,Z440⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨(R Z1921 u109 109),(R Z5406 u114 114),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2735,Z6270,Z2735,Z2735⟩⟩,⟨⟨Z646,(R (R Z4076 u36 36) u100 100),Z7629,Z646⟩,⟨Z1226,Z5017,Z1226,Z1226⟩,⟨(R Z2077 u100 100),Z5506,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2920,Z6793,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,Z7062,(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z4334,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1455,(R Z5241 u114 114),Z1455,Z1455⟩,⟨Z2313,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2313,Z2313⟩⟩,⟨⟨(R u71 Z318 71),Z3589,Z7243,(R u71 Z318 71)⟩,⟨Z989,Z4536,Z989,Z989⟩,⟨(R u65 Z1694 65),Z5341,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z5792 u109 109),Z2576,Z2576⟩⟩,⟨⟨Z486,Z3801,Z7464,Z486⟩,⟨(R Z1124 u94 94),(R (R Z4925 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1963,Z5439,Z1963,Z1963⟩,⟨(R Z2771 u125 125),Z6666,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z678 u46 46),Z4132,Z7677,(R Z678 u46 46)⟩,⟨(R u121 Z1265 121),Z5081,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),(R Z5559 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2949 121),Z6857,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3382,Z7092,(R u7 (R u1 Z89 1) 7)⟩,⟨Z883,(R (R Z4422 u36 36) u100 100),Z883,Z883⟩,⟨(R Z1499 u125 125),Z5261,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2406,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z335 7),Z3633,Z7279,(R u7 Z335 7)⟩,⟨(R Z1021 u92 92),(R Z4590 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1735 u36 36),(R (R Z5358 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2645,(R (R Z5824 u109 109) u114 114),Z2645,Z2645⟩⟩,⟨⟨(R Z544 u76 76),Z3833,Z7510,(R Z544 u76 76)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5460,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6737,Z2848,Z2848⟩⟩,⟨⟨Z705,Z4200,Z7778,Z705⟩,⟨Z1313,(R (R Z5127 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2185,(R Z5600 u109 109),Z2185,Z2185⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3454,Z7173,(R (R Z193 u76 76) u100 100)⟩,⟨Z926,(R (R Z4469 u36 36) u100 100),Z926,Z926⟩,⟨(R Z1578 u63 63),(R (R Z5286 u109 109) u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5705 u36 36) u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z3696,Z7327,(R u71 Z367 71)⟩,⟨Z1058,(R Z4637 u109 109),Z1058,Z1058⟩,⟨(R Z1816 u100 100),(R Z5384 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2675,Z5863,Z2675,Z2675⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z3874,Z7582,(R u28 (R u12 Z563 12) 28)⟩,⟨Z1202,(R Z4985 u114 114),Z1202,Z1202⟩,⟨Z2030,Z5479,Z2030,Z2030⟩,⟨Z2884,Z6757,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z746 71),Z4240,Z7813,(R u71 Z746 71)⟩,⟨Z1379,Z5174,Z1379,Z1379⟩,⟨Z2226,Z5621,Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z6955,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3257 127),Z7040,(R u65 Z29 65)⟩,⟨Z804,(R Z4284 u109 109),Z804,Z804⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5215,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u12 Z2261 12),(R (R Z5653 u36 36) u100 100),(R u12 Z2261 12),(R u12 Z2261 12)⟩⟩,⟨⟨Z290,Z3531,Z7209,Z290⟩,⟨(R u28 Z975 28),(R (R Z4498 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1640,Z5320,Z1640,Z1640⟩,⟨(R u57 Z2509 57),(R Z5766 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u12 Z452 12),Z3762,Z7419,(R u12 Z452 12)⟩,⟨(R Z1102 u54 54),Z4716,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1925,Z5413,Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6338,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4092 u109 109),Z7639,(R Z651 u109 109)⟩,⟨Z1231,(R Z5042 u114 114),Z1231,Z1231⟩,⟨(R Z2081 u100 100),(R (R Z5522 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2928 u128 128),Z6804,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,Z7073,(R u1 Z45 1)⟩,⟨(R u65 Z851 65),Z4360,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1469 u61 61),Z5245,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5670 u36 36) u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z3596,Z7265,(R u71 Z322 71)⟩,⟨Z1000,Z4546,Z1000,Z1000⟩,⟨(R u65 Z1701 65),Z5345,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u54 54),Z5800,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R Z490 u76 76),Z3808,Z7474,(R Z490 u76 76)⟩,⟨Z1129,Z4939,Z1129,Z1129⟩,⟨Z1971,(R (R Z5444 u36 36) u100 100),Z1971,Z1971⟩,⟨(R u126 Z2812 126),Z6717,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z683,(R (R Z4142 u36 36) u100 100),Z7701,Z683⟩,⟨(R u121 Z1274 121),(R (R Z5090 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,(R Z5574 u114 114),Z2145,Z2145⟩,⟨(R u121 Z2955 121),Z6865,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3388,Z7139,(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z4430,Z892,Z892⟩,⟨(R u62 Z1510 62),Z5268,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2426 u63 63),(R (R Z5689 u36 36) u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z3644,Z7286,(R u7 Z339 7)⟩,⟨Z1028,(R Z4598 u114 114),Z1028,Z1028⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5365 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2657,(R Z5829 u109 109),Z2657,Z2657⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z3840,Z7533,(R u28 (R u12 Z549 12) 28)⟩,⟨(R u71 Z1169 71),Z4963,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2853 127),Z6743,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4206 u36 36) u100 100),Z7785,(R u7 Z716 7)⟩,⟨(R Z1339 u94 94),(R (R Z5131 u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2194,Z5606,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z6906,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3469,Z7182,(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R (R Z4473 u36 36) u100 100),Z940,Z940⟩,⟨(R u127 Z1583 127),(R Z5290 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5717 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z386,Z3712,Z7347,Z386⟩,⟨Z1072,(R Z4642 u109 109),Z1072,Z1072⟩,⟨Z1874,(R Z5390 u109 109),Z1874,Z1874⟩,⟨Z2684,Z6006,Z2684,Z2684⟩⟩,⟨⟨(R u12 Z568 12),Z3878,Z7606,(R u12 Z568 12)⟩,⟨Z1207,(R (R Z4991 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2046,(R Z5484 u109 109),Z2046,Z2046⟩,⟨(R (R Z2899 u54 54) u64 64),Z6761,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z758,Z4248,Z7825,Z758⟩,⟨(R Z1389 u92 92),(R (R Z5196 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,(R (R Z5626 u109 109) u114 114),Z2236,Z2236⟩,⟨Z3079,Z6976,Z3079,Z3079⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42415 ok42415)
