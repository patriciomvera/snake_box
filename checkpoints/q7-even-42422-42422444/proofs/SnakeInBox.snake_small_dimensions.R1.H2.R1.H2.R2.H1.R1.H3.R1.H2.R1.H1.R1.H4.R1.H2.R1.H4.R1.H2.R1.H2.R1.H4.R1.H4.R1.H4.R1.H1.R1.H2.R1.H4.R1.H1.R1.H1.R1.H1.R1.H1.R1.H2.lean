import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30046 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633886957998994522136) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 8633895980591412068404) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 1130534358286712852) (lf 66526426865689) (lf 66526426865689)) (lf 2023651)) (node (node (lf 46732801122323) (lf 8412526031313100505116) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 8265105215404137693238) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1130507971886301232) (lf 53332690034775) (lf 53332690034775)) (lf 1941725)) (node (node (lf 10404369013426501156891) (lf 102266661453876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 15638143113) (lf 126457528238156) (lf 15638143113) (lf 15638143113)) (node (lf 61029942616103) (lf 666609716033650700) (lf 61029942616103) (lf 61029942616103)) (lf 3522861)) (node (node (lf 1017911383730471076) (lf 128658162139236) (lf 1017911383730471076) (lf 1017911383730471076)) (node (lf 101553901350691461298487312) (lf 128657893703776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 15906726117) (lf 3391845))) (node (node (node (lf 10201727113) (lf 8634040080386325397528) (lf 10201727113) (lf 10201727113)) (node (lf 12282405043) (lf 8855355988668131672116) (lf 12282405043) (lf 12282405043)) (node (lf 136903762026649) (lf 1130494776270176282) (lf 136903762026649) (lf 136903762026649)) (lf 2007253)) (node (node (lf 1237015) (lf 8264979100320919928860) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 136351656640566) (lf 12819325111) (lf 12819325111)) (node (lf 1008928926708973726) (lf 138001997496390) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3350935)) (node (node (lf 33537051025429) (lf 119858981978166) (lf 33537051025429) (lf 33537051025429)) (node (lf 12175328519692063694914) (lf 8855446078252865290324) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9076843046387410583718) (lf 999880487445594132) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244351)) (node (node (lf 1324114369164197927) (lf 7822230229749414133804) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 102762974726248130400518164) (lf 131957099724906) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 132507192090855) (lf 3285391))) (node (node (node (lf 112161730035853) (lf 9150638986443679940632) (lf 112161730035853) (lf 112161730035853)) (node (lf 1499191) (lf 8412724202890844700724) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 138002265882656) (lf 121510733373595) (lf 121510733373595)) (lf 2039929)) (node (node (lf 1253401) (lf 9150539909450900865052) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 6124985639985762959368) (lf 123709958095064) (lf 123709958095064)) (lf 3244303)) (node (node (lf 2214846491) (lf 1523770) (lf 2214846491) (lf 2214846491)) (node (lf 100344827939109294114947084) (lf 119861129461846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 1044925280483409956) (lf 16175145189) (lf 16175145189)) (lf 3342667)) (node (node (lf 15772115115) (lf 7822338316140471222316) (lf 15772115115) (lf 15772115115)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (lf 62129454063665) (lf 3473785))) (node (node (node (lf 3288473609) (lf 1277980) (lf 3288473609) (lf 3288473609)) (node (lf 3691421721) (lf 102266795671606) (lf 3691421721) (lf 3691421721)) (node (lf 6510321693) (lf 1130500274633703462) (lf 6510321693) (lf 6510321693)) (lf 2056379)) (node (node (lf 119307280490633) (lf 128653330300956) (lf 119307280490633) (lf 119307280490633)) (node (lf 1468229559387799623) (lf 116561923440716) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 57731139264549) (lf 7305658325498614562824) (lf 57731139264549) (lf 57731139264549)) (lf 3178785)) (node (node (lf 999903581552459926) (lf 126458199326806) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (lf 9224444023324234498250) (lf 3408215)) (node (node (lf 130304007577765) (lf 119858310889516) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804116066455) (lf 1130493675819008012) (lf 135804116066455) (lf 135804116066455)) (lf 1007735) (lf 85772107743256)))) (node (node (node (node (lf 872488965) (lf 8264961083723387158552) (lf 872488965) (lf 872488965)) (node (lf 11216124826914795126800) (lf 7896044232040197341236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136903762043093) (lf 1130494776001740822) (lf 136903762043093) (lf 136903762043093)) (lf 2056403)) (node (node (lf 29139004465157) (lf 9150395794262824747036) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 8486484158687564480566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756454942) (lf 1130525564072607792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 2105593)) (node (node (lf 120409073885339) (lf 119858847760436) (lf 120409073885339) (lf 120409073885339)) (node (lf 1044953874094915720) (lf 9150666036628746534988) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029808136231) (lf 8781316788803793485836) (lf 61029808136231) (lf 61029808136231)) (lf 3309873)) (node (node (lf 1315079681447600132) (lf 128658296356966) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (lf 16175177933) (lf 3539301))) (node (node (node (lf 9887652997286160605188) (lf 119856968712216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499315) (lf 8265096207105371308084) (lf 1499315) (lf 1499315)) (node (lf 16711884953) (lf 1130512368456482842) (lf 16711884953) (lf 16711884953)) (lf 8121147479)) (node (node (lf 10256777031044749778962) (lf 7822338307344378200092) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 105015844192414) (lf 8412670162993851039802) (lf 105015844192414) (lf 105015844192414)) (node (lf 1843297) (lf 1130522267282505802) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 33537050976269) (lf 128655075131446) (lf 33537050976269) (lf 33537050976269)) (node (lf 119860593524939) (lf 8634103163766457532500) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129454243941) (lf 891795194289324054) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 1400875) (lf 8633886968994110799916) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 137999045009434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1080995317913796814) (lf 3408241))) (node (node (node (lf 647199) (lf 94568469331996) (lf 647199) (lf 647199)) (node (lf 3691307031) (lf 8486529193584326639668) (lf 3691307031) (lf 3691307031)) (node (lf 9224371956933029675210) (lf 138004682096672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141303956185305)) (node (node (lf 48930482233367) (lf 8486484144393913319452) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734412128261) (lf 8634112156672061128762) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589652184) (lf 6051207670890045292552) (lf 140752589652184) (lf 140752589652184)) (lf 3277077)) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 8191327239711350259754) (lf 1925227) (lf 1925227)) (lf 3178833)) (node (node (lf 33538393350187) (lf 8633995055385167888428) (lf 33538393350187) (lf 33538393350187)) (node (lf 122610110882003) (lf 1130522262853320712) (lf 122610110882003) (lf 122610110882003)) (lf 132507192074417) (lf 3375485))) (node (node (node (lf 5436219409) (lf 7822194192156302082076) (lf 5436219409) (lf 5436219409)) (node (lf 171527438237720) (lf 8486421108292781178934) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101305051) (lf 137999850012710) (lf 15101305051) (lf 15101305051)) (lf 958525)) (node (node (lf 118757524684936) (lf 100067101294636) (lf 118757524684936) (lf 118757524684936)) (node (lf 15503909063) (lf 8265123241897275113548) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076773038304280612) (lf 8781623031379431981064) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227941)) (node (node (lf 87046200935750735069642768) (lf 123159932829786) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731143) (lf 126458467762266) (lf 7449731143) (lf 7449731143)) (lf 1941613) (lf 3440987)) (node (node (lf 1062946280693907596) (lf 8855464070661142249516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076770979996205891734) (lf 1130512367516958732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007699) (lf 102264782405656)))) (node (node (node (node (lf 4630814725) (lf 112160387203096) (lf 4630814725) (lf 4630814725)) (node (lf 132503030833297) (lf 8633913994989921583156) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885015) (lf 1130512368188047382) (lf 16711885015) (lf 16711885015)) (lf 1728691)) (node (node (lf 99516339658901) (lf 7822239228152575868956) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074925) (lf 8855446061760190873654) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195727) (lf 1130512370872401982) (lf 123710025195727) (lf 123710025195727)) (lf 3162371)) (node (node (lf 981886983952629915) (lf 128654940913716) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 50032947060803) (lf 8855401042256591503444) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805324288167) (lf 8191327223218675843084) (lf 135805324288167) (lf 135805324288167)) (lf 3473717)) (node (node (lf 15369412773) (lf 131957099724906) (lf 15369412773) (lf 15369412773)) (node (lf 14698602707) (lf 128658162139236) (lf 14698602707) (lf 14698602707)) (lf 15906480301) (lf 3359083))) (node (node (node (lf 95118293082253) (lf 9150593950447406153752) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074917) (lf 9150539922645040398388) (lf 4094074917) (lf 4094074917)) (node (lf 51133398212635) (lf 1130531060154433562) (lf 51133398212635) (lf 51133398212635)) (lf 7986667575)) (node (node (lf 118208171548823) (lf 8633995046589074866204) (lf 118208171548823) (lf 118208171548823)) (node (lf 2097342) (lf 116560715481146) (lf 2097342) (lf 2097342)) (node (lf 53332690018337) (lf 138004279394384) (lf 53332690018337) (lf 53332690018337)) (lf 3326217)) (node (node (lf 85837127663781805736230924) (lf 112162668904506) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128657491869899) (lf 8855473099850629562452) (lf 128657491869899) (lf 128657491869899)) (node (lf 1621357445551800420) (lf 8781388851895389683734) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211591)) (node (node (lf 58827831894059) (lf 7527091331768779194412) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 138002266234954) (lf 1761367) (lf 1761367)) (lf 131957436235982) (lf 3391859))) (node (node (node (lf 1695889) (lf 112160655638556) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 125356405981236) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1121531563521933528)) (node (node (lf 1677893641) (lf 9150593952646429409308) (lf 1677893641) (lf 1677893641)) (node (lf 14295867589) (lf 131953878499386) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (lf 3293463)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (node (lf 1062962225558880396) (lf 8855473100950141190230) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076801067) (lf 999906875724660804) (lf 61030076801067) (lf 61030076801067)) (lf 3293521)) (node (node (lf 90673421238059478307651620) (lf 7896161321232462676012) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 666609718516678668) (lf 122610110881943) (lf 122610110881943)) (lf 9445818464107210014896) (lf 3473789))) (node (node (node (lf 96766755176584) (lf 9150359765465805717532) (lf 96766755176584) (lf 96766755176584)) (node (lf 33539064422427) (lf 8043735279319965663286) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305045) (lf 1130500274902138922) (lf 15101305045) (lf 15101305045)) (lf 14020074998952721350716)) (node (node (lf 32437539397651) (lf 117659287601196) (lf 32437539397651) (lf 32437539397651)) (node (lf 15637995717) (lf 9150593979034708475980) (lf 15637995717) (lf 15637995717)) (node (lf 9003074085041039229124) (lf 6051198665889813790732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227943)) (node (node (lf 1400997) (lf 1785946) (lf 1400997) (lf 1400997)) (node (lf 16040714443) (lf 136354072559706) (lf 16040714443) (lf 16040714443)) (lf 7315742765) (lf 3277151)) (node (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 1130525561656688652) (lf 53332287348821) (lf 53332287348821)) (lf 679987) (lf 123155503644696)))) (node (node (node (node (lf 145136608681988) (lf 8634031073187070640152) (lf 145136608681988) (lf 145136608681988)) (node (lf 3691421747) (lf 8043699249423435006004) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 1130525562327777302) (lf 136904298930389) (lf 136904298930389)) (lf 958549)) (node (node (lf 98966516727957) (lf 9150404801462079504412) (lf 98966516727957) (lf 98966516727957)) (node (lf 11732412989545260630046) (lf 8634112154473037873206) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245099727) (lf 1130534361105285182) (lf 122610245099727) (lf 122610245099727)) (lf 3227907)) (node (node (lf 18143888236565) (lf 102266795671606) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979607107) (lf 8634058127770183745620) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143297191) (lf 8191048004439824875540) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 56628540203047) (lf 1966192) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933972254741) (lf 128658296356966) (lf 48933972254741) (lf 48933972254741)) (lf 62129856929839) (lf 3506539))) (node (node (node (lf 94568470151309) (lf 9150611964845915668504) (lf 94568470151309) (lf 94568470151309)) (node (lf 134152566751396) (lf 117659824472116) (lf 134152566751396) (lf 134152566751396)) (node (lf 104576584825608357357961290) (lf 138000118136864) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577781975)) (node (node (lf 117658348617879) (lf 8265096193911231774748) (lf 117658348617879) (lf 117658348617879)) (node (lf 5033730115) (lf 8412697184591615311930) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 1130534362850115672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260685)) (node (node (lf 120956816408724) (lf 125356808634426) (lf 120956816408724) (lf 120956816408724)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 972885277557686304) (lf 136905372803303) (lf 136905372803303)) (lf 3342663)) (node (node (lf 1342130966965370923) (lf 8633895976193365557292) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 52232641470535) (lf 137997836353544) (lf 52232641470535) (lf 52232641470535)) (lf 62129856913489) (lf 3252619))) (node (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 131953475846196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869901) (lf 1130525563267301412) (lf 6241869901) (lf 6241869901)) (lf 1007707)) (node (node (lf 5972893705) (lf 9150611967044938924060) (lf 5972893705) (lf 5972893705)) (node (lf 125358554316997) (lf 8412670172889455689804) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772475619) (lf 972852292208558088) (lf 15772475619) (lf 15772475619)) (lf 3244315)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (node (lf 5436465227) (lf 9150666042126304673878) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609002) (lf 1071975465952673872) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424597)) (node (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976631447) (lf 1130485979237498892) (lf 122609976631447) (lf 122609976631447)) (lf 1153054011597586608) (lf 85772107743256))) (node (node (node (lf 3422740499) (lf 7527082315773431414812) (lf 3422740499) (lf 3422740499)) (node (lf 32439015923739) (lf 8634031089679745056822) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 138000118448170) (lf 14832803997) (lf 14832803997)) (lf 2105589)) (node (node (lf 50031738740763) (lf 128654404042796) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637995657) (lf 9150611993433217990732) (lf 15637995657) (lf 15637995657)) (node (lf 9003074085041038983332) (lf 7010429357724455305228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195179)) (node (node (lf 1466535) (lf 131956428636256) (lf 1466535) (lf 1466535)) (node (lf 1071978770998051014) (lf 125359358771296) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7315693645) (lf 3440993)) (node (node (lf 4228243499) (lf 131952938975276) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 1103473178103300116) (lf 53332287348761) (lf 53332287348761)) (lf 2007267) (lf 1245208))))) (node (node (node (node (node (lf 548869) (lf 98966247473176) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 100067638165556) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1130488178931875862) (lf 66526963769369) (lf 66526963769369)) (lf 2023635)) (node (node (lf 29139004497941) (lf 8486313007608072929308) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078634) (lf 9150548930943806783542) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034767) (lf 1130512369932877872) (lf 53332690034767) (lf 53332690034767)) (lf 1153058959936815324)) (node (node (lf 10404369013426501148690) (lf 112162266251316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 127557845958852) (lf 8855491109851092566092) (lf 127557845958852) (lf 127557845958852)) (node (lf 57731273252903) (lf 7969660049559096819724) (lf 57731273252903) (lf 57731273252903)) (lf 3178801)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 9150666047623862812768) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 15906726093) (lf 3424613))) (node (node (node (lf 1155085) (lf 9150548914451132366872) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 9150503893848021368884) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 1130496975293464602) (lf 16711950553) (lf 16711950553)) (lf 2007221)) (node (node (lf 47832447000599) (lf 8633913981795782049820) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 1008928926708908190) (lf 1130525565549002822) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 33537051025421) (lf 123157516910646) (lf 33537051025421) (lf 33537051025421)) (node (lf 120410416455883) (lf 9150593983432754987092) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 8191327227616722354196) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277119)) (node (node (lf 1324114369164197927) (lf 8264952087519248678956) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117112149942421) (lf 136355146301546) (lf 117112149942421) (lf 117112149942421)) (lf 132507192090831) (lf 3309935))) (node (node (node (lf 253969) (lf 128653061865496) (lf 253969) (lf 253969)) (node (lf 3691405335) (lf 8634085131775761973300) (lf 3691405335) (lf 3691405335)) (node (lf 122610245066955) (lf 16844980256) (lf 122610245066955) (lf 122610245066955)) (lf 8121147481)) (node (node (lf 1677910037) (lf 116558702215196) (lf 1677910037) (lf 1677910037)) (node (lf 46734412128323) (lf 123157785346106) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214564942040) (lf 7305577260705321746440) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260687)) (node (node (lf 2214846487) (lf 116561923440716) (lf 2214846487) (lf 2214846487)) (node (lf 100344827939107644646129676) (lf 8412724221582542372950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16712016101) (lf 8781623046772594769956) (lf 16712016101) (lf 16712016101)) (lf 3375437)) (node (node (lf 128655344107691) (lf 8043699245025388494892) (lf 128655344107691) (lf 128655344107691)) (node (lf 103367511432038939215151174) (lf 1130514566271811592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13577312605488510992464) (lf 3506553))) (node (node (node (lf 5435957257) (lf 6641602571436743295004) (lf 5435957257) (lf 5435957257)) (node (lf 8120623157) (lf 7822338321638029361206) (lf 8120623157) (lf 8120623157)) (node (lf 6241820749) (lf 1130507971215212582) (lf 6241820749) (lf 6241820749)) (lf 1007725)) (node (node (lf 84122707067016) (lf 131951865233436) (lf 84122707067016) (lf 84122707067016)) (node (lf 12027736550504854511682) (lf 8634040108973627719756) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731139018789) (lf 8781397851398063046664) (lf 57731139018789) (lf 57731139018789)) (lf 3211553)) (node (node (lf 53328528793629) (lf 128657222615126) (lf 53328528793629) (lf 53328528793629)) (node (lf 6375989323) (lf 123159932829786) (lf 6375989323) (lf 6375989323)) (lf 9224444023324234498218) (lf 3424599)) (node (node (lf 130304007577741) (lf 8634085127377715462188) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571270) (lf 1130494775330652172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974947) (lf 94568200896536)))) (node (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 1369155862660497424) (lf 8264979113515059462196) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441764505) (lf 1130496975025029142) (lf 119311441764505) (lf 119311441764505)) (lf 2056371)) (node (node (lf 46731190509573) (lf 98966515908636) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094124085) (lf 8634058111277509328950) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393488019486) (lf 1130531061630828592) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 17248952545)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (node (lf 127557845958792) (lf 136353133035596) (lf 127557845958792) (lf 127557845958792)) (node (lf 108203214782563847118798886) (lf 7969732107153134878732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326257)) (node (node (lf 1315106069726666756) (lf 131956831289446) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6107619411) (lf 126459138850916) (lf 6107619411) (lf 6107619411)) (lf 16175177901) (lf 3457383))) (node (node (node (lf 9887797112474236461060) (lf 8412724187497681911832) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1532083) (lf 8412670159695316156468) (lf 1532083) (lf 1532083)) (node (lf 9150593986187843240088) (lf 1130514567479771162) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 8121147447)) (node (node (lf 10256777044239291973655) (lf 8265060165114212745244) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 17248542897) (lf 8634031091878768312378) (lf 17248542897) (lf 17248542897)) (node (lf 53332690051153) (lf 1130525565817438282) (lf 53332690051153) (lf 53332690051153)) (lf 3227913)) (node (node (lf 85837127663781805736280084) (lf 131953610063926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128656686547147) (lf 8855464092651374805076) (lf 128656686547147) (lf 128656686547147)) (node (lf 66527500755045) (lf 972859988789952534) (lf 66527500755045) (lf 66527500755045)) (lf 3195205)) (node (node (lf 32438747504683) (lf 9150395803058917769260) (lf 32438747504683) (lf 32438747504683)) (node (lf 9002984002601856041108) (lf 16845283360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 131957436268774) (lf 3457393))) (node (node (node (lf 647215) (lf 98966515908636) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 8634103146174271488052) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130494776941264932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445854497302812360920)) (node (node (lf 1677910025) (lf 8634058096983858167836) (lf 1677910025) (lf 1677910025)) (node (lf 55531042021381) (lf 126456320278586) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859683) (lf 6124994647185017716744) (lf 1859683) (lf 1859683)) (lf 3162391)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 130305886871693) (lf 8486529212276024311894) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030211084363) (lf 8560262121186212380714) (lf 61030211084363) (lf 61030211084363)) (lf 3211601)) (node (node (lf 24741897609229) (lf 8855355984270085161004) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 1130525561388253192) (lf 119311441748167) (lf 119311441748167)) (lf 132507057856689) (lf 3391869))) (node (node (node (lf 9731940489) (lf 8412490002516081475612) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8633995060882726027318) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1130522264866586662) (lf 14832853205) (lf 14832853205)) (lf 893021)) (node (node (lf 118757524668552) (lf 102266124582956) (lf 118757524668552) (lf 118757524668552)) (node (lf 127008023109831) (lf 8634058123372137234508) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 5534689831825006821388) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3260709)) (node (node (lf 10625756950164884652048) (lf 128657491050586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (lf 7584194667) (lf 3473755)) (node (node (lf 1062944631225090188) (lf 9150611975841031946284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061472918) (lf 1130514566540247052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007667) (lf 112160387203096)))) (node (node (node (node (lf 1122313) (lf 7896161310237346398232) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 8855274923874838855732) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 1130514567211335702) (lf 14564384921) (lf 14564384921)) (lf 9224480056518695862450)) (node (node (lf 117108525703317) (lf 8264961085922410414108) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074909) (lf 123157516910646) (lf 4094074909) (lf 4094074909)) (node (lf 123710025195679) (lf 1130514569895690302) (lf 123710025195679) (lf 123710025195679)) (lf 3187075)) (node (node (lf 119859250954395) (lf 131953475846196) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829040083011) (lf 9150548947436481200212) (lf 58829040083011) (lf 58829040083011)) (node (lf 128108608413863) (lf 6124994653782087483412) (lf 128108608413863) (lf 128108608413863)) (lf 3506485)) (node (node (lf 125906229502117) (lf 136355146301546) (lf 125906229502117) (lf 125906229502117)) (node (lf 119861130461395) (lf 131956697071716) (lf 119861130461395) (lf 119861130461395)) (lf 8855504637150434525356) (lf 3391851))) (node (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074901) (lf 116560312827956) (lf 4094074901) (lf 4094074901)) (node (lf 52232909905947) (lf 1130534358689366042) (lf 52232909905947) (lf 52232909905947)) (lf 16712130791)) (node (node (lf 118209782161559) (lf 9150503880653881835548) (lf 118209782161559) (lf 118209782161559)) (node (lf 17181425840) (lf 8265105217603160948794) (lf 17181425840) (lf 17181425840)) (node (lf 53332689952801) (lf 138004682096720) (lf 53332689952801) (lf 53332689952801)) (lf 3178765)) (node (node (lf 86322065875085) (lf 116560715481146) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679437) (lf 126458065109076) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 8191102048734865047574) (lf 132506789404901) (lf 132506789404901)) (lf 3227975)) (node (node (lf 1342104577880981547) (lf 7822239236948668891180) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 52232775721031) (lf 1130480481410842632) (lf 52232775721031) (lf 52232775721031)) (lf 131407344877774) (lf 3424627))) (node (node (node (lf 1695903) (lf 116558702215196) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 126455917625396) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1130512369127571492) (lf 1810525) (lf 1810525)) (lf 1153058410180968664)) (node (node (lf 2214797321) (lf 123155772080156) (lf 2214797321) (lf 2214797321)) (node (lf 15369609413) (lf 136351925076026) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 8559964864919107715080) (lf 15504023779) (lf 15504023779)) (lf 3326231)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (node (lf 1062970472097464460) (lf 126458199326806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030076604459) (lf 8191327254005001420868) (lf 61030076604459) (lf 61030076604459)) (lf 3342673)) (node (node (lf 90673421238059478307651596) (lf 8265096202707324796972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804250415303) (lf 1103463281961631756) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367919587504) (lf 3506557))) (node (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 8265096208204882935862) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 1130507971483648042) (lf 15101305037) (lf 15101305037)) (lf 2105595)) (node (node (lf 50029725442067) (lf 123156845821996) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277897) (lf 123158993305676) (lf 13356277897) (lf 13356277897)) (node (lf 9003074085041039229092) (lf 6124985642184786214924) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260711)) (node (node (lf 1466533) (lf 125359358771296) (lf 1466533) (lf 1466533)) (node (lf 14966972615) (lf 8486529217773582450784) (lf 14966972615) (lf 14966972615)) (lf 7584194661) (lf 3318163)) (node (node (lf 4228259887) (lf 9150638997438796218412) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 1130534357749841932) (lf 66526426882133) (lf 66526426882133)) (lf 111830139851395718072385586) (lf 126454038577176)))) (node (node (node (node (lf 145137145552900) (lf 9150539907251877609496) (lf 145137145552900) (lf 145137145552900)) (node (lf 3959857203) (lf 8265060178308352278580) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 1130534358420930582) (lf 123709622493337) (lf 123709622493337)) (lf 958517)) (node (node (lf 116558702772373) (lf 100066027552796) (lf 116558702772373) (lf 116558702772373)) (node (lf 1432179320012783646) (lf 126456051843126) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 122610245099679) (lf 1044942873944719428) (lf 122610245099679) (lf 122610245099679)) (lf 3252619)) (node (node (lf 18143888236557) (lf 112162400469046) (lf 18143888236557) (lf 18143888236557)) (node (lf 12175256455500821782594) (lf 9150566961834990714964) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 9076870068535266394310) (lf 81369229426708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 161631833538599) (lf 2031736) (lf 161631833538599) (lf 161631833538599)) (node (lf 102762974726248130400632900) (lf 131956831289446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13503521126143666995278) (lf 3539307))) (node (node (node (lf 112160656195725) (lf 125354526933016) (lf 112160656195725) (lf 112160656195725)) (node (lf 134152566751380) (lf 8412697181293080428596) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357961242) (lf 138000520839200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577781943)) (node (node (lf 117659959230615) (lf 8412670146501176623132) (lf 117659959230615) (lf 117659959230615)) (node (lf 5033746499) (lf 119859250413626) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 1130534363252768862) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3293453)) (node (node (lf 120956816408716) (lf 126456320278586) (lf 120956816408716) (lf 120956816408716)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 999906875724562464) (lf 16175145191) (lf 16175145191)) (lf 3162443)) (node (node (lf 12550774955) (lf 100067101294636) (lf 12550774955) (lf 12550774955)) (node (lf 47834326425623) (lf 1130493675550572552) (lf 47834326425623) (lf 47834326425623)) (lf 62129856913457) (lf 3408249))) (node (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 1107986125593821334) (lf 136351522422836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869853) (lf 1044925281758674980) (lf 6241869853) (lf 6241869853)) (lf 1007675)) (node (node (lf 84122774184073) (lf 125354795368476) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 8634031101774372962380) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 999873890375434248) (lf 1892579) (lf 1892579)) (lf 3440925)) (node (node (lf 12819095703) (lf 1736788) (lf 12819095703) (lf 12819095703)) (node (lf 5436465223) (lf 131955757547606) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261412394) (lf 8560289168072744091736) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473749)) (node (node (lf 97318390292621) (lf 8265105209906579554348) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211661586583) (lf 1130488178260787212) (lf 118211661586583) (lf 118211661586583)) (lf 974965) (lf 6715317487938654404632))) (node (node (node (lf 5570256915) (lf 7822230220953321111580) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 9150539923744552026166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832738461) (lf 1130522265135022122) (lf 14832738461) (lf 14832738461)) (lf 2105581)) (node (node (lf 50031738707987) (lf 131952938975276) (lf 50031738707987) (lf 50031738707987)) (node (lf 15638143173) (lf 125358016593996) (lf 15638143173) (lf 15638143173)) (node (lf 1892455) (lf 7231790286609372577804) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 1859751) (lf 136354475212896) (lf 1859751) (lf 1859751)) (node (lf 62128917192781) (lf 126458870415456) (lf 62128917192781) (lf 62128917192781)) (lf 7315693613) (lf 3490145)) (node (node (lf 7449468971) (lf 136350985551916) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 1103486372243030036) (lf 66526426882073) (lf 66526426882073)) (lf 2007251) (lf 8633850929201975492632))))) (node (node (node (node (node (lf 548883) (lf 7822239225953552613400) (lf 548883) (lf 548883)) (node (lf 1369121227842879504) (lf 7527109350565335220276) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709622509781) (lf 137998775877654) (lf 123709622509781) (lf 123709622509781)) (lf 2023603)) (node (node (lf 46731190542357) (lf 8633886960198017777692) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 117659958689846) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034719) (lf 1130514568956166192) (lf 53332690034719) (lf 53332690034719)) (lf 17249018097)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (node (lf 118760544960648) (lf 9150639015030982262860) (lf 118760544960648) (lf 118760544960648)) (node (lf 61029808365639) (lf 8191020978444014092300) (lf 61029808365639) (lf 61029808365639)) (lf 3211569)) (node (node (lf 55528894341157) (lf 136354743648356) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (lf 15906726061) (lf 3457381))) (node (node (node (lf 42333143932933) (lf 117657945423896) (lf 42333143932933) (lf 42333143932933)) (node (lf 1482931) (lf 112162266251316) (lf 1482931) (lf 1482931)) (node (lf 15101272217) (lf 1130500273828397082) (lf 15101272217) (lf 15101272217)) (lf 2023543)) (node (node (lf 47830836371475) (lf 8855274910680699322396) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819292319) (lf 112162668904506) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926440472734) (lf 1130534361642156102) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 18143888187405) (lf 125356540198966) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206509478091) (lf 123159530176596) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 738672804677025814) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309887)) (node (node (lf 15503646887) (lf 8412526040109193527340) (lf 15503646887) (lf 15503646887)) (node (lf 119311307415701) (lf 136355548954736) (lf 119311307415701) (lf 119311307415701)) (lf 132507192058063) (lf 3342703))) (node (node (node (lf 647185) (lf 131951596797976) (lf 647185) (lf 647185)) (node (lf 4228309031) (lf 9150593965840568942644) (lf 4228309031) (lf 4228309031)) (node (lf 122610245001371) (lf 138003205521440) (lf 122610245001371) (lf 122610245001371)) (lf 8121032793)) (node (node (lf 18143619768329) (lf 117658213859356) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042021443) (lf 8855464078357723643962) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589668572) (lf 8781316786604770230280) (lf 140752589668572) (lf 140752589668572)) (lf 3293455)) (node (node (lf 4228128799) (lf 117661435084876) (lf 4228128799) (lf 4228128799)) (node (lf 100344827939109294114897932) (lf 8855446079352376918102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081641) (lf 8191210143922015158310) (lf 16712081641) (lf 16712081641)) (lf 3457357)) (node (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 137997836746760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13577312605488510992432) (lf 3187075))) (node (node (node (lf 3288604689) (lf 6715389547731715719196) (lf 3288604689) (lf 3288604689)) (node (lf 8120623129) (lf 8265060179407863906358) (lf 8120623129) (lf 8120623129)) (node (lf 6241820701) (lf 1130512369261789222) (lf 6241820701) (lf 6241820701)) (lf 1007709)) (node (node (lf 972861642219094152) (lf 136349911810076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14430101703) (lf 8855401037858544992332) (lf 14430101703) (lf 14430101703)) (node (lf 59930162274341) (lf 8781541966586139164680) (lf 59930162274341) (lf 59930162274341)) (lf 3244321)) (node (node (lf 53328528777241) (lf 131955757547606) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731147) (lf 125358956118106) (lf 7449731147) (lf 7449731147)) (lf 9224435015574619766954) (lf 3359067)) (node (node (lf 792728653582860428) (lf 123156845821996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191327264458147414166) (lf 1130496974353940492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974931) (lf 98966247473176)))) (node (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (node (lf 11879686289) (lf 8412553066105004310580) (lf 11879686289) (lf 11879686289)) (node (lf 15101272279) (lf 1130500273559961622) (lf 15101272279) (lf 15101272279)) (lf 1859795)) (node (node (lf 46732801187861) (lf 6863008536317934354460) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 119858981978166) (lf 4094124077) (lf 4094124077)) (node (lf 12913148743045081579550) (lf 1130534360165761072) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 2105585)) (node (node (lf 102265185861787) (lf 125356405981236) (lf 102265185861787) (lf 102265185861787)) (node (lf 127557845942408) (lf 8265105231896812109908) (lf 127557845942408) (lf 127557845942408)) (node (lf 131407277777095) (lf 8560027917512914272268) (lf 131407277777095) (lf 131407277777095)) (lf 3391797)) (node (node (lf 12148121765) (lf 136354877866086) (lf 12148121765) (lf 12148121765)) (node (lf 14430150867) (lf 8855491123045232099428) (lf 14430150867) (lf 14430150867)) (lf 15906676941) (lf 3211625))) (node (node (node (lf 9887797121270329483268) (lf 8634085116382599184408) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1482805) (lf 8634031088580233429044) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 137999044706330) (lf 1794139) (lf 1794139)) (lf 7986798679)) (node (node (lf 10256777044239291965458) (lf 8412634117704157593628) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1556656) (lf 8855392020763685584954) (lf 1556656) (lf 1556656)) (node (lf 53332690051105) (lf 1130534361910591562) (lf 53332690051105) (lf 53332690051105)) (lf 3260681)) (node (node (lf 85837127663781805736280076) (lf 136351656640566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173398221003) (lf 125358553464916) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642343) (lf 999881586956828694) (lf 66528037642343) (lf 66528037642343)) (lf 3227973)) (node (node (lf 58827026571307) (lf 98967589650476) (lf 58827026571307) (lf 58827026571307)) (node (lf 9003002017000365523092) (lf 138000118751274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1080995317913796814) (lf 3482023))) (node (node (node (lf 1216014783430770704) (lf 100066027552796) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015642841239) (lf 8855464075059188760628) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 1130496975964553252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058410315284712)) (node (node (lf 48929945346057) (lf 119857237147676) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953868503918561476612) (lf 9150639005135377612858) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (lf 3227927)) (node (node (lf 6375596059) (lf 1671244) (lf 6375596059) (lf 6375596059)) (node (lf 1062970472097464516) (lf 125358687682646) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61030211084331) (lf 8781623050071129653290) (lf 61030211084331) (lf 61030211084331)) (lf 3244369)) (node (node (lf 33538393350181) (lf 9150503889449974857772) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (lf 141303419314353) (lf 3416479))) (node (node (node (lf 11879456909) (lf 8486276978811053899804) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399019) (lf 112162400469046) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832853197) (lf 1130525563401519142) (lf 14832853197) (lf 14832853197)) (lf 892989)) (node (node (lf 1269787) (lf 112161729380396) (lf 1269787) (lf 1269787)) (node (lf 126458200178887) (lf 119860458373196) (lf 126458200178887) (lf 126458200178887)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309861)) (node (node (lf 10625756950164884619280) (lf 131956025983066) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893198023) (lf 128657491050586) (lf 13893198023) (lf 13893198023)) (lf 7315742821) (lf 3490139)) (node (node (lf 1062946280693858444) (lf 125355869110316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 137998105182220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 811091) (lf 116558433779736)))) (node (node (node (node (lf 1188963496839159812) (lf 8265096191712208519192) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131953275011216) (lf 102266661453876) (lf 131953275011216) (lf 131953275011216)) (node (lf 136903762043033) (lf 137998776270870) (lf 136903762043033) (lf 136903762043033)) (lf 991349)) (node (node (lf 117110136316053) (lf 8412535038512355262492) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009373) (lf 8634103147273783115830) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 138001460625470) (lf 123710025162959) (lf 123710025162959)) (lf 3195139)) (node (node (lf 119859250970779) (lf 136351522422836) (lf 119859250970779) (lf 119859250970779)) (node (lf 58829979623499) (lf 117661971955796) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 7305586274501646270484) (lf 131407143526599) (lf 131407143526599)) (lf 3522869)) (node (node (lf 125356406571173) (lf 1917034) (lf 125356406571173) (lf 125356406571173)) (node (lf 1744981) (lf 136354743648356) (lf 1744981) (lf 1744981)) (lf 1957999) (lf 3441003))) (node (node (node (lf 112711552868493) (lf 8634103130781108699160) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 8634040095779488186420) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 137999715434528) (lf 52232909840411) (lf 52232909840411)) (lf 16712130775)) (node (node (lf 118209782210711) (lf 112160655638556) (lf 118209782210711) (lf 118209782210711)) (node (lf 2097328) (lf 9150548933142830039098) (lf 2097328) (lf 2097328)) (node (lf 53332555735073) (lf 1130525566756962392) (lf 53332555735073) (lf 53332555735073)) (lf 3195149)) (node (node (lf 121506572230805) (lf 117660227125306) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388921925) (lf 8855491114249139077204) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 8191210135125922136086) (lf 136904835916005) (lf 136904835916005)) (lf 3260743)) (node (node (lf 1342130966160048171) (lf 8264961094718503436332) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 52232775720983) (lf 1130485978969063432) (lf 52232775720983) (lf 52232775720983)) (lf 1974385) (lf 3473779))) (node (node (node (lf 13825720464) (lf 117658213859356) (lf 13825720464) (lf 13825720464)) (node (lf 855784546461073558) (lf 8855491096656953032756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321755) (lf 1130514568150859812) (lf 6510321755) (lf 6510321755)) (lf 2056315)) (node (node (lf 48930482233353) (lf 8486529180390187106332) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369674949) (lf 8043735291414593568844) (lf 15369674949) (lf 15369674949)) (node (lf 15772459235) (lf 8781325793804024987656) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 10671579287) (lf 126458065109076) (lf 10671579287) (lf 10671579287)) (node (lf 1062970472097415308) (lf 8855491115348650704982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 58830516477995) (lf 972888576092667978) (lf 58830516477995) (lf 58830516477995)) (lf 3375445)) (node (node (lf 90673421238057828838834188) (lf 8412670155297269645356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441649815) (lf 666609718919331852) (lf 119311441649815) (lf 119311441649815)) (lf 1153054011731837104) (lf 3539325))) (node (node (node (lf 1812111379) (lf 6715425576528734748700) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115739) (lf 8412670160794827784246) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304989) (lf 1130512369530224682) (lf 15101304989) (lf 15101304989)) (lf 2056429)) (node (node (lf 50031738724379) (lf 125355869110316) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638143175) (lf 8634103159368411021388) (lf 15638143175) (lf 15638143175)) (node (lf 9003056068993060733092) (lf 6272559594774731063308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309863)) (node (node (lf 1859749) (lf 126458870415456) (lf 1859749) (lf 1859749)) (node (lf 16040714439) (lf 8634103170363527299168) (lf 16040714439) (lf 16040714439)) (lf 7584194637) (lf 3342687)) (node (node (lf 7449485359) (lf 128654404042796) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 1130488178797658132) (lf 48934106603545) (lf 48934106603545)) (lf 2023669) (lf 128653061865496)))) (node (node (node (node (lf 145137145610249) (lf 116558433779736) (lf 145137145610249) (lf 145137145610249)) (node (lf 3959873587) (lf 8412634130898297126964) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 137999044313114) (lf 16711885013) (lf 16711885013)) (lf 2040053)) (node (node (lf 116560313385109) (lf 7822257242551085383708) (lf 116560313385109) (lf 116560313385109)) (node (lf 1432179319744348190) (lf 128655075131446) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1008928926708973774) (lf 1130534361507938372) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260675)) (node (node (lf 33537319477275) (lf 116560447045686) (lf 33537319477275) (lf 33537319477275)) (node (lf 12175328513094859710530) (lf 119860995244116) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 9076870068535266394278) (lf 999880487445200916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506491)) (node (node (lf 161635054764071) (lf 6862999537914772619308) (lf 161635054764071) (lf 161635054764071)) (node (lf 102762974726248130400632852) (lf 136354877866086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13503521126143398363182) (lf 3162479))) (node (node (node (lf 112161729937549) (lf 126454038577176) (lf 112161729937549) (lf 112161729937549)) (node (lf 1098977826827436180) (lf 8634058110177997701172) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 104576584816600607743361050) (lf 138001460477984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 16577650871)) (node (node (lf 963870386419859607) (lf 8486457122796149047324) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 5570617411) (lf 8412724206189379584058) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600452128) (lf 1130534363923857512) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162383)) (node (node (lf 120956816359564) (lf 128655343566906) (lf 120956816359564) (lf 120956816359564)) (node (lf 51132458639373) (lf 136353669906516) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016103) (lf 1071975465952673824) (lf 16712016103) (lf 16712016103)) (lf 3195211)) (node (node (lf 15772000427) (lf 8486340038001930223660) (lf 15772000427) (lf 15772000427)) (node (lf 65427317907527) (lf 1130494775062216712) (lf 65427317907527) (lf 65427317907527)) (lf 62129856716849) (lf 3424633))) (node (node (node (lf 5435957261) (lf 126454307012636) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220062870) (lf 8412553067204515938358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (lf 2056427)) (node (node (lf 119307280507029) (lf 8855473069064303984668) (lf 119307280507029) (lf 119307280507029)) (node (lf 1468220762757849154) (lf 8855392030659290234956) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1925347) (lf 1044909887320227848) (lf 1925347) (lf 1925347)) (lf 3490077)) (node (node (lf 14966579351) (lf 123159664394326) (lf 14966579351) (lf 14966579351)) (node (lf 6376005711) (lf 136353804124246) (lf 6376005711) (lf 6376005711)) (node (lf 109412288167125515646877738) (lf 8781695132953935151192) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490133)) (node (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068487) (lf 137998104789004) (lf 135804653068487) (lf 135804653068487)) (lf 958563) (lf 8412417942723020161048))) (node (node (node (lf 1220629) (lf 7896017197248293535772) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 116560447045686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8265136760400524181660) (lf 1130525563669954602) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2105565)) (node (node (lf 10404224882845128286226) (lf 1409068) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 14564237449) (lf 8634112166567665778764) (lf 14564237449) (lf 14564237449)) (node (lf 57731273482311) (lf 7305577262904345001996) (lf 57731273482311) (lf 57731273482311)) (lf 3309867)) (node (node (lf 1466539) (lf 1835104) (lf 1466539) (lf 1466539)) (node (lf 12396644407632502292496) (lf 8855491120846208843872) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7315497005) (lf 3514795)) (node (node (lf 4228243495) (lf 7896026217641687826484) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1103490770289606676) (lf 66526963769429) (lf 66526963769429)) (lf 2007219) (lf 94568200896536))))) (node (node (node (node (node (lf 141841429315588) (lf 7896026202248525037592) (lf 141841429315588) (lf 141841429315588)) (node (lf 11216124826914795126800) (lf 7822257255745224917044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384981) (lf 1130493676490096662) (lf 14564384981) (lf 14564384981)) (lf 2056419)) (node (node (lf 46732801155093) (lf 8855247889082935050268) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126002723126591642) (lf 8265123229802647207990) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105784551419033653416149022) (lf 138000521101360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249018081)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (node (lf 127556637982856) (lf 128656551526476) (lf 127556637982856) (lf 127556637982856)) (node (lf 65428391780423) (lf 8559955859918876213260) (lf 65428391780423) (lf 65428391780423)) (lf 3244337)) (node (node (lf 55528894275589) (lf 1867876) (lf 55528894275589) (lf 55528894275589)) (node (lf 5839167571) (lf 136354475212896) (lf 5839167571) (lf 5839167571)) (lf 16175177957) (lf 3506533))) (node (node (node (lf 42334217805837) (lf 8634058094784834912280) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 8043735278220454035508) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930329) (lf 1130507970409906202) (lf 136904298930329) (lf 136904298930329)) (lf 8121147495)) (node (node (lf 10256632915856673923090) (lf 102265050841116) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 105015911309471) (lf 8043735281518988918842) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 138002265931850) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178761)) (node (node (lf 33537319477269) (lf 126456051843126) (lf 33537319477269) (lf 33537319477269)) (node (lf 129207314784459) (lf 8486529211176512684116) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 747680004065984534) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 15436529831) (lf 8486313016404165951532) (lf 15436529831) (lf 15436529831)) (node (lf 9003002018649834406084) (lf 134700107522068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 131407411994831) (lf 3375473))) (node (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (node (lf 4228309015) (lf 123157382692916) (lf 4228309015) (lf 4228309015)) (node (lf 120410684874907) (lf 138003608223776) (lf 120410684874907) (lf 120410684874907)) (lf 13872496543863466164312)) (node (node (lf 2214797335) (lf 8265123215508996046876) (lf 2214797335) (lf 2214797335)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668568) (lf 675614713043927048) (lf 140752589668568) (lf 140752589668568)) (lf 3326223)) (node (node (lf 6375612447) (lf 125358016593996) (lf 6375612447) (lf 6375612447)) (node (lf 121509793849541) (lf 9150593984532266614870) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621465828) (lf 8191327237512327004198) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490125)) (node (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511405016791359471638) (lf 1103500665089097736) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13577312604388730732592) (lf 3219847))) (node (node (node (lf 5436088337) (lf 7527046286976412385308) (lf 5436088337) (lf 5436088337)) (node (lf 8120606745) (lf 8412634131997808754742) (lf 8120606745) (lf 8120606745)) (node (lf 6241755165) (lf 1130514568285077542) (lf 6241755165) (lf 6241755165)) (lf 1007677)) (node (node (lf 118757524684948) (lf 98967589650476) (lf 118757524684948) (lf 118757524684948)) (node (lf 15503843527) (lf 117661435084876) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280644) (lf 8191327221019652587528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 10625473221738958618640) (lf 1753174) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6375989319) (lf 8634112174264247173210) (lf 6375989319) (lf 6375989319)) (lf 9224444022773874507946) (lf 3391835)) (node (node (lf 1062946280693907620) (lf 8634103141776224976940) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 1130507969470382092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007715) (lf 100065759117336)))) (node (node (node (node (lf 2483134469) (lf 8633995044390051610648) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 8486340042399976734772) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509721) (lf 1130507970141470742) (lf 123709622509721) (lf 123709622509721)) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 7527091322972686172188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094124061) (lf 8634085132875273601078) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 1130511271360757822) (lf 123710025195735) (lf 123710025195735)) (lf 2105569)) (node (node (lf 119857371906203) (lf 126455917625396) (lf 119857371906203) (lf 119857371906203)) (node (lf 1663051) (lf 8634040113371674230868) (lf 1663051) (lf 1663051)) (node (lf 131407277777063) (lf 972854491232206860) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)) (node (node (lf 15369347237) (lf 1884262) (lf 15369347237) (lf 15369347237)) (node (lf 14698586323) (lf 9150639028225121796196) (lf 14698586323) (lf 14698586323)) (lf 15906676909) (lf 3309929))) (node (node (node (lf 9887797121271134814221) (lf 8855446045267516456984) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 3557187605) (lf 8855392017465150701620) (lf 3557187605) (lf 3557187605)) (node (lf 52233044189211) (lf 1130525562596212762) (lf 52233044189211) (lf 52233044189211)) (lf 7986798647)) (node (node (lf 100615985504407) (lf 8486421093999130017820) (lf 100615985504407) (lf 100615985504407)) (node (lf 17181425840) (lf 9150539925943575281722) (lf 17181425840) (lf 17181425840)) (node (lf 53332690018385) (lf 138003608223824) (lf 53332690018385) (lf 53332690018385)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 1490998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128657491853515) (lf 8634112170965712289876) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642341) (lf 1044917583901622294) (lf 66528037642341) (lf 66528037642341)) (lf 3162439)) (node (node (lf 58827831877675) (lf 6863008545114027376684) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834291348) (lf 138001460928574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 131957436268750) (lf 3359091))) (node (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 9150611980239078457396) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130500274499485732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153058410315284696)) (node (node (lf 5972893719) (lf 8486511165991677591580) (lf 5972893719) (lf 5972893719)) (node (lf 11953940561512599404548) (lf 128655343566906) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181475939) (lf 7969669054559328321544) (lf 7181475939) (lf 7181475939)) (lf 3277079)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (node (lf 990904631520952460) (lf 8634112172065223917654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076801099) (lf 8781623061066245931070) (lf 61030076801099) (lf 61030076801099)) (lf 3260753)) (node (node (lf 33538124849165) (lf 112161729380396) (lf 33538124849165) (lf 33538124849165)) (node (lf 122610110881991) (lf 1130534357481406472) (lf 122610110881991) (lf 122610110881991)) (lf 1153054011731837160) (lf 3441021))) (node (node (node (lf 11879456905) (lf 8633850931400998748188) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399003) (lf 7896161326730020814902) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853149) (lf 1130534359494672422) (lf 14832853149) (lf 14832853149)) (lf 761917)) (node (node (lf 50029859676187) (lf 116559775957036) (lf 50029859676187) (lf 50029859676187)) (node (lf 14564253893) (lf 8634085144969901506636) (lf 14564253893) (lf 14564253893)) (node (lf 107598678076773038304034852) (lf 666609712812425228) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162407)) (node (node (lf 1368229) (lf 136354072559706) (lf 1368229) (lf 1368229)) (node (lf 14966972619) (lf 131956025983066) (lf 14966972619) (lf 14966972619)) (lf 7315742797) (lf 3539291)) (node (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1103500665357533196) (lf 1777753) (lf 1777753)) (lf 811059) (lf 119856968712216)))) (node (node (node (node (lf 1188963496839159812) (lf 8412670144302153367576) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1130522263792844822) (lf 15101272277) (lf 15101272277)) (lf 958565)) (node (node (lf 117110136348821) (lf 8633895967397272535068) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 125356540198966) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 1130525565012131902) (lf 123710025162911) (lf 123710025162911)) (lf 3219847)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 8265123246295321624660) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 8781325800401094754324) (lf 135805726941383) (lf 135805726941383)) (lf 3277113)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 46734814781461) (lf 8855491124144743727206) (lf 46734814781461) (lf 46734814781461)) (lf 62129856929895) (lf 3457387))) (node (node (node (lf 112711552966797) (lf 8855464059666025971736) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 9150548929844295155764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 50033349713947) (lf 137999849668640) (lf 50033349713947) (lf 50033349713947)) (lf 16712130743)) (node (node (lf 100066162573463) (lf 8043735265026314502172) (lf 100066162573463) (lf 100066162573463)) (node (lf 4765294659) (lf 117660227125306) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1044953869060997208) (lf 53332287299617) (lf 53332287299617)) (lf 3244301)) (node (node (lf 86321998758028) (lf 123157785346106) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535388921869) (lf 128657088397396) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 107757508788256) (lf 15638257893) (lf 15638257893)) (lf 3293511)) (node (node (lf 10994736881380318609451) (lf 8412535047308448284716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 48934106488855) (lf 1130488177992351752) (lf 48934106488855) (lf 48934106488855)) (lf 62129856946257) (lf 3506547))) (node (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 128654940913716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869909) (lf 972867687720615972) (lf 6241869909) (lf 6241869909)) (lf 1007723)) (node (node (lf 5972959257) (lf 8855464061865049227292) (lf 5972959257) (lf 5972959257)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 738665108095631368) (lf 1876195) (lf 1876195)) (lf 3195163)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (node (lf 1695823) (lf 128657222615126) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261609034) (lf 8560262138778398425162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391829)) (node (node (lf 90673421238059478307602444) (lf 8634031084182186917932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609976631495) (lf 1130484879725854732) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731804336) (lf 3383707))) (node (node (node (lf 1812127763) (lf 6862999529118679597084) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8486457137089800208438) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (lf 2056413)) (node (node (lf 50029859659795) (lf 126455380754476) (lf 50029859659795) (lf 50029859659795)) (node (lf 14564253833) (lf 8855464088253328293964) (lf 14564253833) (lf 14564253833)) (node (lf 9003074083391570215076) (lf 6493920523659648335884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326247)) (node (node (lf 1400999) (lf 128657893703776) (lf 1400999) (lf 1400999)) (node (lf 16040845519) (lf 8855464099248444571744) (lf 16040845519) (lf 16040845519)) (lf 7584194605) (lf 3408225)) (node (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 137998641659924) (lf 66526963769431) (lf 66526963769431)) (lf 2056437) (lf 131951596797976)))) (node (node (node (node (lf 10268844169) (lf 8265105198911463276568) (lf 10268844169) (lf 10268844169)) (node (lf 3691405331) (lf 8633995059783214399540) (lf 3691405331) (lf 3691405331)) (node (lf 14564368537) (lf 1130493676758532122) (lf 14564368537) (lf 14564368537)) (lf 2007269)) (node (node (lf 116560313417877) (lf 8043618171436002656284) (lf 116560313417877) (lf 116560313417877)) (node (lf 11732412989545260630046) (lf 131953610063926) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265145767599913156766) (lf 1130514570432561222) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3318163)) (node (node (lf 15944730714125) (lf 117659958689846) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519692063703115) (lf 8486511196778003169364) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8781695141208057757862) (lf 909808493958610964) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522875)) (node (node (lf 161635054829607) (lf 7527082324569524437036) (lf 161635054829607) (lf 161635054829607)) (node (lf 102762974726246480931749908) (lf 9150666053121420951658) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13503516619794991923246) (lf 3211631))) (node (node (node (lf 918828892453732493) (lf 8855491081263790243864) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134152566636692) (lf 119858847760436) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610379350171) (lf 138001997414432) (lf 122610379350171) (lf 122610379350171)) (lf 1117028512710705334)) (node (node (lf 117659959279767) (lf 8634031075386093895708) (lf 117659959279767) (lf 117659959279767)) (node (lf 6644359235) (lf 8634085135074296856634) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564942040) (lf 5460866824533992112136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211535)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947140) (lf 9150566962934502342742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803301) (lf 8560199067492894195748) (lf 136905372803301) (lf 136905372803301)) (lf 3244363)) (node (node (lf 129205167038635) (lf 102266124582956) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232641372183) (lf 1130496974085505032) (lf 52232641372183) (lf 52232641372183)) (lf 62129722695761) (lf 3449251))) (node (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 8633913996089433210934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 1130496976098770982) (lf 6510321741) (lf 6510321741)) (lf 2056411)) (node (node (lf 119307280507017) (lf 126454307012636) (lf 119307280507017) (lf 119307280507017)) (node (lf 1468229558850871362) (lf 9150539935839179931724) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (node (lf 7449747535) (lf 8634085152666482901082) (lf 7449747535) (lf 7449747535)) (lf 131407411765419) (lf 3359063)) (node (node (lf 97318390243469) (lf 8634058105779951190060) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 738667312957390860) (lf 122609976533143) (lf 122609976533143)) (lf 958547) (lf 8633778871607937433624))) (node (node (node (lf 46731190509587) (lf 8264952078723155656732) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178115550791936065562) (lf 8043744286519220420662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (lf 2007261)) (node (node (lf 10404368998033204142098) (lf 100067638165556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 15637979273) (lf 8855473095452583051340) (lf 15637979273) (lf 15637979273)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135)) (lf 3457325)) (node (node (lf 1859755) (lf 126459138850916) (lf 1859755) (lf 1859755)) (node (lf 12396716465226540220432) (lf 9150639026026098540640) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16175177963) (lf 3375461)) (node (node (lf 7449468967) (lf 8412535051706494795828) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 1103503964429336596) (lf 53332287332377) (lf 53332287332377)) (lf 2056439) (lf 8412526029114077249560))))))
set_option maxRecDepth 524288 in
private def p30046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd4349869f17861cdc7194ac98cc2197c32e8c2118ce154c15d8ac916ce0b7c07c86a18e72013435086c68d271bbc37a86930d3e1a9c39b8e388d371a6c71ec6c1009938ee02686bd0d821a4c34d86a70e6638e66f480189c6f1ee43994e3583ba070a719c2bb05bd38c615d83bf05c538be32f83df094d38b62a982bb086a0c82715cd99194538a603b8e051845389e6148d991855389603b8df09c471af436086930d361a9c3668e21802a0004053420984120132382c7c70e0937c66f8804c9c3f1ee43664e118d9a38363dc86c09be31b0c6c880a684131b1410487098d3e1c226f7cdef185e05446014def8292053460c4de980060b7a65ec553182532763e286ca991b002c02f80c51803005434bc04d1bd21a9a1d2c65d132906b60c289808223198432f865d02220aa4029815f02ae32ec6198331195a10d44b84111996606ac6248def049e306c0638241191a029c36586930dc2019c0888c330d2e06b464e860b0bee08e40b68167096e045c08c8cb918020e9404f411182ae044408b8166991b01dc7028c32835b312460d80c70bee317433a8607058213dc3fc82c10cee19d432f865d035a3664656834d066a251c2718cbd05f20bd407441ad9836312432f8ca5035a32e42098425093a32ec25983bf12b906b630485ff07de12dc1db8bcb07d225720d5cdf118de06b470681ab0cc2387c64681db18fe07dc7088e21055209040cd86f10f721b0402a8357009938860d581ad03b631fc0fb815f02b632ec60d8de5009a1b0434d86f10492066a70fcc6f0356071470f8ded00ca312270fce0d06ae379402a815f197537b60f88dec9bf737ec3774e1d8292029a70dc7c50ddd1a5e0d681ab03be381a0d6c67503561a5c0f58c7f17e6312402d8def1c1a05bc7028c6f186607dc08d81ad1c32030401080d3179d06b65f981ab18923814619811b0d2e31fc33a81eb02de31bc0fb805b1bde197c32e805302be056c1988cbb183632b46f28077086a06b2707c7c70dad1a5e0d58e0f03b2381462e81ab038a182c2fb823917e6003c624805b1bde19dc619813b023600a442586b5046a1a5c60086e3013203040b34e0f8cea07a40b881ec9c1b06ac1068e078ce60ad26bbc3330cbe19746cc8349194a3274659835b056e377465d836f0946129c25483b11aed377e3e2872e9bbb0d6c0a6804d0d7a1b04349869b0e921ccc1be848105b906b607f804d0dae1f1c35f41ab91fa37e463f8c491bde3774027815f02b6055c65d8c1b186637940638de71c1e198432e8ddf009a06ac0d68ace9bbf01dc7034ddd989219cc6ef8ddd1c1a0ad26efcc490182034c5e78ddf0041382e6fb86c49bbf19cc6ef4ddd9bf231fc7058ddd049e31bc0fb8241189237bc70d805702ce1b8434986ef0335386e6fc8c7f1c1637741278c6f03ee31246f78e111c3301541ab8e1782ce38560268e139bd21b82708ce0f189137767058241189237bc3398c1b018e0ad46ee80a70d961a4c3708e0d02ce383e0338cb29c1b045c0888c331bce046c0368bf28223198432f81109c1719841544e0980ee0134703c6bd0d7e1b0434986970d361b8436b86cd02d203fc24080a89c0b055c6eb4e038d361aac00e4e01818a029c0cd8dff8d9e1e843794dfd8d9637ee3e286a69bf3198432e81c29bbb01dc6ee4df7833637d634f86f48f271f343c94df38dea013434f86c49be331246f7c13f0cc2197c0a08115186537b6102804d1bd71c0c6f4c7c50d79379e08b811b00722fca6f2c65f0cba0d9c1b18de3994a36646564de18cc2013c15447ab8b8a1a8e35187aa9bbf01bc15a4ddd9bae30ca6edc8ef07e623c26ecc06f0429375e330865f0229375631e80b3045209626e9c62105a211dc1d34dd182f205ec309464f883a193a3e1c61d083a14f432546a58d4a1f0a6e7c0b304b5373601983548e1b1f343864dcb812237063118221047512f633884bd1b821f2a6e4c6371b7936ce30e86851b65371e25d8619070e1de43ac839c9b8b024430e82230475370e2a285ce9b831f343bb4d878c420e34205847901260ea2387c6711b0e1c3a6dfc635082236f63448dbb8c3a193a3d9c7b30be536e636d87598f7e1d626dbc76d0efa1c726dac7550ecb1f5c3b24db38a72192a6d8c5f30ed21efc3d94daf8eaa1d7e3eb875e9b5b198411582849b571efc3874da9842601526d3c47b006604ea6d2c63107f2028c1e24da38c0e17e46b64da188ee163416b834c9b3f160c2368327069905ce0b98d9d82e20a1a6cdc06f004136661b683309b2f188c11c4d958dde1f1438142878cc20a1a6c9c7351b231e843674d8f844608e26c6c5731b17185c2778d898ce21e0c6c3c7bf0f9d36160b981750c25360e1b783309b0318d424e4d7f8b9e35f61bb80548ca71a2432946518c6619421c0c359070135ee21186529af318743294d7785ba0df46bac72f1ae71f143a443eb86da0ca21f2c3eb0c060f925e5c6730cee1322250cbc3086a2f2a24ec4a100a612726b8c6110bf6064411c43d98b2235ba1e4c3d90792039a6b7c6090bf635b623d86829ad7116432c83150ade35a621c8d678ce21d946b2c7d70f91358e3dd87818f9a1e026b0c6710dfe1eb43e84b458cb2116418a843c9643115421d4b1196222c841f98b4496230fdc1fe8b109abf115432c8481071610e2323c6150c8d) (ReplayFast.packedGroup 6 0x3b761988caa9db704fc029865f0cba05c41988c591956002c1b28ebc981b3a740ad867305660dac76b8eb900a6197c32e8c0d074a3b6c1988e6a9db73ae409f8e9f17b6002475ec04d186b1af43e286a7003130361b58ed71d3a04fc02686bd0d821b0c3e287b90f421a9c3788771181a3b0c75e8c37188230d421a8ec5091a066c06083b1048202ea75ec36b1dae04fc0268c0d1d861b0c3d087710d7a1f1435386b30cba198476d843518ee070c74f81c51d7a2faa76dced7027e12242598c791d7219dc32f8e9f02e204ec466816502363b145f04ed982362332606ced700a6197c32e8e9d02b60dac09f804d0d861e843918331027e197c32e8d95181a324a76bc05f1d8d3a763798eb918061aec60c80530cbe19741988c13086a19dc3398c05182a131425989689be737cc0ce4c0d886a154c5b648f38ee61bd40ce472180a6197474e46bb8de605746048eb91806057c60781fd180a017c09f80530cbe197435d819d09f61c842d98c0d183614246088d9918260d9402686bd0d7e1f143e386b30df223cc6058ed584ee3b4e2a981b88e4319cc10182b28d77057c33982b302ba1bcc75c8c031812057c60781fd027e1bd43b986f10f721c8435d88f31816365613b829a91e73ae40ae8c03180a017c32e866103863a7c0e28ebd17b11bce47986f304963652768c65f0cba0d941b48ea89d9b0a5c7374ea79d4e01326cac1fd027e066c37887b90e420a7261dc1f100a619742d985af09f616d40ce8d9504151bce3798ecf188e23cc029865d1d9a07c40fb81ff187630e46248df9041e16ba766c2491d993b3e0af8c3c8f631f343d885f29d9b3b0c6208363027e066c37a87730d8a0134763c06318853b0e0298ec18cbe19741984c5181963a52627c1c5036523ce61b86f39d7204fc02986770cbe197402f80c518a2057c3798c2118da394c70388f318de313c62f8e9f17c604ec198811b18ce394621a8856989f07ec02686bd0d821f143dc86e10d9a3942479cc6d00a619dc339865d0cc216bc10781c318d2131462f84b311e624dc0d789768de70924760813f018a017c03b8e951d1e1b2c367811b0f8a1e8435386f31d8a031402f813f189e2f840b88be503ee37da628c0c500be3ae409f8ec71d9a3b0c7678c27190201dc74a8e8f0d96045c08d87c517ce1a9c00b8e8500163142767c13f1d8e3b34062805f03fa37da766cec701423ae40b080c500be04fc6108c6300ee3a547668e8f0d9a2f8c08b87b90e422fd47678c5f03f209dc14c4ec784923b1a767c1c51d3e07746308c4b03e6002c10280151cb21c1a766ceb91842031402f813f0cba198408d81671d961b9c13b87a118be1ae40e181c5001200a2765c0770dc603f2647ceb9184e01dc0508161018a017c09f80530cee197c339865d002e1a9c3e286910d96001c05483b10662127464984c905720aec64782ef19211b8e32f86d90dae1ee43e386cd0dc602a40b4c1691d930ec4254849c9d8f091c6314ec58016005275ec0091d793b06062805f1d7204fc029865d1bee1b440ff877318661bd47604ec3818a017c0f88df69d83067c75fc4fb0b653af608d8028989f031402f813f00a619746fb801503e207dc0ff800b189e067c74f84fb0b6631fa75dc4b3077e2aca75cc1571ced3ade029865d06c20d946518cbb1d6b14642d94eb38dc6059a758c00d002d394e32f865d1ca53abe1008c7e9d5b091c6394e2189660e0a6fbcdf70da31abc3688e209d570dac6f24e0d9c1a0682754cc411b3230fa753c6c31d4b1e843914c35987205c461a4e13809a384c0b64c718cc239c237ec7730df9313e627817118e13a8e0ae8ea187a202e2396c7b90e591ce639387389d3f197433081db03853a762e485ae9ae71afc0264c45809a0e0c6b986bc982f311460b4e9b84ee03f274cc0590052005c74bce590d6d3a5603b80a69d2711541c5848108753a462408b788e371f3438d4e8f80be050c0b380a70dcb387c3724e8d8d9e1e8439a82e09d171ee439982de9d130ec424e8c2e9d0f047c4704e8580da077c01c4e838ce21eec3e687ca988b311460280d51769311606680c91771305e60b8c45018a2f22740c04f004139fe15d82dc9cfb165429246a58d4a1d723b3c7cd0ecd1ef63df87bc9cf71b140264e79984e39b460747578f9a1d5a73bc673056139d61988c929ce7324c1b28c989ce3055c1544e6f8ce60aba736c1551bad39ae6118553185512862508bb69cd30aec0034e5386ce0d8c7294bf780d600e25fac04f0071047e08f8bf517ae04645ed4bf5824a046c5fa411f97ee307408f8bdc9c97392c60181411809399e09f8c390282375c6114e6580d60082731c65f0cba31dc6cc8c749cc3198432e81c3038a37b272fce0b009939763dc86f09cb71b9472cc7b90d55395e32f865d178636645e04e519ca2197c32e80a9076205b4254849d18da0efc2408c6516da36642a98c669cab03140b34e5398ce366463240ad809a38440564e5180ee394238cc7d70e3139467028c209c9f014c1544e4d8cbe19746cc8ca09c97050c0a48c1c8e0b1be438282069c93197454e4e4798ce142464f4e458e06082a6b2c5f30ce235943d74e43994238bc6574e418f8e1be2706ce0d0de138be1b98e2e9c7f1af43e286b29c7319845654b678d260672564c36506d2327a34fcac9033a)) (q (ReplayFast.packedGroup 6 0x38b403d813f17ce1c840af8ecf1bd6303a390ce2d1d1a2acc09f872118c60132390cbe70e4201dc7614be79c5a2acc0798be702be318c60340f181e238b403d8e8d15663ae435d8177027e3bc4779804d1dde0b6c32f85ff0c120fb40b08ea902213bce716813f0d7a1afc3e287c70d4e1b5c07f800100ee301406980169de303c4716807b1d1a2acc35d8177027e03ec390804d18c63bbe0af8c8f98e607ec64c4c638d7605dc75c80530cbe19740b0811103f631f421a8c8e8e4301ec09f865f0d7a1b043e287b90dc21b34631847f02be05a67678721018a05a42a74c638d821ee436686bd0f8a1b84716807b027e318c72a8ec39c5a014c32f865d183210d41988c129c5b01ec7468ab30d7605dc09f80a102b61c846398c9903f6013435f87c70e7a3b0c7168c9281e303d40788be702be2acc5f3811102b60b6c35d81770cbe17fc30483ed180e3aa60fd8c0b18fa39d61df8b40980f2f9c0ad8e07022e01ec746813f009a1af436087c50f721a9c3668c6302362f642a783bf17e23a146468c5897b32f640698e851d8a301a631c13f1cea30141df8ea897cf045c03d8e8d15661aec0bb813f18e6326461e81fb023601345f386bf17ea1f1c0e286f918c53bb602686c30f421c8c14d4eeb9566014c32f865d06623b6a774c33306593b96199837c9dc3302c5ec8e51989e2fd22a7c0c50151152e0e581b2895b12cc561407b8d7605dc746813f15663abc02686c30f421dc435f87c70e7a1b5c35e87c50dc2197c32a86611d863b6c7708c7f175a31dc15d8c391ca23b9475a8c7d086a0c842448abb01fe12342a7854b095a09d4137807b1dcf0ef46b24ee58d7a1f143538e070d7605dc08b8e85189a3b8e00580189dc32acc7618edb0d7605dc746813f1d5e013435f87c70df21b5c13b81b3038a3b8400282bb01fa310408b811b17ea2faa770cab31d863b6c13b86bb02ee3a3409f8ab31d5e013436187a10e461b043dc87331dbf0b7c27d81a704820a6276ec60908fe17fc16d83ed0cbe198455d8ab7086a0efc6094edb8d7605dc75c8ecb874a39ac6194ec78aa60c8275ac6bb02ee04fc75a4e518d7605dc61c8eb9184604fc33b8be50276046c7288c7d1d6b057472a8c0a9ca3197c7284eaf83f23aba746cab306d20d6c6594deb818a3b2a559c0530cbe1974559836106b60cc46534ab39566014c32e85b309f61aec0bb865f1bd63a3416f82bb06623102746c13f0e661ee4360804d03f230e26f5c053027e1aec0bb8eb90cba16cc27d8ab31d1a16bc2da865f1d8e3ad41c184a91bd61ccc39a87b90f421b04367804d03f2308c63e815d093a302c1d880c500ee02a26f5c65f05c20b7c1d882bb093a37aa75acab300a619742d984fb0d7605dc09f8eb49d8f014c09f86bb02ee19742d984fb15663a342d785b51c423ad663c81f91c753a3632f865d0e9a1d4c3dc87270e661b1c16f804d057607e4647c33118ed31162598c449567014c32e85b309f61aec16d8eb902ee04fc33b85ff0ce619843048c8f074a309c6118c2d02b6057c60e84c507da300c61784b3077e38ec0d88ab2991f323c73a8e8d18793aa606580a89d1b04fc0ad8c05019601dc1df801d1bfa02a273acecf188d323e029865d0b5e16d42d984fb027e197c73a847f02be1c8464a80c500ee323c16f872f0e6a1f143d087490d9e0e0c76480a8991f000c6474e7580a619742d984fb1cea034c00e86a70f8a1cbc16f82bb1bd539d6029865d0b5e16d42d984fb027e39d40ad8ea900ee3a3273ac0530cbe197464a84b307061d343dc873305be0aec73a4ea980a619742d785b5182a12cc0698383003a39643a64e8d818a0efc74680a89d3b154c5674e798cba3ad218cc1f904ee001408183190371394e0fc8d949c4f1a841704deb80a6197c32e8edc991736646554c638d7605dc63980530cbe19740da85531ce930ee0628e8e981b031474a4ac9959232941b08cac8e43325c0ae8c0e8de71af402646bb8e4230dc02f86f3027e1aec6368e53009a1af43e2874900a6197460685af0b6a388463447218de6014c32e8c0d0b6613ec35d8c63188e017c645872118763222390c0530cba16cc32f86070bfe1c842908caf1b320d646554c8b827e37ca1b1c65f0cba0d8c1b38e2698c71bcc029865d181a16cc27d813f0cbe318c7638df306c60d9c7544c638de6014c32e8c0d0b6613ec09f865f0c0e17fc02f8c630a4e14846cc8df306ba0d8c6534c6380be1bcc029865d181a16cc27d813f1be60d746318721196132060268deb0415318e029865d0b660d9c61d8c8b0a1a320a379ce9d02b61aec3798eb90cee19cc63181fd03e207dc73c8c3d192e31cc6408e9f02762f9c2628de51929318e74e815b0d763ae433b8673184230dc6318c6d03f207cc62f8c611d3e04ec5f184c518d2379608d84b310b1303674e815b181a37766ee81ff0402318a6eecc6f03fa3262606ced71d3a056c35d813f181a312464c8cbb1bca013435e87c50d4e377463f817118ba034c7624ddd9d7230cc09f8de5009a1afc3e386f90dae014c027865f0cba09dc0d981c51bce03f40808005086a32b46cc832d194a0ccc6ee8cb2981b3b5c74e815b0d763ae432f865d181a325c6178edb18fa09dc76f836506d238ae7158caa9dbf3b6c63e813f00a6197c32e804d0d7e1f1c37c81b90aa6) (ReplayFast.packedGroup 6 0x58464982a9048230ec6204ab381f603d407c803f0cc22acc61e8c970552093c636803f0cc20aa4120865d195e018c6038c351955301e6578359189a301c63e4c4d995e0d6418780ed0cee19d47308c891d3e2fc41a9813b066e214261ec27718fa05dc6028c6d195605c40fe8c59001632bc32e806306b237cc02684fb0d7e16cc3e383750d2a39a46514ab38d7600fc21a80f90cba2acc6078c3586e201542d782131c0d303e653835d181d2ace21a80f501f22acc1ae8c05194d303e01f86611926329c03182a90482093c6338c0783ee397a559c65f0cba1aac07686770ce619d432e866118ee329c0bb81c300c6319c0e28ded190a3a7c107813b06a6217c262885906f6214235dc43501f209dc35d80f102ee2acc602c65d17b3197c3554ab38cba327c6538c6706ea018c1ae81fd0b661c8627d8df28d7709dc07c8367086a197c32e831f0d570dc4198431f988231dc02f817718ce05c40fe810398aa0406026800b186901ee73c8ca0807f3b5c35d8eb900a6197c32e807b007e30a46cc8e791db500fe01f807b0d7604fc029865f0cba198418f815f02ba32f439081030d56366455981010dae1f1c35f8c050099040607f810100ee09dc6074ab380a61aec03d815f197a05dc09f8c8f1ca20132081c721063e057c01f807b0cbe19743308ab302062f646cc8c05991639ca5eccca515920d7c726410395661c8402986bb00f60c7c0af8cbd02ba00fc09f804f0cbe197402686bd0d7e1f143e386a70dae1be439e8c4f17b236646028077020609dc61e8c93018a37aa602cc0f18260c647634bd9992209dc7044ab38e42014c35d807b063e057c65e815d02ee323c6f1472180a61aec03d831f02be32f40ae81771cf231d43558c9104ee318a18fc03f00f61aec0bb813f00a62acc3908cbd02b604440fd8c39181638a4062831f01fe166636b87c71d650c7e35d81770e422acc029807b197a04440fd8c3902b6302c0628e071cc6301c01f804f0cbe045c08d8be51d0a2fd4626803b00160ccc00a86a70f8a1cec18f8599041e2dba390cab30d7601ec603803f02ee04fc32f865d009a1afc3e386d70e7a39dc0ad81110e4203fc00280771822302c6cc8ec718251c8632e865f0e4236647038de7027e013435f87c70e7a1af43e286a7007e2f646028c41019637ae6f58ec697b3197432f8d99022e04fc02686bf0f8e1cf435e87c50d4e00fc703811b17b203146f58ec717d63a146468c549bd7000c00b4721822e01ec703813f187e304408d87209bcf045c35d8177027e30e4605811b17ca3a146468c4c991709dc55d4c4f989232646f38277189d2ace35d807b180e04fc0298ab319161d4c0ad8727197a1b1c02646e384ee05a632e86611d39058660c8435182500fe03d86bb027e014c32f865d02c2057c0ae803f197a05a472986ab1b3239e473982770dc637ac70146e398360d9460946ab82ba057c03d86bb02ee04fc61f8c110d5601dc06286e29ca705dc63a8e79191d32f665e81f903f6324473c8c98997b05dc6398c751cf23aba0b4c03f02c205740af807b0d7605dc09f80530cbe197402686bf0f8e1b5c37c86ab1b3239e4728816901fa01dc0dc8cbd183505a60b0803f1ca21b043dc86cd0d7a1f14370815f08fe04fc32f80fb04ee05a2728c6bd0f8a1b8435d81771d6a30e2355cc1118ea324403b8e9a807f05840ae80f5007e012c63186ab1c073b4462446ab8d7605dc03d8c8f009603d408b8e070236380c1af83651c9a304c5f580c51d0a2fd462a81c5001606cc37d87b90d56005a701cbe706b232ca647ce6306ca31fa631c07b0d7605dc0298e79187e304463a80c51c12380c37d403f82c205740af86bb02ee318c01f8eaf191d00fe0b0815f02ba318c07a811700f604fc027865f0cba013435e86bf0d821f143e387b90dc21b5c37c873d0d9a378c7048d991ca231247678c410632154c18e81b70666009c0e2803f17b9394607980f5022e057435d8177027e197c08d8ee1018a153c1d8849d1c5b12a40b64e09822e30fc08d8e5117d1378e35d8177027e013436087b90d9a30e460580c51d5a3a52631c11700f6381c35d8177027e014c73c8c3f182231d4648811b03f21c865f48e85191a314a0b0c07b1d721aec0bb813f01e2301c3908161191604440fd804d0d7a1f143708c631bc6306472a8c469bc7318c35d817700f603c475c872102c2322c08881fb180e04fc32f865d086a38246cc8c411bc6304a704c07b027e30fc6088de3818a3822631ceb90d7605dc03d8c07027e03c43908161191604440fd804d0d7e1f1c37c865f0cba045c07a8de318c6328a6f1c0f5022e3ae435d817700f6301c09f80f10e420584645811103f6013436087b90d9a1afc3e386f90cbe197421a8de31b32310408d8e5117d5378e07980f5027e19dc3398661187e30442a78481098a2b0a645c6bb00f6301c0298e79156630fc608874d018a380a390c6bb00f6301c0bb8720980f014c32f865d180e3aac6518eb71915301e73c8ca306ba3282390c0f102b61c840fc813f009a1b0c3d08723180d318e6238d99023632ac5f8855317ea07140db4c079ca61c825f3c65f0cba378a559c07b0d76014c32e85af1cf216d46518c3f1c423282390c65f0cba324464b8d99086a324a078ce63086a31f203dceeb0cbe03c43308abb01e2))) (q (q (ReplayFast.packedGroup 6 0xccc19742bf8bee17fc32a86730cba165c2db8d650c2a18645d1864f166d05ae02686bd0f8a1b8436087b90e661b143b987a30caa0afc170848102d62eaa137c14d04ee3b5c13746bb85c21204772832e84df3aac0fc8eec81e33b5c0188eab029a00bc0788ab303f6013436087b90de21af43e287490bfe197432f80ef1b32181c29286770ce6198413786bb15962b3c2cb8c07095b30fc26284ac980f14247108c368d7705340fd804d0d7a1f14370842f086603d413c82710d762eba137c26f19411aee35e87c50dc21aec07bc0f7096630fa5d7cc37175b034c0b346bb8d8a1dcc3d186c10f721bc439981fb007e19543308509057e068c5d7869b84820aa2137c1fb007e19846348c950a120aa412081a281ef05ac61f40f1806217fc32e865f01de36643038525005e0534330827703f203c456580f700c62eb207bceab1dd903c60788063196503c663781f91d56013436187a10e4603da017c65d0cbe03bc6cc803f0bfe1984304802f04de05dc0788c73055209041278c0b07da30e403b83bf187603d455b426f8d3600c40178ab301de03b433b8673020609bc0fa81ff18c231a474f8be3098a04ec6f28c3684df197c32e8661065e0ccc0e181c50bfe366430385251d56053402686bd0f8a1acc5f586bb06923a7c1374bad98d214246504ab38222326234dc02f00623aac0a68c7f18be31cc0ff81030d361bc40ff803f0cc20aa414dc241033509be33b86730cea197433083550baa00dc13780f5159e2b2c2cb8ad084df1974559402f8062040c017817701e210bc21981771d560534757804d0d861e84391826f04eb05dc757829a84df05dc755814d1d5e013436287730f461b0c3d087230d821ee43998c7f175a195413a826f057e1a4627d81a704820a7215fc59f057e1672081c06100b2018c63c8c871d3e2fb2017c031052e37742ff865d0cbe03bc6cc86070a4a3aac0a686730cea198402686bd0f8a1acc0818691038607141978333005e03d45678acb0b2e2b442ea8e9f0d762fae004802c805f0ccc0e2804d0d7a1f1435985ff0c0e149433986750cba00bc35d8e9f006e1754559c8e311c21fa62cb88de8d772f8c5f485091c751a460188eab029a0a5c6ee804d0d8a1dcc3d186c10f721ccc2ff865d0cbe03bc6cc86070a4a10bc21986550cc203c45d68c5f0a122e64565859d04ea09bc15fc56b05be0b8415f8ee6820700fc32f865d0cc231fc0e181c502e20cbc62e83331aee002c0168bf281ef091414f40ef806210d4656810318ee07ec755814d01de013402f8c4081df00c421a8cad020631dc0fd814d007e198436087b90d9a1bc407780f7192503be36187a10e4603ba081c031086a32b4755814d0206018402c8c851d3e2faa081c17718ce05c40ff810281ef0aa4120819b18ce093c628816081df32b40fd814d1b2900c632f865d0d562acc6558caf06b203dc0188c7d047219742d984fb156632ac1ac8063007e19840778c9705521a440db8ca31cf231b40fb8df2836f0d6471940ef8cba16cc27d835900c607e402686bf0d821f1c3dc86d70df21ccc378831905be328c73c819d18d900c632e85af0b6a2acc65780630d7600fc33a866102ee070c63681c502e201541088c8903da07c4104803101de213a07bcab3195632bc028837519460aec61a8c9701ee31f40db82398282311a0dbc661007e0aa41208ab319560aec1ac80630d76004c2fb860b0cba1a4416f82dd09f616ac2da81b703ee31b41278c4702c203140b78077076e3a3c3f48239196a045c071841f013d06de1ac804d0d7a1afc3e287c70e921be40db4691848232ac1ac80630e661cd43dc87a10d821b3c02681f718da093c6238c0d02c103de01f866105520904657806302ee31b40b88c590016006435387c50d22001c07b80f3180d30d6559837519460aec028835900c61aec32e814b020231f40fc804d0d7a1afc36087c50f8e1ee43a486f90e660b7c27d85ab0b6a06de1bf8333062a0cdc0db8bf1038a00f2080c17718da05c40fe810118b1303e3a4837e9567197c32e8c4d0662197462685b30b5e1aec5598c35086a053401f8c93181e058403b8da9007e198415482410ce619d42ec8c850a1e07bc6338e011881313635d8ab3186a10d40a6837506e2327c6078edc986b10d40a6865f0cba30d42d783310cba19846538c7700c60d740bb81c318ce083c7308c84986b03b433b866106ae0dc46538c7700c605dc6338e61190a3a7c5f58c410276046c4274ab38cbe19743558ab303f2313421a814d0d7619740b08ca700ee018c1ae804d0d7a1afc36087c50f8e1ee43a486d70df21ccc37880fd186a16bc2d985b509f6313c64f8e7918ce092c0d14c3580a230d40d94c4d8d76197c32e8ab303f21aac21a814d0cba329c031835d009a1af436087c50f721d2439986f1189a16bc2d985b509f6313c64f8e79033a319a627c35d00c60e0c24082e0989b10d46538063029a0d7402686c10f721ccc35f87c70df21b5c35e87c50d4e00fc0288375193e06cc61a80fd000a000416e8017076230f606080b8986b045c0e280390cee19d4330835317d6009c5524bd9822e014408d803917d52ace21a814d180a329c1ae831e8d7703e407a80fb15661aec60c803f0cc230f464b82a9048230ec62346bb8cba2f6435d8435156603ec07a803f0cc2) (ReplayFast.packedGroup 6 0x15c01f8055005e0dbc03040ad97da3a7c63c407b8c0e17fc32e831e80c300c4031805900c200bc0798ca7190e2fb474f86e318f100c6017803106de3b02018c14b005e00fc32f803106ae129c25183b109520c4403d8c9f1c5e0f3c6098ca900ee033405486cb0f8a1b840b68c4080f700bc05680310622197c01f8357094612a425382770296004c1b28359062e0af403d8ac90b5238bc1e786cb0f8a312460b86e102d90af632e8661007e0d5c14b860b0bfe3b340dc8ac90b6e31bc717824b04be297a0dcc6070bfe19742d785b302060c6207bc01d1cb605b2018c0ad03f2052c017803f0cbe013436087b90d9a03dc01886e3193e38bc1b98c13094e01dc1d883cf01520334654403181ee02b40fc814b009a1b043dc86cd0d7a1f143a4802f007e197c15e84a7076216a41c08433037200c464f8e2f18250e0632f803f094612a41c045a98cbe00fc15e84a7076232942db83cf00ee02a40668cb88703197403d85af0b6a0e0a0dcc65f005e00fc15e84a30952129c1d880ad03f2052c02686c10f721b3435f87c70df21af43e2874904ee11fc32e843303720c5401885b70e4216a42da83811c8630522dbcca51c5e306a018c14b00610af61b98377194903de05681f90296013436087b90e661afc3e38277005e11fc01f865f0caa03dc3718bb10b6e129c1d882dd0df21b5c00282bd01fa06e40d9845b052a15346b445b7815a07e40a5804d0d7e1f1c37c80f70dc616dc13b81b3038a052c02686c30f421c8c36087b90e661afc3e386d71dbe001407e8bd9188116de07b82db015a07e40a5804d0d7e1f1c37c85b718ce391c6f945b784ee07e476940f7815a07e40a5804d0d7a1f143a4802f007e197c32e80f7195a0ddc2d784a30b6a329c256c4a907050c7e2d785b30633172429040f7815a07e40a5804d0d821ee439986bf0f8e1be436b86bd0f8a1d2413b802f063203dc0788315037103de01f865f063e03ce1bb8cb281e3197c16e8ec906f902b6017865f0cba360c05640bd9d2e00b2056c02f007e03cc0568103159102b607b8201029600bc01f865f009a1b0436187b90f421ccc3668723015a05dc63b80bd18ea38bc1b98c0b094e01dc1d883cf0152033463d40bd82ee080463c8691036d02b607b8201029600bc05680ef01e200bc0a580bc886700fc32f8c651c5e0dcc60484a700ee0ec41e780a9019a31aa05ec201009a00fc33b865f0ce6197433081c3038a02f435e87c50e0608041028c8281e308040a5804d04de03c218fc4a707620b72078c6bd0f8a1a9c0b88ee3189503be026802f007e197433081711d3e070c0e280ef020603c464f41038cee197c33980bd86e6129c05e84a281e31afc3e386950d7a1f143598c5317d2002c07840ef809a1afc3e386950d7a1f143598103001609bc6338be3057603ba137c5091be5040e35f87c70d2a1af43e286b318aa2f8415d800901df03bc01440ad8402052c02686c10f721ccc01f865f18ee317c0808c751c5e0dcc0568c0a820314240db8c7881ef00bc0798297007e182c2ff865d0cc231fc656817718de03dc56483171c5e097c60d80770496312452f80f5187503de63f8177052e37740a5804d0d7a1f1435380f6815b129c03b824b076202b207bc65d0cc20064004800b17e638d462e40f3829600fc32f865d06ee128c25480f302ee39e42d78c75063e16d407b872f0f8a1d241c18c7881e700fc1bb80f304de0404081831e885f092c6fb431f8622327c1ac8ca086230d841ad8ca684df07cc0fe8c60820300fc07983770296197402686c10f721ccc37880f704de3afc080426f86ee040e33986750cba16bc2d9850d0bb104060ce8c6481ef197c01f8377094e0ec473f831e81e7197c1bb84a7094619dc30385ff0ce619742d785b30b92148405ec3cf099100c603b824b015900be32f865d006200bc0798d991946040418880bd192e08e465d81fb06d200fc330804d0d821ee436680f718da0aa4120824f188e303460c40f783f60da407b40bd8622052c13b865d0cbe366465d8ca306d207ec02686bd0f8a1a9c36087b90e661bc405e86c30f421c8c13a40bd997607ec6518369007e31b428481a305be0b84120824b00060ec460c8017018202f2080c031005e32ec32e865f01e63664651836918fa040c1378c9702960402079c02f01e60c4602f8c4681e700c40178cbb19560d94076803f0cc203cc64b826f18fa07ec1888c6d055209041278c4701a637bc7128160862300c40178cbb04de31f40fd80f7807e198407b82a884df00fc330817718da0aa40ff80f78482066c37a87730d8a08e402640f3806200bc65d83650296080402686bf0f8e1be40798ed518f903ce017803119760d940a58201009a03cc64480f70b7a32ba07bc201190103ce35f87c70d2a1af43e286b3005e19743308e9f03862fc40e2800901e32fac014831101df03cc003402f9dae00c4755814d005e03bc078826f156607ec02686c10f721b3439986bd0f8a1d2401f866101ee10bc64a82a91886090412780d31d2a3052217c65d0cbe366433b86730cc22b3c256816b8cbe19740b585970b6d05ae32f865d0d7503de0a681fb009a1af43e286e1085e10cc07a827904e203dc5d68c4281ef013435e87c50dc2197432f8d9901ee013435e87c50e92197c32e816b0a0e141415f85b786fe)) (q (ReplayFast.packedGroup 6 0x1974016805902ee375c198831080b300b432f865d066203e40188ddd005a00fc6eb802b074a00fc6148c33184230ac18883651d3e04040818bdb0b5201646f98597133103e6016865f0cba0cc4016865f007e05ac25383b109460b6c0188ddd0bfe18241718e6d01f10b8e16d8ac9005630cc6108c2b0a120aec17188f30e6d05ae016865f0cba0cc401f84311bae05aa218c031005616a46ee803f1bae018c16d8ac9005630cc6108c2b0a121412188c02b1d9505ae0158c2c805b00ac016803f0cbe198435a402d806200ac01f865f0cc205ac21885a9062205dc757802c862300ac0b584310b5200c46ee8310886300fc081869e862300fc32f8661005b0454031835700560e9432f865d0cc230a46198d991cd630ac0b88e9f0386307c5ed81c5009a002c19b8e3f005905ae018816b04eb198432f826d807e04520dcc553181505ae031835700560e9432a8ba9186608040dc8177184639ac2a8854d06de16a4617804d0d7a1b0436187c50f721e843a487330e461dc40b5827509121234136827309560ef41dc8d64837300ac619820100c60d5c61081698a122d9a018c02b007e197c33080ad0cba00c42d7803f1b5100c6018802b0cbe17fc304837706ea0c440b48c2d086239b40dc8c1486230dd434f416980560ddc1ba83710062197c2ff860902d230ac6558e6d182606e61f68e7482d300fc32f8661022a05a40bb802b06ee16a41ab80511dae197461181f90a0e1414199833709f62f6c18885aa82d300ac1b8803f0cbe19842fb803f0cbe198408a802b06ee16a41ab8ed70cba30840fe850509f6140c2d585c9186100c6015803f0cbe198401880ad822a309a018c02b007e197c33086b51dae1a44015803f0cbe198401880ad1cf21a6a056c65d0cbe3b5c348807b1b3200c42d785b309f602b40fc802b007e06e42d48169009a1af43e287490b6e37cc63345b78b6a3b5c1d2831506fd00c632e8ed70d2216bc2da85b309f602b40fc802b0cbe0d6c01885a9009a16dc35e86c10f8a1ee43a48733189e0dfc7748caa8d2300ac1bb85a906ea0dc41ab80ad03f200fc32f86610d3e1a4435ac11518591a46015803f0cbe19842db85f6815b00ac01f865f0cc202b40bb81151845193e00b82dd04df377c35340ad815a00ac01f865d04de01ec2d985af05b613ec0808e6318f2317c1ac81fd020616a46f9426f815a00ac1b8837706ea1a4434f864f0b5207f413740ad80b2018c056426f86ae00ac02686c10f721ccc2db8c2d086209bc7368e3118291a7e015803f0cbe198434dc11518511a46015803f0cbe198408a8c208c9f00ac01f865f0cc217de08a8c2a8b6f0e9418a85068b53053c0a98c191cda30ba283c65d0a0a013427d86bd0b561f142da8c0e8a0b1a840db44378cbe2dba219c43306ae0d847608ca688670d5c1ad835f06b22f9c73c8ec1193d10c61bb8cae806300fc32f84a709460ec42548030879f1b940b643818d961f14353801c863f197c3308aba86330efc0544311841e00f215fc1111d560da472140f386ae0d6c0798168857b00fc32e82799b5216ba11cce0d009905360a6823884e307dc0cd426f8cba13ec28185ab0b9232c2108c7c70e7905a632f865d06ba0d6471541018cba19840e1821100a900ae01580fb8cbe25c2015ced7005503e620683e881e7197c25184a70cee182c2ff86730cc20aa426483d104b503c60268e11015100be02686bd0d821f143dc86a70e66000e00b800305b900ae015802f0cbe00fc25384a30cee19cc030c40d099100c61ad865d0b5e16cc2da84fb05c235d41c1402b807e1984018802f06e600ac64882a904820ddc5598357187e0504069806102ee093c63a80f1182101860178373005600c46488c3f0282198401f82a904820ddc559835718ca07fc72f402b807e1984018802f00563254154824106ee2acc1ab8c430282034c0308177049e31e460a80f183f63892030c02b005e00c4621814106ee2acc1ab8c6903fe09ba015c031005e0ddc559802b03f60dbc1ab80ed007e198403080f119260aa412782411c96304c0658e2481e303c4018802f06ee2acc0b4802a81e30184017836f006200fc33080f501f603c464982a90482093c6208c3b182503c61ab8031005e0ddc559802b03f603e402686c10f721ccc35e87c50e9209c413c865f086e10c415d81b705ba141428383b1093a12a415f838280c300c40178377156600ac0fd836f06e60d5c07680130c0e17fc292806101e2391c34f40f1805e0ddc018816915650186018802f06ee2acc01581fb06de0d5c01f866101f203d402686bd0d821f143dc86e10e661bc45d78509036e068c34d8c928057381c017836f06ae0144018803f0cc200ac0bb8c7718e60aec1548241049e30e47338c0b019601dc61d80a7022e046c36586cf17ca1f143d0803b0e921cd419980f0805700c4017837715660dbc1b983570c0e17fc292802b01e60af40308e9f18be07fc0808e670d410186030814117b90af633b867500460cdc1a980ee81e7391c71c40ef8cc22a92015c031005e0ddc559835700a200fc07c80f501de00ac0308e9f18be07fc61c80d31c310186018802f06ee2acc1b7835717ca01845f140ef806200bc1bb8ab306de0d5c63b8c6700c307fc077402b80120aec19b802b0d6e1ad43dc87c70e661d2c07840318062) (ReplayFast.packedGroup 6 0x1eb43a245a98f5a1e12225c7d70895159e3eb87908acb1c9c3d245638e4e1dd22b0c7270ea515463b987a28a9b1dcc3c745078ee61bb227cc7a10ee113de3d0871689eb1e8437344378f8e10da279c7c70e5513c63ea867089571f4c33844a18f9619c2246c7c90ce112263e8867088a31f3c338444f8f6e17ca226c7b50be5112e3d785f2800f1a7400344498d32001a21bc695000d052e13b814b03f20a62219c0771c3901d60a080748863196474943af8c661f0a1d6c61d0ca10eae30e86528753187c279423d8c4608f21d3c65d0ac50a163308284874b187432543638c420ea218fc65f08950c5e32e85648623197c22642e38cbe113a15fc65f08910af630f84f0853f187c27c42898c3e13d2141c61f09ed09e631083ae84db18841d5423f8c420e9a11dc6210759081632e8566836319742b041ab8c4608ea0d1c623047d05ae30e864c82c31984144414d8cc20a0a08fc65f08a1003e187800e805700ac72b411b8c6636ca08cc6231b1d04460158bc8820700ac5e140ff80562efa07bc02b179901d603a811901f903ce25b80f681df1eb437f40e1882218d432540bd83e6019410240ad9d4e0a7a02ec4a3094a0e4422740598ee61c92026c67d055d00c61248df6801f39dc30585ff017a0e9473b804d0cc20aa4029865d006237e410785af027e056c0af81711d3e071400780590222197c02e816a801f00ac0078bb480bb39dc330804d0552014c32e80311bf2083c2d781110cee3a7c09d815f02b600ac250831504da016407780f300ba30841248c0280bb03d402e40598c0e17fc28e82f90a4900fe0158bb504922ef2018c3a51cee198402682a902be056c09f803f015a00c402c811b1d9500c673b804d0cc20aa409f815b007e02b40af86770cbe17fc3048e6501fe04e407083e70236044401881030aa6317c63d8249076a29fa08dce770cc20aa40298de10cee19d432e807b0b5e0bcc10781a281ff1984154815b00a6378432f865d0072083c2d781110062154c62f82491241016609f80530cba0c5c21a8c4718da31f408181f70b6632bc27d8058815b39dc330804d0552057c09f80530cba02b46108c1d185e308c7658bdb03ee0d8c2d9805b0e4102b602686771cee04ec05686610552014c32e811b0aa606ac2d7820f01fd046e15e8c3881ff197c18f81af13c102b673b86610552057c0ad86770cea0c540b08435188e31b45f8824902360d4c447403f80562ed45de8249007d013633b860b0bfe197412d80ff00de013474f813b005a09b408f88e100ba197c42b405d862a2142026c0ff0bfe182c12d805d009a19dc09d806f0cba00b4743405d80de17fc305825b0cee017401c802d02710176305860703be0602026ce770bfe182c12d815b0cee197c30386750276013471780ad0a4a0444765855318be30e45f28c7502361424464831506a622ba026c677027603fc03785ff0c16096c3398675009a30746178bdb06a630b426284b3066e22ac016811e809b39dc0a680ff00de17fc305825b02b601541ab81b1186e311c61c8bdd03ee10d42a981ab06ea01746218c3f009a0cdc15d86c706361c9c3a041b19cee053407f85ff0c16096c0ad8279036105ae0b58436836339dc2ff860b04b6056c07f806f0cee04ec32f8661057a0174016811f113e06c470c80c11b350af632f8ed917c909e6037814d086a31b463e8bf103ee046c02d8e1904eb030401040ff805619dc5db8bb901fe3a7c09d8bb30236218207fc241074a00ac5db8bb9028200fa007c02b176e2ee42508bbb176601dc007811b00b600a407f86b30f8a1b5201fc02b177a2efc0fb8553007e2f3a136c6770cea0d4a081c10318f9068e1a6803c807f00ac5e2803f06b2013436087b90de2068c015865d09f616ac2d985c906ea2f342818bc083730ba41f4405d8372310c02e8bdc8373019c02d8bec82d7165c5b441038aa632ea080c6c3009903e621284c881e703cc7248597153d03ce32f865d15122a6418a8a6880b3019c6f9403f80562ee40338bc4805b036c010402b84ea00b4015803f0cc20aa41278e4b00b1010e3d086c88057381c02c80490086011c016802b007e182c2ff86610552096c7368c21183a051c6178e2f185202b40b48110815b0ddc03d40599c0e00fc330865f022a00fc02c802d1dae02b433082a9049e09040bb865d0cbe366401583a51852308c60184330196388c02681fb036203cc61940ad80b200b4015803f0c1617fc33082a90482096c7368c21183a034c00e86a70f8a1bbc0cd81ff180a30ca02cced7005a016401f86610552093c0bb80ad0cbe1984136803f00560e9432e8311184607bc0d88c2501e709e46168c1d180619dc2ff86730cc218241bb8375185e0fb42628ebb185102b613a802d00b200fc33082a9049e00ac6158c03019600fc016866105520904015865f183a30b41ac804d0d7a1b043e287b90dc21b340b680ab095212cc7444059805a182c2ff8059015a02f6736825b18e102b602f802b18390166016803f0c1617fc3308059055202b4736825a815b00ac6158c2103e207dc6128c2302e23a7c6fc8c1d183e2f6c0e28c2d01a6002c762833701790166703802d005600fc30585ff0cc20aa4120825b1cda3084705804d06ae03cc15e82be806306e460d402d9cde00ac01f865f0cc202b4018803f0cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x672646c479047d322e1be8c898d921d32166c359066a0c6c166872d0e7d321e2d384d90a3532160a28e168baf00e46b6803c8ba7174c33d85d699070f6c05f4c81822a04ea63fc1a9061e081240bc4890bee155a3ffc5f70ed51f76187855681071ffc04187dd010e22ea041c083011a205a3ffc7ff110202145154c7d8cc21a0a63dc6270c8d31e61c68c778c7a184a63ac41d1ba531ce26784e698e311d42624c6f8cf60aca636c5ed072e13b2632c29518c931ae3408c69807a04ea627c4d3189d319e326878698cb15f40138c63891216dc1a24c618b2e13442ab41e98b2200dc0f44c5f80fa068a62ec63318b31a240b54c558d1210846dd4c5389023102628c18503a1313e29b82bc989b18bc2688d64989701f41ce4c49899a185c6b24c479a6a09246a24c438d120ac2620c0a31a5a034c6684be597ca12ea61fca89032530ee2088a7e9873108c6dd444f858e113c61bc651073530d62c38682986711ec1a94c31883e0d8a617c60f1b2d1c462d48710985b13c433a812e9857133c2744c2987fe309e1c4839c984b0e1c1fa839c984736bc1ce4c2189121a8c2e147ab8f56122260fc4890b52139a60ec5f70ab1306e33e82b098331a941ce4c1787fa0e243d2c7a508a13056544839a9827185432387bb18231e0425085e709d1105631a84151b7905f60be817f0c25303e33c86730456184c0bf8286981b07bc73d4c0b8a120b8203bc07701e13026195833108da2eca603c1fd02a638f2602c4af0915300e60184af096e34ea601cd53096634e25f9c06d03b600f25f8c157050204325f6c57304391ebe1c887ae97d7133c2764be9866e0cd467d40cd9a0603346754be7840a160c194474786b61d1c17045178aa6145a5f2c67109552f8e6cc83eb17c3160c1d3407380e601dc6764bdd80a216ba5edc20d0b2200d40f44bd983de071c0da4bcf86d213fc16f4bcd82aa02fa0f1c1e3179301b401e4bc58542089c0a64bbf88f600dc09e491592262454297890c812b025431b8bbe978710a41d54095812a2502453c293114d2f0623884c8812b02541458916889719bc1f88dc6812b02541478940843b13342744193870e0fc41ce40958d1218146cb8095177a2f0403e86370c6a189415882a902be131c45388c510b2230c146866f0cd2199c1c383f110e6226c1ce8193043a1d5446d84cd08952f06319860517820a3c5e18bbd11bd2f0e1458a52978318cc5654bbf8d120ac4154815b0852039a5dec09103552eee04a81aa977311c43414bb788e208fa5dac68502d52ece1c8831e97630b4c15e4baf8c1a0af25d6c38f1ba52eae1c7823e97531a243414b218afe1a0a564c6b50f292ace34286829533161c2ec4a898ca212aa53fc6351b7529a6235838f06c5297e34784c892431d5c3c084e70bda0e6a479c5410579232611181aa915f0b5c11d489f8ae2215e24685670ab51f5e059863d07d91f5631e82588fa70e3413647d185aa09e23e7c68b09911f363ac839a8f9712242fb855c8f930b5c14147c785421f1631e80b304b11f0e31186828f7f13540d847b98d1e0ac23dbc46f0f5d1ed63bb84b88f6718f4059840b07cd1ebe084831e8f5b1da43d2c75907391e8e2b8855c8f431a34341479d87fa0e7403e813c8f2f17ec341479188ae17ca3c7c09306c51e2e20b84be8f0b083c15a47838c3e1a0a3bec1bf074d1c66246821b0e3209fa3bdce830c8d1dd60df814c8ee7088c0a64771843609fa3b6c09703451d8e3de87948ebb133c2ae47538d1e1a0a2f9c3890879142e6d38054889b142c2f9844c8e8f09bc00c474589b206c23a0c47502791cf600682df04de005a39dc15502191cce0ca809705b1131e21284c1898e19f42604715842a0aac38a43d1816e02fc1e880ea8e5f065436ac2250355145e0e386d48a2b145428b86128e570b441a647298442365a393c2150e4b1a34158472382b60152390c6b10ac20e0a38fc583062d0a7626a82bc80b3016414e47178b92085238ac5890d051c1623b86828d730a8c02a40298d7200a2380c15f1af91bfe15586828df3101c1c68dd28deb12dc1be46f3856e0b72378c5a300a91bbe2c281ea8ddb37ec00d425186ee16c2126c251049a184a374c57f062d1b9e12484328dcb11dc1b140438cf60ad2003c043000d1b8e26e83168dc316f410546df8a061b7615b82de8daf0dd402a46d583de1c140da46cf84e237fc21946cd8eca10e235cc6b909ea059a359c0151bfa10ca0c4c1890d661bea365c0c5086509760cd8df50d5e006212ac2550c0a0972364ce59003114161b085048d8f050c64646c580c60df2361c35d1c411b060f9820a8a9f050c2a746bf8c3a35ea2adc6570ab5157632b855c8ab3195c2ac45578cae155a21cc659087113ae30b84ea89db185c27642378c3608da1d0c61907410e7e30c839e873b18641ce443d8cb210f221dc65908751af632c8b2084ff196c13f427d8cb609f213dc65b04f50e6e30c839a89df185c27744e78c2e139a274c61709d1038630e80e08d771efc3d946b78f7e1d8a35ac7bf0f0512863e684a088931ee422446b38f721ba234fc7c50de51a763e2879c8d371f1439d46998e521c7a34ac7290e291a4639487008ceb1ca436f46718efa1dea329c77d0ed919463be875c8c9b1df43a3464b8efa1b722fbc7ad0f2d17ce3d6878a8b6f) (ReplayFast.packedGroup 6 0x17ec5d9865f061e2af45208abf114e06a43a984b10e31290655f8a40965305c41414a418c3211b432f81a9061e1d4c3418689114e29345208a5b146e2b0c3528e57099e14bc2ae87950f7a2b36323862914712b0e6018a50957f1a3455f4abd810606ec236831f0c1a17ec5d98a57158611b432f8753106e1a344538b570c3223845c88b81011a39a455e4ac38bf62afe236865f0d052af65678ba10cb615cc2554aab8e46039a453c171114d2aa66018b949147300c59647198c36300c45187191552023446d4aa98cae064c5c986510ad612aa38ccc031699020e041868f0e31284e35d8794922b185430c8a308f07134c29b83a88e77083c6e3471988da1312041c0ed064606a4041878303761cec73381771a6e291c450868d0d122454509861b0ad61c645614a139706098c12a8a90922b2dfc1318255151d228e6018b788f07020c236865f03761e0c45148a785a60a0a451c3231cce34dc18781a901da29044508e6d1146186c5ba8abf1cc62df2450c28b05262282451cb770c36300c38c8abc8107396c0418e6a8f97195c3e54887942a0a3c44548418c3229642b584890bee3184529483785160a4c45146a5910e0a3c509427f89e2122434c85f704fd19e656484e8810711b418783550376020c16980ed03521a3468e861b113a2aac5948c030e322aa2041c1bb064611b41aa82d30105097e3dd86468107111c32f8e671a6e1cec18786790c0a189412f808309630a2c45340838d121a3430c809f02ee1cec16080ed0352095435288390962195c6018083074219442558d1b0ad636e40b28836896312c413187e784ce1f9a258cacd09621c6241cc0e705fa038a352c61907de0ff41ff80e71072300c420425f8d121a340bb82c10352293452d83fd122a097c32385ed0d4919e633c817c9b7302341d08db9025528ae5158a2d1ce7185c6014e6b837639aa737c263112939b610782ae9cd70c8c7338d37056139a632881929ccf013c086481387ee204a731c5730e31230646082631121346e2b5856d11ad1f363e6879496ef15ac2b68b769483282c520887f1caa346c5214d518216015244ec28b0526227269bc15700a92ca62b5856d16552aae30d8b3515562ca42b98c2c9a3b28ac43d8a07145a395468dc6170ada133c14787ca9807195c2b68c0284bf395430c8a5b07fa097c32387bb0f2612842ae8e52985b0a2c38c4c03899e1f2a38cc65b0e312e3e30c8293011a30b2258cb9f0ae62e3a1ccc3ef096212bc25b8c0307323472258cd1b1aa212c469b4e618c56280a13fc55d0bde133c13f8a0c84bf18ac312825f1405396e0ed8bf10559395e506828f1101395632d8657142128de1fe83f1146d215e32b88569ca7284414788849a43195c52b4d1b873234842588d1a949b394c525856b1499394e2b9856d14a9322e0318c8a9ca311d464045d78cc2175a632c46718c90f460ae83d081e7018c0794c238c52308a726c0631bcd30261b88c088007018c00142cd85720b32370c0690dc130161ae8c048e8f018c3a3450580c614126fdc56d1bf5360e2c28d82992f117464b4c2988ae30a263cc62118f1302e1b48c0a9c971a2c2ec4e498b121762361c0670d851b0603286c09c8f002474c4e3588de38d26f1c46b1bc536f61ac8dbc9b6705646d94c0d82b23032658c47b1961390e346878497d715b45f54c618ad631825f6c52917d9064e22e81928f5f11bc3d746bf8d0e1afa3dfc5810f7d38fe2c58589195a014401e4e3b9c5600f271cc5ed087938d608483109c670424718c31f1c5f1844143478b8d0219ec3c54e2b80a20caa714c37b097104b627886750259389614082b29c47186c32d828b0911388620b84c89bc704246f14e1d8eca10f270cc22704ad385e0438c249c23101c11f43a5847e180c1d24e0d8a4e05aa705c7a90b89382620983e49c0f15cc2734e0389aa16041d44be797ce0e9a217c0c5085d3806308825a817b071c05e4dff86e2157c2d64dfd86ee37de0af84a298470e1c6114ab7918a0a3c55b4c239bee0fcc6114dfb858e2faa6fccdf91bf615d42b98af49bf737e45c68579160537e62b5856f0ada2bda6fbc3f3070e0f1a6f7c293052a26aa6f6c62d0c522e726f5c63b09a6146a6f3c4b707053796433886b058e21a26f1c38f063d378626d86129bbb20344018263108d371e34685d49b7b0ae419a831a9813157c60442cf8022138c1674db386de11142514daf9092216c0c2884a9b2b094c6e84d8f8a3e146c1298639017d360e0df81e69af718042fc86070c1a37426bbc3f507f20fec5914d698af2139a6a9c509191d351623d813c9a77115c1c4839a981b1114087412583661bf46064029824a016c0144cc588da0d4a660ccc10a123312352c6a5073534e60fb819c9a6b03240a1816c8207003c0814cc788ae309a65ec4cf0ada13a265dc4d3075132e6306860107d132d63118d6c885f07f421745238d1a31f228fc5230c02147a659c14319d522be1c68477115d32c62c8803706a901de0a48076995f06142bd84ee995b16242bf832a9957161c15e4ca788da1f0a652c58f0d05328e1c3839a8e7b0adc39e40cf819e331a64cc45d1931328631b8c58993f134c2904c99870e325c6d78da4992f021c0c94c9588820ca2001c6ad0e6a000a649c1f11be500c60658030992311bc09e4c8f83fe)) (q (ReplayFast.packedGroup 6 0x61410c82368253195c04682930d1a18646018ebb09561f2c42b8651099617b42688595073a0fbc0948469067e371c53f8b4a867f3a245c441298cc22af463e89eb15f2009c5e94123861e348475b86191a6e0c3c25f8a1d061e0a546f789a5133e2af43ae82c708d211043ca879913461d643268343067e048c0948d19095e0e8225fcc811a3a300c2ca84cb1492371c527405b8d1a06a469b830f1d7212fc415808d0c3238ec0bb8d3700b61104095c263153a02b611382a10509016e149826b18fa17ec5d38bfd17f22ffc5e9831f09e20d9c07682810cea04ac5fd8263028e016c0fe80ac95eb12cc5ba482b905615ec2bc89c89057279c2be8af4897f023414981a90cae1a3430c8c031d7612ac3e588570ca217b42688595073a0fbc20083fd097e20aa75dc5710ade271a75ccd2115863ade4d482951d5d2b0e473829515853ad66408d1d180616542658881149211bc08485250c060c7a564c56f099e0b1c3ae8185159213b2759cd6103a93abe30c89a91496287c2be82c71cd3009c255864d068504b64d48a1f0afa009c0964ac78a820ea2041ce6901062b1a712c7a1115622a422f88b8915711842338ad68f43118c22e84651155020e04184530cc21a3410787a10bf6389418f4ead95b6119c45f47118e2208da755c52b18f528762b7856d14393aa60768b8e9d4f165474fc5270b9d3a6e2b7856d11593a6632883a09d1314ec28f4083810639a6346820f1cd20caa735c4d30a660ea2734c3710ba91c4e45987131cab098c447471385420aba1cfc7130d2a194427885e9073d292650e8a4b16e629226e3c5391b8d394e3428e398a8a35e25b9c56f1cd12d2e5b983f1169512fe23484be95132a241d047cd90f2220443e82c70eba0e1c1f987cc8e3321e444082c70e312b0e30c8ac29b6f104c1f14d518c72146a640cc8110ad34de1b6832a9a3b1f2c640c56f1ce628725c9cabf0107020c5634b438cae133c2b68b2b9b1213a2563c46d064619843d08bdb0bf6354418f48178cae133c2b68816958b0dc4554c5410b9d28ee3198524944f18e4292476398c21d8c74b4a1184c624a246bc80304ca280a3dac6150c2e293a2aec47705a2374c1f2c23b083e026213ec4151b3237241f2833100a602da041c08304fa11ec01b855d1902014c198479d8ece1ed23b8cc7b14a5157613e80831a6e289c4ca87710352256c420830f0aba25c446b899918c228ec1fe8c4f16f51576187855d11ae1d745bc83fd1475157630d8037142219b45b7847b16ca2d8c267852f07fa15743ca87bd0eb2191c2f2879c944f289c330847b157a2cf2526c3870d75289e4ca87710cc211ec0d48abd144e2dc446b830f174a31846278b9c94770e2401b847b177e04ec03e80ed073a36d43c84a278cc211ec55e861b061e2aa43368a2711ae15742678b94944f198423d8abd16e1283630e86870d0520ae5b9882b07de0fcc5a1863907c60f9429d860d0162363a3aec56d0eb925b60598e0892d703b43c8477183521dc4336896b14ae28fc519830f11ae15742688e9892d71dc433681a9061e295c51f896b11ae28ca4b5c55d099e29423d3c5670f4d235e01b847b061e1e64329879101da04ea420c68f18e11dc6187877111ae295c6908a33189e210246bc47b106f198430f87a08ee306a41878a2b0c322b0c52b427d837609f425888868e3b20dc729427d810606ec35581771b3206a4187827d0c362afc4b5896d11ae1c74471856b10ae165c74d471d8cae186c38e856b0bba215c3e580f50b2e132c56585250a6a18ec569826314c11c7649f80f50ee21c7432987911675235e30d8c030cae235c744856b0bba03d456348d79656235c5068ac492db186c0d4830f142225b42b58c4f1cd528466018b6492d706ec13e896b11c206a41878acf01ea1dc438e86530f222cda31ac63507c525ae041896a941b03d43c88db70ee11ffe1cf85df8ca21e1a13ec1bb010606a41878e5504fa1dbc5068a07144e21ec5168a2f01ea15ac2eeca110bba177c2ae87ff0879284624687cb0eca38e2506c083037609f43b78e55061e295c42082d309a62ca23b7c5410d3305fc13fc171075109f60d4830f1a3a186413f8ac3149a284451e88851d3e03d43b7869904fa0a5c5c9427f8c32395424687651d3e300c13f8a0d147603d44404e9f942228f444280f50f213a761b88dc29d37313c46f4e799cf21da274ccc4f14a53a5e2968c7a989f0b4c6274e9582aa043a749c5f107393a3e29785c49d1b36e41ce4e899806236a743c3710b5d3a1614988d29cf31d64119839c8a6b14d42698dc6983f13342948573183d39d6544839e9cdb0a4c46f4e6b8c3623345b482931cd313443e54e678a6a3172731c29310c1396e2408c989caf150c15e42a7854e09626e3c6330a352ece5d983029b73023404387e09a6f020c55f4d1b87121e446da839a8e33133c38c84e697670c1c2148020956718745594ba98d16131255fc20f157e0cc25c9c68d1cd92afe1b88dc681072afc0414b7f87fa0e825bec0bf01d12afe1918abe96ef099c3fa4abf806e11b409d810700aa05c410681ec957b18745d44a41821204ea451c2191899227634682ae8e332b242ae408388da020c18f860d03761c64519861b113a228a453c5971665228e0d4830f114e228c59b4719810606ec236831f0c1a) (ReplayFast.packedGroup 6 0x942c4858b061e22a409888e10b12161c2c58569172212fc4fa8b07052602342328082897f11946908eb682630c3c32b88ab11820a4425f8463039600942c3858b0b1222a446d84bf11562304012858b0b1222a471f86810ad204c20e9c54d0e6d04c6013808d08c60a4432b8619061e12242558b8f01de16dc32580ed068204c4718814100ce06a40bb832b16e6074c04f8357192633ca25fc0250b16162445484bf0b1222d225fc8ab118200942c485870b1619ec2b48afb011a119414886570c3212fc25584510ca236ac2f848d59d321e1a460c0250b1623f245fc227178a0a8431b88bb82ee095a455c0250b161624454830f115622fc460888b08c6195c45d48c18b12289245fc58714a122ee14a81ca915b18ec33080ad178a111c0be48ab804a162c4d648a98d02075244fc63704ad224e23181ca91031174449486b8ada15c44d2486984c629ca1a4c46d02120c7c30686111b3a0a0c1a4813a90cf183c6ce48578c76096a41bc61918291f365e282a10f311c3e2bd870e8f973a4c11b410b9b8627ea012c02506461a3423685230bf60c7c08587a19b520ad23cdc63905d20f8a3ccc1771c311e5e0d48bc48e3314ec2e7439f9d56294a0c4c34318ce13b2041c0270311016e26785a90bee31cc7538556804b016c1cf8719004a020c43d84530cc22f1455e88c08e33009402d808311561a2c2338a1708a61c643cb8ade8e332f1438c4083873e118c2328879073e1e84345846508c6114c04188b30f2f187463e408388ca118c5e28e54804b016c1cf80251186009459b802500b6020c1958a3306e211043b7cb3d178a1c4e1318a7c81070094041871289d31ad4274852718b11c4e1878a330c361c4a38cc26314c51c4e32b81cf052613c43488ae113b22cb40138185102e2d0c0bfc1d70b2a149c10185d2804b016c1cf802502fe238208dc3ef023505fe041805b073e00944458d370e260cac1b8854b088223941b8861f0cae18643468bc50a46173c234852702fe0a442b884a10f76237c46983fd18f51c4e041805b073e009432b888b061e21cc14888b511b6072e163856f0c3212ac2288c030c9a1ad41a181cb1bf50e7e2378e32804b0094195833d86e2048e3468aa8804b020c012812310560234149830f13ea2c1c0138b91031318640c282c7073e0d0c11b85b70bd61222091c30f1a4226a414a81891d5d009602d8083004a048c19583710882195c19e8b0b0ade1c4c4fd44418d0a14fc2e7433d86e2195c19e857104c61104389c027171e03b4554867d1c61152e2998e6b02de147a220cbc514d90cf61318bc51375048e012805b0106073c0468293061e0cf422087130cfa152c09189868e27110432b8293039e023434687130a97186425fc657039e13c434a8b0b15f612fc0c286371c1a2d0a220c2930d1a073c18789cf13da048e30c8122867b186432b8293039e12ac32884f10d2a023418782630a9619f42208287044e0cf42f88a96867b073c30c833c8a97186432b8293039e13c434a808d04c612ac328830f0a9617c45e28a670e2738c40138ea88be318640c28b43046e17c4322839c8a97186414981cf04c61a345e2833d936e26c4091c2c70245073e2b68eba804b00940c4c32b06e220dc33e8aa8825315c42b7899e8247133c32b8451102e1ad42ca8e9f1ad10096041826b061e2b0c5288a1d144a009414a89ac804b0b1c32b86190956114440b864d0d6a07ec1a18dfb004e00940c4854a80b7020c18781a90ede016c229812302521c640ea81cf117d075671d8a40839f19ac3378869115222ec0c2875d0f2a1e6c35a869117d60cf40ea41298cd619bc08b846711563ab44e08a1715b2133c3ae81850f2a1e6c35a869109d2074429382031c95048e02d84530e261984231845d08ca073c09188b102522bba389c61d0d0a31f20e7c66111662bc4094c1090d161e5c18f4123861e06a40418e3b0ede016c229846308ca073c3ae879b0d22048c335866f0c821a34094871310ce080c62841cf948222b2091ca4110f1016e041876f1c76016c09187190f32073c45f479983520c3c346812910d222ec1488e728e33020c71d887b039f11bc520412380b6020c3b78123166e186c0bb81a91a6e0c3c0e74123861e020c0d4876f00b6048a0e7c657052639cc56c89d516e6227c59385951d11048e4d082951455016e041876f02ee06a469b830f0d1a016c094812311c21a3409481cf0e3218643cc875d1ce61e5414886b510ce36bc6fd47999d3621ac45682910f96215c5b984cb0b2a371c46a47199166236456488708bf31ad46fd41cf9d36186443c886311020b1c3ae87950f321ad43268dfb0686073c75a41238d1a04a402d80830ede05dc69b812311c104a6237810918fa17ec18f412383520c3c0918129088211bc0568e6f1ce60a440bfc26310c904a630c8c7d0bf617d42fc831f02123a6c0948e730eba0a443ca8de50d6a31cc293852b0a4221b2094ce9b10d622b41488b7310ae39f446a412383522874091846f0f9a220438c85270a56220c31c817f0a41048e50e8c7d0bf617d42fc831f0212220438c85270a561484441405b81061dbc71d8177035234dc3308117013e016c09181291056023414986190cc22e8c5c88abd088202b458382c7073e0cfe4fa833f153904a60d4830f025112fe4e78a6d067f))) (q (q (ReplayFast.packedGroup 6 0x15a42c585870b1205fc22087b51112288c4d58def08ce192a220c17f004a0e3c23586210a4616242c3858b0ad2378c32b830f0c3614e443888d90522061426788ab0882114473984ed035208645e2889891571884235878b8f16148a29cc17f004a11ac31085230b12161c2c585691bc622aa276cdab0d6a08dc29c84ec915711ac1c7830f13f62c2c5ca818508ce009c267818905820f961f2823e82ff245c012817f1bc621820bfc8b3004a0a4c30a838f08d60c7c31085230b12161c2c5856901da195c18788b502fe22b430a830f115622a20bfc6210a4616242c3858b0ad20a4c30a817f03522f1446888ab8f3e0a4c32b8489099e1cec01381850a4e22aa468c615160227544e748b595f6192c4f648b3804a11ac31085230f1622ca3edc2670fb522ce012846b0c42148c2c48de3068d22a61318a6c8abb00941c78de30ab914ce2c384d30a660af2355c6271601192e25580270c9619341a1812f0a730b0403e823a88831104459845f11a11106233846115e10d1e1a38af308ce234a1a3c45f08c222d202dc05b1436119c43f405b88be118443c402580b62cdc012834711521624220896b115216241a3868500b6009450e89b50a721aac2e749b58cc2162455e8453136a0dc42d949b58d0a173c293876e92d722a42c483470d0a18744da8c7c8edf186c596873b13b117d62a28bb4868f016c01285f50c3e161c291832f068e28cc241876e8beb016c4548a1d167a009435585f491730a8c0a645f5804a16243468a2b12d6016c2e785271172114c29185f50f9a098c538845514e522e65208263117129061138bc5015a0a840bb833100a6043c4f585f504ad28ae2c48abe943b016c51949d58a561cea4d9c713146522e630d8a750e7626ca45bc8b708aa116c45c48b7962e118445b45f187ee17c24d2c57b0941236e61b8786918f0e1c59f487388ca21ca451c47b1b9917c62408d5f0ed21adc35d82430789016e012805b0b120cba08dca6d11462c02085c2910f3d020e1318a9680b7009402d811b01061a1430e88e113d6042a08dc08300b6046c3458c7111c1046e02d8083004a17c408d861f065e1a344f588e08907135c594411b9b320c3c08d868d090618645b68b9114ae27d45d18b8111c219641c482910af60ff46b789eb095617d43288653073a357c0438b571b6e210a08dc82b09062db45c88a5713ea2e8c5c08b070cb20e2414883fd0235120e22b845d16bd046e163883680b7016c041802513aa110408d896b065d110619883710881046e342861d023627ac241487388ae11744634483861e236c342888b0c320cf443989a50522120a4f5c6611ad9275602d86850c3a009463e811b136b114c5c9411b8d0a042e74e832c80b7009402d810b0c3e0cbc23985228217009402d80830216046c4b5832d06e21a2c2e78527136a115c2318aec936b1a2c30c8c71134b236c39d88728237016c345808318e2222a085c05b0236114c5d4405b804a042c02d49a381da06a4143411b804a046a4d0c389106d016e04180250be2016a387c2631369155e1318a86873f0b1c490405b8d1a1864187833d073e25c402d8b9513f60a4439d84839d4e205a02dc389067a1a3430c8d99061e016c4d0848311a627946d1847b05221cec29188170a4e14ac2fa85950a362dea241c4cf0ada1a342da826b07fa120c14889a30ed21dac3de85f71d56155c38789ee93471e4407680ad0f3f098c4dd448387fa15b41c486570c32205c7398451091a07ec3de87590eca3aac1ce84390f22020424184850b3a03f4707879e93430e2432b861911b627b45bc847b052215c41fe8451091a1d643b2839d0f2201f4460c0ed0271016e19e868d0c320c3c19681cf06e2173c29389870e7627944e783fd00b51cee14888c0873f0cf4346830f111621ac5288a3f14b6291c267838907fa016c5128da308f6148c2fe839f0ed21dac3de85f71d56155c529870f8b2a1c621cfc3fd147e366418787911abe03b451c8da7050e0a140d48177054601543ae83710f2a289c3de839e80b70b1c02d875b073517c60128abe867f115c231845d15d10cf622b845d16c5020e012808302170cf419840838be2020c01284650c32295c0468293021622fc5b68b9113ea0cfc32c870e8217295c149808d08ca18645b68b91021627d45d18659071225ac2bd89a1170117c6012846502372e4c39d410b88ca18645b68b9114ae2c1c32c8389011a15e41638e748107245c232802511522e4c34685f101060a4c046865708ca186418789a30ae2114424687590ace042c2ca88170aae2e542f684d1073a046c5c5410b8d1a173c293810b130d268e3468619061e27b440b85951d3e042a2f8c96b0d1a020c2f8496b88e62ea22f8c30f0526023432b84650c32268c2b88451091a36ac3ac876504c617c454b8b6512d602b24d1c6570c3227b44f089e50ada305a4d0c3fd0f49042e30c8b43030a042a460c185168522a6012832e8e770cb41b8873a82ff39cc57d8b7317150216042880281072b14198402581062cdc012858b0b1222a4041817f118522ae07785f703ae155c10185950ba5224e1df8d0482ff224c14986570c36009404185870ad20c3c59688ab030a05fc2c48ae082ff119c0138489102e2d0c077817e9157162c4ec4893810628ca25fc657112504c60d4875c8107) (ReplayFast.packedGroup 6 0x35ac0768263015a29b2520c32d1b4127de23c83ef07ee100c11f8279071a024c41249f385aa28ac5bb47fb8ff615bc2b8856b1395225e44b85710ad627da4e6c9f30ade15c44e649f393e615f45824a2b88f2024c20f8278944702b45e280ed02ee10c470c863d0c762d3a4efc9df0afa2baa508c587156527c61508e1890cf0af4433829e93ab175c2d549c9815a2f1407681a90bb926ae33d82b088130e34204823e916b11e430f85870a4522be16a8532865b0cb41b78db3094619260af8dac865b08b41964635865a23844ec89950ae20a4419686570c3615741878d99164a18d459d8b1d08aa12242fb8c61116a2cca31ac55d132a0cb459285710522195c30d830f16762c7459e8455091212342fb876518c2357c5998b1509a618e4389861f0cc20c3c1138613070a1e2c21e45d78b1a313a29ac61f0b1a27aa196cde3065a175c197432d865a378c4fd88bb0f3d0cb64d58de31b32265432b861b0aba0c3c1488571115e18d42eb832d06e214d429c8489091a17dc3b289c88baf11e430f86610b1a0b5c26b8683057a192411f827906aa04cc2eb48af932a26ac4ea85710522378c32b861b061e284424484f1091a17dc34a8765115e357c4f848af9bc615741878a1d18c20cbc330858d05ae135c14181831446086411b826300fa22bc5ae4a238c3e2a1454d838d0c72361250eca9f174a2d6c1328d871089284622a89f196e2279e1318a8c93ab378c45d49c9939231845b48d5f16a527265b78d5f16b526ae6f184790cc226ac55e858d065d26d6543845914c926ae6f188bb13432e1c4b5c26315252026133880891770cbc16b858d0907120c5e248b59d0e14d23efc227116904b6210812c8faf0a843cccbc50c7a1e6229ec65916d9105629e8c5c875b14f41d6427d8cb226820c4c37b004e0d020b2c55d0fbe06242f58b8113aa1f5c59b8ba316da059430d830f0cb20e2422888bb0eb209f420a83ef1d191f5e6cc89d5061e1f5c2eb833100a6043a3efc7df11c311bc0ea858d06911f7e3ef832f106b187c330858d08f620d43414897973e15dc4f945eb8bd62e8241ac68917451f7e2ae818917022e843ef830f10e236642f587d7905a186c131826716da2a7442187d7117520b622e845516311f7e308832f0b1a120c0a682a11421175e30686111b3a0cbc2c6828287cb009c5ef4189970215741f288850bae378c4ea846b071e0c7c076830f0fbe0622413c63b0f991f7e2eb838f12d615742eb8de313aa11ac1c7831f01da0c3c1f2888517021f7c1688189904e2c1c0c488e08fbf22144ea823b047e0fbc4d587df08c2099c4168b9113ea210c0c28c13081618a45ab482d8a5e107c41a47df84c6099c44b882d0fbd26ae133841f107d0f9616a85d71bc60f923fdc7fb160615f44f843e588d60e3c1f248b185420ac2413c46108be22c22f5c57713e9175e197855d0bd6175c5c0882712d731d45d148278aba2214187860312d62dac45f8c5515160984413496b871a186c22a88711175232e3b486b71b49175e2eb82d7065d175e2eb832e90e30a444fa47fb8aea15dc4e445d79702175c5b64635871a18d22ebc7fb08ee175c11f887112d615dc14888ca92d710744f948cb8cb2366430d830f091a1d946af8ba30c6a2d5a438c41d173d21be35b87688baf11dc2c686210c1a0a0c15e833100a20d5401c85d702e604cc13c864917451fee23b858d0c4211540b28b6b13d61fec11f84d70c920af23fdc60d1cad17ae2f582d1065d1e2e07680ac8bd715743c58871061e098c13388cb0bd60cbc442861b08ee08ec4b58293052221bc04987fa92d725ac5b645eb84c6099c2f588cb88a6232a442c8850aee15cc4f3496b8cb212ac3298d5f0df22d5a2f5c61b0c0618441c6896b052217ac4dc496b861e2db432588ba919711540b28a8b104e2f14150809302ee08ec3018e189177196425586531abe2d5a442cb8d0af627c2438c32f04c60b5c2c68483178a24a23c5c32f08ee0b443c58330905b2f1415080dd0f6b05dc12a478b80a61e2c11d826304ce2a3c41680ad0126043a3c5c6030c22098c54785eb978a0a8445d455d80b621c20b2c46108aa232a096c09304f1016e012862108d61e2c012846b071e0c7c0768de302fe1884330830f0aba1a143da89ab117e2af42b4858712d617ac40088851486016c4d48a4b1a42059414a812c8bd717ac44b82610fbd17ae4da846108d60e3c14985ea936b2a3c130882c92d71084729412d8c2e04b23dac55d12d60092325c9f50af62e422aec02508d60e3c18f80ed1bc605fc310830f0aba148c2b4858b0b0e26d44428a1f00b626a43da8d21052a192a4dac62108d6148c2c58de3136a2756149829110dd26d65c08de311c211ac1c7831f01da1184310846b0a46161c2c58569071e0c3c2f5cb070313186c4fa8b91004e06142f5807d04760b041a181890b6e179c24445eb8c3604bc36d86751b5613c42f582369357162c63e417f804a05fc342841d1c7125ae1c78c748c6b102431a48d99b5617bc11b48d1852227ea45ac799029922ce32b848d1c3a2dc2456c219154122ae31d8de0913301b401c4889947e1154523417f82fe21c6012877b065d14e629c845508be2bb23bdc6210b1211dc291453995e611645b144418c2a1dea0bfc657004a1884187838f08d6378c18f80ed0a46)) (q (ReplayFast.packedGroup 6 0x2045b888d101f90bae174830a81fb04b419f8a4f01fa0f8c5d183ef0712186c4e684ab0ca62e1c1f8877101da0bac5858d6b115a11fc5ae839915410bae52789cd0956194c3b880ed044e0a1c0d48b0b07120c546b58b7308fe0bac5ae43e381fa04b419f861b149e2734255865107120e74043807d04fa0b043298ba3170e1dc407689a1042e089c58583151ad6357c23f8b5d1542211c2098399989a0bae1f18b9c81fb04b459e4081820a020407e829113c103f64b480fd13ce04b419f82eb070e1f5c5a042eb8be60ff429e883705820a84158867b090503f60968950810304b4082833f05d60e6404082910f3e0a441fe8389015a03b44fa89cf1cf22d12040c399025a0cfc04040e589a60a22040c3fd0712196430d811704d603944d884ab04c609f445486510ca60b24161839d01021e4454e8d6b090a03f422486d88f230e245a28a9c81cb0ff43e385eb044e0e2432c861b095609f4328865305820e7403e8087134203b43c88431168a210c19c833516ae02cc20980e5003e00f468747c78bd6089c1fe83890cb2186c255827d0ca2194c160839d00fa021c4d080ed086220443e38ae693530ba46a8439987320a444f243e389ae14dc17486390a420f8c0bb8e2e873325ac096833f0cb2186c1cc84ab0ca62e041c480ad01da2d1457947978b0e39aa22cc587053d0bae0968713025a26a419f89d9052202b4076879705d50cfe19f84589363098c4d8857d0ade26e24d8ca6b0ae226c24d4c9a90afa15bc4eb49a995b615c44e049a189ae36741418681027104a60948a711351225e3c88a25062a295a35ec3890d791dc63c88b0b062a2e8a2eec38916890bae1758ae1163a2cdc18a85dc88b3116422f845515a9116656b8459162d18d626b8d9d075114f632b853c8be7277c2b7857113850e661cc856f0ae227121cccaef0afa278a175c6590cae2c62082c10509ae16341698173050504162c684d71762135c08282d305d50d26592840310390bae2c6828302e22afa082c2d3020905967308646820b135c082847b0c3e16342918349050605bc1aa8033026601544ea816505d6289a0b2c2a10a4e11ec30f858d0a4604b41a68db302ca1dc41508635073226820b2c30f021203b409685f31b660c3c08480ed0c36059431a88971167098c497477194660e6452345f39466296c44487710f7628fc3b385f2912f225c5758b71071223444594aeb88ba115c5b0463f8c4e294a1a4c63f02120d24324847b0b1a12941698ae986460d321a4c58d069238d202dc05b0c922b6602d8ac986de129231fc2d30c7d2b1622e8b7e9587115c68d4abf8456053245ac139179a039a31fc58d025a175c241863f072622d2012c02506992aa631586271535280605682a1020a02e412a412d85aa04b2196c481139212e418a87790d6e0cb23cec43109021e72196ca35100228041968a8b87163692525c4d10b2e156251ec6590cae28f24fbc62b0c5227f2196ca3d090228d2096c479025a0e3c6f18109047e0b8c324836f080e1292096c12d044608ee04b81aa825b08ec23c812d07de08fc3068543065a102633d82bc825b08ec23c812d0a4e1074196823f0cf62eba096c12d08f208ec2048a47143227dc20e85431ab5286651f88bb890228e211dc47913e604b411d8097122d08ee23c823b0c2206ac0968a8b08f209e445d8a4714320fbc48989111212240c525890683c7078c15a4a8f80da085245dc53508f22a3c55485d70b1a0d341aa88bb026618fc6074aa98b1a11e430686110f9236740998354951f1634096847904f208ec1f783850c1a18442eb87c9057a367429380ed069a0c3c0c88a5b11121dc43dd8a3f0ece10f2545c5870a82135c15e4a718afa287a50cc45f08aa2862533c4d70301292e1bd8a4a949f196432b8b6a94970c544e44a438c5218ac5404a418cae2a1c4da8a65091a1d945a2412d88f204b41c78de302120b8c1b78649094a384416b832a9013098c40449f7893a0e346c088b58c3e198411584d70c2519c61c684791c210e962108d78865b10742a183a4825b0cb40968da10bd717ac2b78571139d17ae4fa857d160d16de2f585710ad627e2096c97d05aa16dc52085390ce22dc40968829117e0984546412d88f204b2338c61b08f219c41f7823f04f20e3404988b513ee0a444ee83f90ff927de1f7823f071a18341c28659091a1d944fb8a4316ba2d1407681730a860a224fbc48107f235ac40848b596ae0fe4421467188f222d4338829113ea27ec4fc89cf08120dec18a89c913b919c645a86590c3611e424484ab0bee19c44fb8a4914860c54525840916b631847338b5294972e945ae8c611b0e2e74423882704c22a82524c659091a1d9422886b708f212046af838b08620c5407680ad027229b40498da51021290e585840915cd27de5d18ba1160e10241bd8b57090212e245ac6590c3611e43308587142222d45858ba3091a0c543b28d5f16ba27ce1c68e10916b0a4455e89fa8b6f0b544f989f7116a290429c85b7052227e44f089cf06f60c544e489dd1b0e287613387fc939312043ce8d5e8b6f27dc32b861b08a21ef42db8b6f1d2e2da441389e68b6f195c5218a49062a272430d84890b6e19041168479143a0dec1a08023027a024c1338ddc94932b9c6c382671021290e32b861b091a1d9424084310716) (ReplayFast.packedGroup 6 0xd9439f831a8787185c02d86890c3a088c20481ab021201f404b81350a7a31f42b483c316822c7422e8c3e80b736fc02d46d98a160caa02dc00700b60724334c9ed052229420e4c8bf0d12001c6e284090176042424e82b51b362d945a68a9718a620ea02dc66d00b607241e183c68ccf31543018420848719a43338a3914060e2c2188631048636c21e3c8fd0522245a1e1c49d117e1a2430e8007044637142048d97035603b45e6818300fa04d404b8c7d056a366c36c83c70b26084c2e5873318b20eac5d9862507de0b6c16487690d6a1adc389838b09020f0a389cae71bf62c5236ccb57153a314c42143c78cc214fc1e3848108621da43ac819314fa310440e43c7962a2d6c4128c290eb616a45f68c2b16a6149c62e41c980b607241e3468588f614fa1fcc52717850f1e4f08291147d072602d88bf0d12371415a8d9b03910756187834e8393088c0d5809700fa365c0c18dc50cde19b45a08b6d151a20a458e863107f2028c1c38c250eb61d542d4875f18562fac1e3852705820b6c183405b8d1218740038661021211bc251840918fa0e143068611050e0a1415181c90b26075402d805d0c5f014463541c9854605dc0d48109081211bc45f86611b4e14fc02a83231c6a1c041b98a3b0c5e072433cc87114ad18be52c829113f10726267866d0cd2199c0e4829113de26ec31785970432284c29a41c98cda26b452985290b2e07243d3853483970c540e541cd8306365a0e4c4cf0b8a07240e686790a691926442856b0ae215b44f4463596de10c45ad45f99ace10c2210c09308420d8a2fbc1d7004604ea2eec07d0126064c519453f8b122aca29ac4cf0ab10756237810903aa0c42251c46f02121edc171864915910d2e1a5813a868312242678c1c857b042415e432d85a228aa161c86f0789073e2fc845082630c541638d3b15861d6c07685f702620a1a0b5c6170e7504b60e7882a8257185c5a140fd87ce0fa41b984a2810328e44018a0314323692003c007021204b407e812b025a001c04080fd021211bc0b5839109320cac171416b88de1a240848649094a0dbc17186030a8605aa096c00701c30424204400792fa04b40708641000e163416984d703220a0a096c99501c2190400382230c3e04b42a085870c6a14fc291412d92e204b419f80e10c82001c4ad8999129a0ff418a837b0ec6272426b82230c3e19844b385dd131d042e1118bbc81c30b0c4bb82c3106a0b0c5d18b6d0a86042c070868514ad03862a1812d105a042c1a08a1f145a29541bd8689117e2f0c0708801146a0ffc19643418a8604b441682231b8a2cdc5838ba110860dec1ff868901c2365c5ab8d9d01da1e72161c97112fa0b0c29a868913350b0e161899a8237046c61442c3821604b42a18689117e2f0c07082c3143228cc1c48a251472280c401831506810b0e34484550cc2088c0b58d9703560eac3198d9d00fa0fbc076813514220b243b4876b0eb217dc61382c28d0b135c2c381910751177631c8d710c2514fe09a81aa89071d6408d839c8813088c15ecd9d0231078e3b2843a823701f40d5410b825a08b408582bd0236042423781391786027208dc11b052204b4116810b0d120af44be80e11786078c4ec43419196357a0f1cca113c227744dd8e5b0ff9046e096822d02161a2429a833f057a25f408d85eb0812078c29e861b08a21d642508777091a1d7c344853519422db41a083aa881303b430d853d091a1d9434480e116da10c45ab411b8a7a046c096822d02161a2429a833f057a25f430d856f091a1d940708971062a357c4b3411b825a08b408586890a6a0cfc15e86890a6a2c1c344853518ba14f465085eb02360a444e7411b95c22bb430d838902350f8e2cb8b0086830fbc070842906820f8c1c4839d010e208441f84811c510f8e53c8b0f10320e661c584811b490d0656d8a6b15c6396c40742c988622b9c2ee8b1485872b8458e8b3316760c5463042bd8a8603f20f1c5870d0a14fc31a860502d505962cb8b7a8257150c2c682d310cd03f608580fd14b5041622f845d142d03f6095812d000e042408280fd0216245426b846f010211fc05682bd0cde28cc1fe8a59144a0dec25c87790f7a0594293813b07c619ec0f142bd9a421fec519845d07fa1284228813902761eec3ac807d02ca0e8401e8527058201b402182bc8257242c085c105025a001c07e810b170e2344161861b0ff604242378b3d08ba12ac3268ba516160dec16483f116ba04ec1c8802305c60c3c1a0410b800e0424056810501fa0e640858109015a186c3fd84d708de04b4389845d07fa04ac32b84510eb204e409d807d07420e7401e82c10bca01b422082b50a4e1022095c10902550e660038109015a25aa164c4a10eee042423784b908fe04ec71d83108587195c5d140fd8212120a040c10908de23841884007810228fc040800714b5023e26989a8800f0414040812d122a291c51e833f14ae1b641fe8007144a0c5452c837b139228e43b18a5305d218e426985370a4235440bb8e87178a235c2098d54800f0ff41c481170b0e150407e8903062a280c241862b01da225c561876905820b241618759073209941ce821f000e023a36cc12d146517ce2c388f2890b021c61444838a82161c1f1c22b0c690e6643382bd01da132c6d88b4481fb1a645e24081820a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc541c585f111fd090e4fb84cf0ada115432c8a3914b20e2c161852f0486110221ac4350cf2235c29a473384ca1f9238cc6450e751c4e38987d70a6a19e438987190932279a38cc49912111c4e08d84a30a6a1c4c1fb8b408e2719e429a811b0946001c31084790c5e28fc4f08b6d1682061431483ab04c614ac546882716d11b661fb83fd13a105fe2c4817f0e55128e1c784a28cf308ec08d462f8ad2148c324453f8ada0eaa1b2c2650fd9020629d8080823714d430a800712b611741fe853f023618bc29e85dd05420d945b68679094212343dd87651d56288a1b2c5dd015a03b45e2817705420ff422e86d913c20e243eb825513e22774050862506c91b662ee80ad01da2f140bb82a107fa117430a80250e7628fc1c487d704aa27c450c8a390142189416140258c2a14bc29e8971122e26641c4813105222534246827d08f61d9401246cd8a7a1854148818504c612340e78a8d14da2a7c3b2838904fa11ec012c2c1004918be08d862e8ccf2a74325c26314ad18ce3cf89ac8c5f042405685f78a6a177645989168237001c29f895b0a6a038408d453f8ada192a08dc485177a046c1fcca9d04ca210a08dc485177a0ff41fc853f0232060c61583ab0f0e18ac328811b10190fe6242862307fa14bc2cc8131129a0fe44cc4599977a14fe4148265151907360e683aa804b1624012834d08fe0c3c21c449982120a14151846f0f5e0e4424c86d905c514d602d899a89db162438c44e985d20c0a25fc63d1b9d12e602d8b86890b088c5de8434889305c43b94435978a0a840bb87df0c7a28021fcc68d07310f0e3eb8868875f1d9435e412583de04920e7c6170cae073a1d5c6471ac630aa1d2c40107e6207a1ccc58913d50cf6318833c86cb1204161433d81460b0a18dc18511f90b260c2890a85870b0c21d42c58bbe2faa124c6cd0efd01760038b7880b7016c0038b7900ba016c4bb41cb8cae072a0e4c10109f2121a040c2e90a3d01766df805d099e15b432b805b117e02040e4805d0d12016c30e8007044610240d58097026a31f415a85930b960eac1f78b6315e604c459241c980ba22fc267856d0cae016c0e480818c2e2d8c4f28a93148e02041488451043e0e9413088328393198423d853f00ba016c1118dc51b2e06ac0c1807d012e072410fc33d164907262b68b49170a20cc5928c250eb616a46158bed0a4e31745bd41659346300a040ca9316920f0c523405d8cc2042423780810f5e126424d86d900b902062378109099e15b432b861700b618740038689117e102463e821f0946164c1c2860d0c22369c1428287054606a40bb8055064638d41bb8373147601d429a8a931692291c1b2879480eb05945c2405b9b7e016c45f8007022e09ac04081c9049214f45a68b65172227b45288a970716120422a85710c360864250848d189a1d843b28b8b1b4a10c4319883b00ea315459642498102072402d88bf0d121874003810908de128c10f8c7d070a1834308838f0c92164c14282871b4e0a8c0bb8055064638d41bb837314762e445288a97165a2e2c32b861b04321174626421f8212128c308828505461874344846f18fa198456c86851c6a18bc25240818102185c02d88bf0d1218740038661043e14f4124847918fa15a41d2831b0d0a14e425084510ec20b241cc861d0d1211e463e85690c2e133c52482c485932db426782c886370c6c22a8a8d04c220a218dc53d0c2e128418d876116da0e665ab8a9d0732210a1d2c4790ccd0c6e26786170d12128424484510ec216a416482c50716120418d83651376203439d852707490c6e6d289bb153e06145f683af15350b164ee82c515090b264f08a8d058b061410c84e90c0613b2124c53d0c2e22fc08b866104d60b2c1248685025a123422887650eb20c6c30b82cb08a21d642468765099e0b141fc82c90712121421a80751ad62b9a21ac481086a277425f8ae684930b2c29e8617022e192424684510eca1d64124831b96da2d5c59b84310902325c03a42498c2e0b2c24480ef091a1d94250876108a21a2408b84cf04920b1418d80c1056a080c1fc83890d7a35ac076807513ba2b9c0c2847b0bed01d6228875909421ddc1f8819317ca12e403a814100ce16621fccb1514fa0f0e1c5836486371d6418d8389090a20944068365843218c435d431b962a29f4545881c8597117422a8b1c8493133c30b84510eb20924162848113ba0fe439d42c596822a3458e82190c622932124c249090220942428b1484932d0458e8c971051087e040805b0d121874003846f094631f41c286030c1a18441c7821f18b2172c15a421f82120a1c0bb82850546367430e868908de31f42b48617117e164c6d38055064638d423f837706e628ec10f89f516ae2a7459b8b99030a08643188c9908ba0fc42668d65108610a462b421f917e0a1415180bf1b3a185c32b84cf043e117458a89d9167629f45998185043218c42948597089a0924698421f8cae18743448c7d0ad211443ac8dbb18b204e41f7852700fa0e743b740818c2e016c45f83c31a4228e452b8a030ada087c51f8a1911120e2c250848d08a235ac3b087650eb22894040843108f61774460421f947218c452b84cf0ada348430b842d0212128c1c28611071e0a1c51981a908ba0fc441b8e73091a359416382c50596159c10f85350892) (ReplayFast.packedGroup 6 0x4327479d8c2e26923ccc61718211e561068054842f14b410b47918b66173a3c5c78b173e15d4582478b8ad615bc58447798fda099c482406b80d600f213ec45704f91dc631d85208edf0e3c08a476b89ae063c1d4476989ae1c620eacded03a91d8e0b784be83a306bc0e847618cb6195c567475f8cb2196c55d473b8b420e9a395c72b1646117c56f472b88ba118c57847198b0e2b1a227c44f164a118c579428582be0a12389c45d12b51c3e32f82290d7d1b3650a8a5314ae26b426881af0f451afe1c88c768d6f1a0c6eb813a8d0b055405c467982ae0452334c91704ce1fe2333ce051ced18c612d82570c5f056c05c4435809e10d22fcc61b122917de56482e28be30efc03b45d38ae2265202ec05d118e2c6a2ccc107063d0b2e2be894c843f0b2c10f45578452095a29acc2f075112e626b83a884ff135413f8316894f057407444a3879a184a242c9e513c212044ee44838b66174a099c13301d5113e22e845f15c110f601b8c32887702cc12a43f98122068a1e2c61104ad0e6630d8c2c86cb20a42408824869711bc15f42c58d0a2acc2378328857b18a44b342178aea11020eac62716a5073623a875280c3001c23a806107de297a030c00700c2105c00381cb88ea297a070c62916b5028e3028dba80c3073405180610cce0382051c06101c2088c5de848507f10186003868f01c2028c30882170bfa088c113806108760af4319839903aa115c162829104c6072c53642c58712115c26786570c2e280c1e28a24857b088c11389b280c3198400384750d1e028c2fe8683044e088c30880e10b260d2c4d986330ada185c0ea845700c21cec29786cc80c30184501413184c62412051c13101c207342ee40618d1e11d407c806118e2200c51c847f014507565468263147d0736003868f116104c600380e1090a0af40e681d50c461a3c1cc8599026229b4311868f07322ef413287ea83ab121453e8bbd06c9073615e800708ea198434787c301c2164c0e6800708ea113c22b838909061da46cb81831b3a06ac16280ed02660b040ea843c889f12142cc41cd890a29f43158b3b0ada14bc0e643c58c56113a19ec63b0a39038600380e10c2217f411183c5067a1a2c1cc8b3d0876296c4c9896f09460b140c289fa89470b1c5854499884a1f3a21dc7b70926124408d433d81c20f142fe800708ea198419e85930ea50cf60038475067a1a3c030433d8bfa184400384750cc21a3c341833d069704241a582e2878b001c302823a81c30384003868f08ea0182162c2c51a75038607083c5093210ec5d18b7102622c2a21dc00701c21a3c23a81090875126607083c5167910ee143813b17e60ad21e2c00708ea198450685930a8a1afa070c49901c20cf20f1c1e309190cf6003868f08ea2d7459e8b71070e115c63884c908fe109442380a3154212140568a5b01da10ec70b40a388ae0e1c31880a3067a0f14076876102721d5c6254499800e11d424c443b9b6a10ea24cc6870846132221ac051094d10c634384271b75038608482850546038211dc6871871038600381091b4e015419184911c6901761c4838b1625009623c8362800f009402e8007004a03845c8417f821202b2070c025000e038429a82270446020a070c17f05421e640bf8bc502ee03844f8860308f20594500417f8bee08ec070c025000e038422e8b2c81c303843eb817e81c314d430a8025000e03840bf8485015a03b432b89ed169a2d9433485710bf105fe01280070a6a020c00380250a6a2ef454b82651075038600380250a6a042405680e10107020c5284165812630c2012c22b0049046e34687a080eb0fdc4ee405b8b820822012c05b170201d43eb802500ea361c218805b1012046a03ac05b13ca001c012862108f218bc218811b00b610d40b28bc502ee27c431d849d03520a8403a8a01012604f45f982ac80eb0614267822d0ef601d42ac87950d6a30ac133852f02fd05963878617030a0a441318a81150e0e2c24c852f15221dec53289b514820c540b24499948611e41d5880907de024c45a443180b612e20bfc47902fe0cb441743c38b121caa012c05b1702126401285350236016c25183c30aae115c21885f08aaf1f5c2ab4499804a14d402d8499094517c63eb870e804b17c42b68535023608b402d8617164a279410f80250e7517c629a805b021202b44b5811a8947254c1f98b48886b126425142c388021fc2121c3fb1065046e29a805b148e2ef4419848504ca2a4a02dc2c30a6a016c20183f704861c4c22a811b086227746c387fc8863185c38c405b80b60b0e12187130a6a001c08d82c31b0e2dda161c4790c4218bc4fa84550cb2185c14882630956194c5ab84310f162a7202dc2430a6a19e402d811b0586361c13387d71bb90b0e08d847904861c4c22a85350cf210d4049813901da17c44ee8481071618a431982c305422f1405087b48be315b422a86590c2e0a4425586530862259a21ac11b04861c4c29a8a1d0ada115430b82910e7614bc4b384550cb2114435b8481071618a452483c517ca1dec0638844848714d412184030cf2046c21a8d87100510d61fb8a38848719e452b87130a6a19e408d843508f2024c09c80ed1b0e1154216824305422f143ef8177143228e43128255071602841614243899e196430b89f71176090c3bd8903120e)) (q (ReplayFast.packedGroup 6 0x25cc679817902f603140288bd717a60bb41e58d031d8a12dc35684f51a6925e65eb8bd306b20d6c1ae8cff19fa341406c882a92e7050c0fb80308fe3030406280b719d508f61d883bf04791d0668385c1040601c400f82f71a0612dc06b87408f9f0d74622478f806233ca3a0c7f70fe21cfe34585d90d021f3a375c2f903ca33f234dc4fb0a0616c42e48d068aaf01bc02a42998e823032135c0570039004e00980e3008a02cc07580c11a02015c13782ef19fa09ac0db426f9a0233bc02b8051009e33ec5f48eb10d4e1ac434d85611b7a0df421684a90966127c682426b84de00720a5c24f19f2011405780c104820dc402a805719de1f540a281f902023214752811702960a64676826b021906860fc8e3c808b155c0758557197e011402580b301820904680835b06b20d7c67e8cff1a120bbc4158cfb09f614647588cf30d4e386c0d045579a0202cc1ad835906be33f467f8d0910561bac31d85190aad1bd61ab80548dd70d741af8d051a12007c3804321827e050c67580df1d41079603382bb06b21bac67b83d303ca1cfc3a68e3d028a051c0a1814119f234146758ced06420c742a4cd0301be3a8a190c3590b6a16f4684870117ba1524190842d1d2a1d046fe46eb80ce0aec1ac806f05fe2fa43758d051b361e3c0a28143028233e46758ced01be340c38086f51a121d3471b836105be0ec42848bcd049e33ca3c7cd9b01820bfc5f489c500ce0d6425b86f50e9f1d3c27a816c8dd70bfc5f4806706b212cc1be874d1c6e27241b041e587a638dc1b083b11cba07940a28143028233e46758ced179a0904127819b19e507961e9835900ce1a7c3a4830100ce0d6468181e50de90f4e0f781f119ea0b260bb8cf283cb0bfc5f4406999ee01a40fa85bd02ee081c0e38cf4836705dc0b781e500de34041ad8021038a33d4683864f19de019c5e1820f107e07ac27d81a50cf60ac4154826b036607ec68487011a0a131c259897912f614bc4b941b383661bec7208e371ae60b840a183b1047b02fc675401182de33c44e682f91a0e0bcc48a805519f6004401080c105ee08f40e2818b0dd613d409f8d011a0633bc033878e847b05bc0bb8cf105f2341c0bd82f3051224544e78d0102f20bdc6818dd911ea0f4c3468cef0b9e08f425b868109920b224e7ccf519e233dc0f281c711e927360bd817719ea060c0378cf703ca071c17c82f31a0e0a2448a88f491271c0444949c9876627161808d029387018c00c41d383a60b7a4e0c0690b820e0a4dac3011a0d26c627f8915179e074e0e985308dc326c438386e0936339746a949a986b634024d2cd051347051c6774997828233b46a28c0c8fab05dc67a47038dc213fc0fa85bd06b61c0c34e859c8f1f12dc0b643dd8f1e04321e9c7d5054a0f4a1ebc57b0af2273a1e9c519034d0b26164897287970f4c1e5861281b30f5c1ee8dd0819f033c66c80cb1a55033e06c80ce8fab265c28c882b034e02d419d459987c2184a19dc2290fa90ce62378598866b0cd468f83391a010cd619d833519fd265e28c8375132e15fc2d949a180c632242ae49978a320dd42d9817b062d264e06280aa903b05ec38c82d88f5b0efc4af474b82860edc055431d86b6379a108c74b04220c722aec335103910e60bb816f03d50dae1b586c6850b0a142ae40f181e21a8400282dc848b091462340859b720214445438987121eb421c498d88ea126214fc2d3053d26161638ac492ff0e1c1f9839c92ef105c3e7496f88e2105c3e8496b858227ca40bc617102d25462c88d6c868b009c1a249498a063392490c68d1531245667884e319f52336466846116c500ee0df8d8303d601b401d48f38d02173a470c5731d1d235e259814702d923466cd82b491970dc42d848c79ac62fb2460ce4717dd0fa617283e8917f06fc5e2401b84de006a45dc06b01d50d961b28832916f161426c83a6916b0c3c3a248b388860cc20e8c28d03a122b6490825e915308946cb48978b1e0ea216bc47705ae08fa142c159050922261c88328910b0e34439c63d01660fa2438c6210cbe11ac341486f88d211d408747b3871a1eca124c4570712133c1638d69062a0922434c3770b5d1cee26c873a90cf17246ff429f8b1a0a7a423c1fd03410f1630183c482d30da40b4484388ee09e241fc83f130a265c294898c907f20fc4c1852d12fd20fe295852f131520ee06380d301ae333a41ac36f065120be12782ac905b050c1e780a68d0f1a1c264482b86da0bb2414cd7b02de0a0a413c58b03cd208605980e8903f0b9c391481d86b20dfa40cc2210ec5203e2978573101b185c60985e30bc22caa404c0971b81200e3028d96900311dc1aa47ed854a0ab23f2c28f09411f5e32f8ca68683185c1a046f38de626442ba89488de715ac2b7894a859f0cd4167436786ce1bca3e4c35b076e1bca1b0c3611cfd05260a480a88abf157c2d7478f88f21e3a0b2c47902c909ee10d828b04f51f1e16a85f2848b091c1228d328f6f36246b447b588ca0e823d1c41f0f451ebe60c86468ba3162c346820f0ba11e9e2148dc88efb16143be47a385aa153a370c1f50dc11cee2bf873a884311e421043c388ee0f0a3d0c873116d1dae2c687c88c9f163c3b5454f88d62eaa218c63708610d4632b8c4c869f1a3c5e0400386a21a041a74001818a000c6c8854f000a) (ReplayFast.packedGroup 6 0x4675815b02ba33e46828cef03fa019c03b8cbf0f9e16d400b8d0916ce13ec2d840179a0201dc65f800519e600046758cef00ce0d6c09f815b19f207f471e8e591c6e091c2848de9002d01de680835b000233ac09f800519e633bc033815b19f207f471e8e3702ba341402987cf0b6a01dc68183b305c2302c27d85b11a110006680835b000a33cc09f80791a0633bc0338001077e34140af815919f201cc0fe824b1c7a37c471b80c5197e01de18082fd1a0e1b7c67d40019a0233bc033835b014e33e40ab8ced0002031c03b40018156340467780a719f2057c68284b306b6019c0008cbf00f2340c0028cf300a607fc0fb8d0919ea0bf41708cfb1c6e1d341be8383066a16d42af40ab814e33e40ab8ced02be34146808cef06b6019c0008cbf000a33cc02784fb0a0614246838d0903ca33fc06385f1033202aa053cd0119de0d6c0338001197e01e4681800519e607f40a78503136901e66778d01027e019c25b80c9079e03240028cf30e9601e405340bd82b60daa058c00519e60294682801d0d4e396464e8c0719f2056c0ab8ceb19da0ed40398148814b0014679813f02ba057c67580a519f1029e1258cf8814b10bc677406580ca33ba03cc13f02b6055c0af8ceb00e60c64682405f82b6055c67784e119d50016027800500be32fc05880af0041017e67780d304ee0014677805f02ba34140ad8cf9027e005472c817719ea06841ae8d00800b33ac027817b02de001405880210482030407384f708260bf403c8d07051224544af400599de0014675405986ba3af2002ccbf00be03140528d0902de05dc6788cf50016005435386af193a1c240538cf9000a02f402c40a7827e055c10380730151029665f80a7014a09de0058160814b091c09f805f014a1acc6008ced0402055c67c407985ee33f41df8d0502be33e403c816182de33c2058c053009e069c0bb816f02f200440108cfd016233ac678883901ce01e4209830119f2341c072815f122a1eb468240b199ea056c0aa815d0162037c67c8ced02c234146818277076624d227bccef06020bfc17c8d0319f633f4680874b1b261f22279c21519ed0166683805919ed122e06b8cee86cf0ecc1b3848b09f21cd206acd0301aa33ba1b5c0cb19d5091e0698cee814f0d7c68040a58b2a09040278177034e05bc67a8cf103f6029c1b580a5197d029e1238cf880b3014c02785c90a1e1c5c2d681770ddd001667c824700b2342465f805f027e05bc678800b0d66005467686a70d52056464e84f31a0a264c05383b1077e0ed40028cfd1a061464177882b19f633fc1678d0089c31b2c6764059997e138467c824719f2017c09f80590da113860fd87d4879307fc1ab859c8037056c5eb8bd302f605e40b7824f0e4633c41e080b706ae002c1d880c1003633f46418598803713fc00d82e080c7018c75e436b82be33bc1b58d04814b00840528cfd05ee0b9c55540a599de00840bb8cf51a1207ec0d2816f09b613ec5eb8bd305b60da405282e109c233ac0ad8d8f078214446e88d010792019c682814712e5138667781430d42019c68040a587620f0467580a5077e057c68241d388862f9c45940a599e233ac1db8d03077e341402a836f1a0233fc0528cbf0602074c68340a58576002c0db85050e62029421b420782ee33d40b78cf109c21464103889319f913860bb8cf502de33c41d884b519fa0efc6828701095a01c225ac37505d910ce0fd8d0903de33dc10384ac8783056c05f43bb8a06067a1bfc36f1a0909a61ad800b13861ac42b086af0a9a1a9c34e8ddf00c609a468485b909fe2f3c1c1837f0a6206dc15b845f0af20d0c3a185670b3616740fd875c84d30ddc682800b13861ab427a8cef03e7018c06988d683a71c0c2dc8cf700de074c41c802083a733ec15b89b082cf341c25989c081570dc438080551a0a055c1df8ced0d9e01dc67a81f110ce33da03ccd0119de050c063835b00ce2754679824700f202ac70f81a10fa902ae67781430156029c1df80731a0a04040ac81f3040233dc684806f1af901e6677806706b6031c0a18bd117aa364427a84f70156029c219816d02ce09a41df83c10776001403c8073096a045c1498d05181a04bc67f86db0cea079435d84f11a0e13f427085bf03a5275612381fd1cbd274617b8cfc939f0bdc681414f829e2726125823892e70ec427d82e91c4e33f2385c143028a1b1e6758321849e33e2103c51919fa143c683805700a2013c3638cbf0aae34046778cf706b617040f781c70412081c0a3870b1a0a1584190831d1a051b1e02b800b00321b1c35347478b823402363cd010d8e0d6c1af8cfd0a323422363ccef1a02015c028804f001613ec4b98cfd0e8e270c1d886ad09ea1b1c02381f919f225ec67580c5077e341471684a492f7093c05f46c78d8e1a7c6758141028a33b467c824f179925ce6778d010016270c27d81830d4e1abc3588e1b0a9a158469c8cf30a32144c6848d070b7214c4726891504bb0bbc681404b80de32fc0058d0100ae013c025835906b60d741af8cff19fa341468483df105602fc28c824104ba33ca256c06f197e33bc680805712e633cc4bc84ad12f633f2256ccef00de32fc06281431a02015c028804f00020efc76283b11a0a1a9c358869f0ac207ec68482510b6a12b4252497b80ae01bc65f8d0119de))) (q (q (ReplayFast.packedGroup 6 0xddc68284b300be0d5c3a7838280b702a467e80171a0e015c0378cf71a0207bc0e3835b00b502a600b80051a1202ac67b80a91a021d0467740a9800a342402cc3750369001600b8d07000a14046798161002e341c00284ff19fa140467989cd002e341c00284ff19fa34042808cf302ee33d4677800105e60bdc67d8d03096e01641b68054800b34040028cfd002e341c3818cf700de16e402f836919de000402a80a919f60bf4681831d0e9a38dc16f82e105760ecc1bf8cfe8153001467e80171a0e00043818cf700de01542dc805f19de065c06a8e371a0a1d341b7855d19fd00162ca8005002e341c68085b919de0dcc6828d010966005c173898b12ea2ea4008c68b11e50016002801119e5001600b8d07000a02a467b85bb01ae02f438340d780ca082a064c1f106b6140c4e0874d017b39740ce401783ea02f467b83d301ae33ac6808cef00be27141ad81430192005a05ec141017a34220a0cd0119de0004055820519fa079467f40bd85fe33ec6808cef05f233f406a81e51a0a02f467f40d79a02080467780d7028e05046828ced07be33f40f28cff06de265c222832881af080406b8cf705fe08241038d0507be02f2104ccef0dd633fa103c0d719ee00041028d0905f20bfc67d80d519dd08161b885568403000405c80df1a060be467e8d0103a6080468284c107662572100cd0105f233f467781e519fe07ec06b8cf705fe02f20fdccef0002051c0a08d0519da0dbc14c8445093d035e06b81f585f233f20e9ccef096612dc2a48d0481af0c04677835b07a6017c68184b701ae384a0cbc35b0db9059e677835b06e20ddc67f8d0503ca059a092ccfd19e607c402f835700021b84684837106ee33fc68282bb134639ec71e8df51c6e0b7414d823c80e734241b88cff06ee341415d805f06ae00045e88bd5032e05bc0bb8cf119ea07bc0e389a300e639ec71e81250b821bf471b8bd905ba0b7c2aa823d077a0ee41df844d19d609cc19041c999ee1704032837506da342467f816f02ee33c428b8cf482930364682835d00be05bc678800b03420dd41b68d0919fe052468385b9003226843588cfb0ac20e0c257825c836b000402a40d986e62f5c5e980d905d90686000801500a9066600086f4802b33bc0698015034d05ee1e88d04802b05bc678800b19de340402b870b002a39640bb897919ea068425686c6819b07c403280011cb2397400e819b0182033412080b682f31354141415d836e33fa0a9c14319dd0546198832b08da0c7a058c4af06ba017c34f87490d8a02c419983eb085a07241d884af00be000471e81c91cb20ed47588c3d19d5052600d8bd717a60364682817902f60f2c68184af1a1205dc67a81fb06be017c17882f919f632fc02c8be3072237441f08ceb019a054434b8eb080b30d7c67f83350162154c15c821080370bb441584b500a20d5c1b98cff1a1234140a48cf302ee05ec67a82050aa6006c17a82f905e2340c65f8cfb17d212bc15c82110d89006e0bb8cf503f605bc678817b1a0a017c683815d197e002c02c815102a633ac00d8cf882bb341c68282f305ee33bc2608289122a2bd20a4c3731a0a0d5c02f81ff0292341c2dc8cef028e1f3a0a7c50103fe067437b85650791052617a82f905e2340c65f8cfb17d212bc0068c8a827f151c41f8d0682033424078c35f040238f206ac4b3028e33f41ad80f109fe0352078c4b3028e33f415b835b05be38dc3a686c30b720356683830106ce340a05ec00106de155c1b780bd1a1233bc67e8cfb00022f5c5e98cbf01aa13ec2848cf302de01546bd8cf102ee069c67a84ad03a6365467540d586b6017c069873c817b0dbc67e8cfb0002155c183830519de1724000836f0aae32fc1ad805f04a213ec39e80c1018a3a8c67540b180be33fc19a835906f902ae1ba80a98002155a053c36903f6029602f8cef028e38540f94079842a0d6c1b7807719fe06dc39b855100f233d40fd85530b3d01e61b78cff036e1ce4358805f03b23b8c678407780be000403b8cbf00f233cc0b7817700aa08546788cf506ee0dbc0e2800b1a1233fc0fd8553036a1b2437d407989f614241288d0880ef000467781e519fe0dbc2ab4073838e082200bc3b701e1001600081f50aae33da000cd0100be005c1ae8d050002029465f4001800233f44e7800519e6340400b835d1a0a057c67c815d19d6092c677815900e6017c25b80c91059005e680813f19de005c67c815b02ae057c67580731a0a031c03b8d03076a02a43698563180901de03b8cbf0002274200bcd0100be005c03b8cbf19de000467e800519e604fc0fe810109ea01e4675815d1a0a12cc0b682f70916340a03cc00519e6340402f813f03fa272203bcd0100be005c0028cf3027e37cc0fe8cf902b6055c05e8ceb19da019e00e86a7193a1b9a02fc06719dd005e27d800119fa34040028cf3002e32fc67782f905e60bdc6838cfb1a06140425b8d09000233f4680813f00be20ac1d8807702021a7c27c874906fa0ccc1f5842d0936121c6824077800a33cc0fe81f719f233d40ab815f1811017e680800519e604fc67f833505720df43a687490e5a1a7c16781f719e205c467a4017802e001467981fd033233e405e838100bd005e00b8d0301aa02c200bc00119fa04fc1778cfb001a3af2000cd01000a33cc09f805306b6) (ReplayFast.packedGroup 6 0x19f409e40058b5616c41b88316800300046798015002633ac006800519ea10cc0b040058592000600a800103fa07dc67c8cf5000a33b41408bf119220452002c01319d600340028cbf19de031402b8066802b0054024801319d6003402b8005197e34043c789a919fa0d741af8d051a12146406c4015802633ac0028cbf0196004c6758153002a33cc0068057000a32fc13b8c00802b004c675800d00ae001465f8cef028600c2009c005197e33bc069801519e6006470d801d048209c467a80130c7a33bc6808005197e2f5c5e9817d079a066c681804701e500560028cbf001a005c00e81a50029007600b8013001a001465f801d19e6005431c8044803b000405b8013000a007400c8ddf001a005c6778d0100260ec402b8005197e0d6c605836105c2342467f84fb0a06341c4338cf503ee00bc0a3817a808b00646ef800d002e004c1d88005197e2f5c5e9801502de13ec6788dd107b633f402582e0803b03ac1ea8cfc80331a9c0068cef00ae001465f80d30039004e0098017801a00140384013802e33f400080bf01720304120800d00ae001465f801319f2093c679801d0d4e386c0cf800d00a20162009c00d002e33f400080bf017201141208051002633cc00c80598a121a6c6844019801a015c0fe8cef028a08e2009c00d19de05140028cbf1a02000405f80b90182015c00a84fb002633fc135814b1cb2040200bc001017e02e402280c10482003402b8005197e005c1778cfb1a023ac413786a71cb233fc70d882b03f613ec00c8cf9108e33cc078814b1a11006600080b9002e001465f80bf008a030400682ef04de33fc41584fb19f6015c75886a71c360904127819f19e5005e00080b9000a03aa006c05919fa00340da8373134900360cc8017003233cc0f880651c7a001465f8017003233cc6808e59001a33ec02c8cfd05de0332006c00d1385016668082db002e0064000812500a9006e21f810e8033340400b8203000200646838055039233f438180728033006467e80170406001465f800102de33c400589c30d5e1c24034807300a9006600b8065000a32fc289816f01b233c4682800b06ba016468485bd00360bd46814017800a32fc67b80171a0e016c680801919e6144c0a44019803233c40b88cf5036a07dc6808cf700b6001465f835706e6029468240199a0233dc02d80190002017c3538e1b191e1b5c684405f800a32fc00589c280b706d467e805b0032001465f807919e633bc680805f1a120ddc0538d0500ee1cd202fc1ff000a32fc02f8168814f0dc40ae8d0080f301e4340843880f3005c00c83571a0e001465f8717042a34242da8d0100be1a4c6a98cf302de33c400589c30d4e1ac46ef8561036e0e0c67f836f1a0a12cc677405b803233f40028cbf1a02017c02d837119fe06dc39c86b1048e007202dc35719fa001465f80191a02017c3498d091aa633cc02d8cff06de341405387d480ef13d40f9405b99fa001465f8d011a12005c6838bd717a60c3c1bc80790b9a172c341401b895e1c844e1401980b633cc00b8d07000200642e48d091a0207fc284807719f9006610a84fb1a02006400d8cfc80ef01dc682837300a901de1788cfb05ea340c0028cbf134602c200dc00100aa0b9400d4019802e016c6798d0100be13ec6838005197e0004284835b00ee342468280bd027e02ac67a886703b233fc678800b00321a9c6ef836107620efc1d98ceb1a0610a405c40ab9a0a00140558cbe817b34041ad81c5000a32fc26f80a919e2076467a80ab83ee0292054c00b1386062c28386ae80b7340427d80171a0e05dc67a800100b6342402a80a919fa001465f8d7b014e341403b836f0dd233fc2a9816f19e2069c394820f122223e42a081ac80b7172438b84390b0a16aa00bc005197e005c27d805b019102a600280bd197d016e00b80010a02140c68486d719f9005e00b8d09000202a402d8cf2815302a4000805505ce33f405581608153001465f80a9019333cc0d0816f19e202ac67e80bd82923402055c005197e09a468040a9802e3424000805b80aa34042dc814e802f001465f80011a0201541b88cff06ea33f40db87390d621cdc6fa805f002e33cc00c800504ee32fa00bc005197e00041dd801d04821fc4677400580b613ec00b8005015633da002cd01002e016c27d80a919fa0014684800106b601541b8816719fe1d3415d8e8a802f016c05e8cf3002e341c0378cf71a0217040548cfd06b613ec6778001019233ac0e989c10e9a1d4471b870905c21b041d8897b19f1032605e8cf31a0201bc67b8057015233f400b8d0719de03240f787d48193050c1ad869f0b82391205ec0a919fa005c6838d0106b601bc67b805700b613ec67781f101aa032202dc0a919fa005c6838cef00b633cc28180bd00ae01bc67b8d01019207c41ad80d583a632cc6f940bd815233f400b8d0700b633cc28180051a1233bc00080bd01aa33dc1028d0100aa33fc1ad83770576341416f8d750d850356054800100aa049468040bd815233f400b8d0700b633cc28180ab0e8e33da055c0a919fa00146848cef00020814680805519fe017c1ad83770576341416f814709661cd427a827502d9016e0548cfd002e341c6778001034e05dc0b7870b19ea33c402d80550042030468081b3015616d42e084f2815733bc0028d091a02)) (q (ReplayFast.packedGroup 6 0x149c14fc29f096f187c6c244b389ae062a257c1910e5112b62c381f2894707cc12d449f83e612fa248c4190b12124401c449b858e04fa248c5950fb9122e149808d038d121e234868288fb294c133883c88e7149c24c811b098e0ddc0084471866a348a222c445089b261c295898e820f11bc0838c6883330e440cc443f887e0a4414588ea8837106c5e04445880a1a34222844b854a0ac2222c4050c76046c2d2852705ce136c28d436585421c92089c38f08d6044a19ac36504ce0cd221fc901051a239a21ec57f0b42173a17cc2f9129e0fdc4a94435815e0952185c021061510ce23387ea885f21ac52b44198d1616242e744038b4a0b9c28f424384862d24201882484870fdc12143e1871e0f82067c2e90c7a02cc20980cf12da32e41c880651bfa146a202c9870a5e26620a3c093028d10062be819687ff11a426443fb886a131a1fac42503950fae248884087c3188432f8d8487bf18ec28e877107b70b9c2d743d584420f4e0c68d9684e7101413943d1852a1e721e7c68b08e613221e5c7b90552057c42043c98122068c721872e877f169c02a436d8b4e321c1b68744877b043c6ce43af890212f20dac15b07d9055e0ab813882d316443e14061836a05a403041b1858e06c212fc52f0cde0b1c09085e30bca236c70341fd8b222af2093c463058e07f42f185e511b635a2090c1b704bd04762408121198e112c3aa811d075d048609081270d790c861908cbc8777164401b81ea86430c843c443b980fa23221dbc5850d050ed634585ce867b069419e43b399a6034c69743b18196031c66e43ab8bc217a43d743a58b1201121d1c215073f1a3c15a4389884637221c1c18318bd0e0623e868286ff11a4058437d806e16440f641fd8af207f21b5c579099a1eda1b4c4cd0a52139a1b3c47112ed0d8630b8c1e86bf183c302860b0c223744290406b979a01aa1aec9af052a22321adc22517750d6636c89db07e6274a19aca19148d0cce234847107250c8634881d08497119c09540738c52092a034c07300d10c762cb8994829718a40a54319978a045217ec67d05690be61f983fd12b90bde06d8e8101710bc61d18392803300641b8877c85c32c445c18b5907e22ce216fc5371bd50b76310870485af0c6c48b42cf94720fcc51942c985920b3c40583f3100d0b3e1fa840115050b264028a6f07f629ea162c04f02b61c9a09bc137027a11bc33c406d924624b41fe891c80731a2c23985d906a601b401c42bb88c60b1c46a80a4807300e41a942b985ae18343b542b7883e01220c0c1bd09ba0602153c41f17590a762b98c4885370dec2e34275882609d214cc5a109d90a0659a856f15b909de174821684eb02cc04f80e684e70e345db427191861184592426f8ae62882135cadb0ad62b72134c9470ae6252a0bec6050bfa05f212ec6a505160a4c452425185260a3c504417d8c1618440be424f9142093c43f411382260b8a127c8a1051e282a125c62b150906de2bc81b6819f18e4067424788ae0e220e8c57103a1018626f8060837311c40dc406f80de00b206bc65d01ad08f60ed8a8e8473083c4134217881622120eac64103a908462c0829c82ab055408a407b8cba17fc30385ab0a420dd42d7402b86ee01ec73b800f05b600ac0af85568417189c10b4209995a0b120e7c579039d06262308188840f106c1a741598cbe1afa07cc47301f104d611488aa8037056409a801a840b180c70042018b0e1694173854a81471a2405141ff85fe32c20d8c4cd0a560fcc0d841fd88be0b1c1fe88ac83f711e4049841f0fa1052626681490a52177c05241f589ae32aa0f9c16f097107c634682130b0e07be2a085d883cb187c61a41b18362328a0f1c68d10e105961c78164817b15d405e41d389a621a428d41c9834a06020e3c6190f4906e620c836281eb116c07a81e2836f118c1cf41b58b2231f20d9c61f194906c62ef84e6816f188405b41ad811a1ed20d0c1850439067e5b780f511c506765ce8ba50b2e2e8a0ccc49b0671065e14a802708ce35840eb418b85a617ca0bdc5b1036105e623b823e82db086c145823681c7374412d40a38146365a035c06b01c5049e329876709561ddc09384ba82d3160c4f541678542089c3e2416180da1c520aec58102f1054e1148762829f2064394414b87ee0eaa0a4c3f1005d051e23c813c828736a444e414189ba1ba209fc6191511044e086811302b20afa092c65b0fc904061aa846d0662000a07bc5411c0503ce0d7804a81e311442f384e681b31a2c3c240d78b0a2af206ac63d071a188417982f1045203dc6e884be81631a2c05840cf882606e2066c493067103261fe8440818b137400b40bd86f6170a05bc68b177102c632e8b20815702bc11382a6814f1a342c5820f0bb102961638d6880f317942f084650f4901de11084be80e735dc039840108062c32039cd77168e35dc1ff8b1280d301a4418881b07e2208a034c069074a2052034c3fd1025019e0338d2d0196336a033c0d3018e3342032c6030c22096202fc61d0c6e372444f82591af6128c342405b9076033a02cc2950afa39a202bc2950afa009c2338eb2809715ac525404985a2210a023c58f0505011634687c280630fcc017c387058e118c1cd401d9b36176200cc585037e0c5a00bc3270e3d00562c8843c8027183c3008256801b) (ReplayFast.packedGroup 6 0x1fe2338263142d0166232846304c621e2013c02714c6119c448402788ca118c447402383ee11940fa4001801218cc26f85b5001214c43c680230c2a098c52b884b12063484482802700b20004189807f011610da011c84d11fe247419a891a8007000c01e81010046098c425846712050406131884b08ca118448284171215008e29383cf004601b61448270807b0024293884d08ca118423382cb1246246c20b80228007000c217803d04c600c201ec57104c60aca001c0030062098c4734031801223a2011c2d107862eb401e40038c8a008c1e682e30046000c018841f00820b8c0ca861503e6098c52b884b1206195c01384f10956342c33a864d09c60d0c187831512120e3c235812f14d100c629381310c96185432b845104c61d6448689030062241c20982d909d1008e00182b3001219141c086570c2a0b8c22887590d6a065400480230596107c020884d11fe249448d8185004e342a011c009004636bc44a8dfb111d008e00488ff124a246c16381ac80070bcc1598527014e1a3427685951c92084c17180090c8218542468567020201b400183ef05920ba4185400380120b8c34684ed0b2a0acc30a8527014e12342b3810100da0b2c0118003092217b4267848b13fd008e3ed887480070024171868d09da16541598615014e12342b38101059611443ac8003058206b447f400380120b8c34684ed0b2a0acc30a85270b12029c2468567020201b416585a51c92084c02a82030c82008c14280031cca0c3418382e9085504063bd83c3061e0402171c29103af0a54425406d8d1a03e4004864105960b8c03681d685c70a4414a88748597002448e41d78566195c34684ed0b4a149c724821300aa075c160813f00fa0b1441c41d78c2a0acc32b848d0ace162434684ed0b4a149c724821300aa1654101800903ae0c3c142881700462252159c00912510a1618782850201075e5fa80028203205c2ad81af14b9008e30a84f10d22002429385fd06be0ba416581010046075c2718924816b1ae4159407b80f602d2097c2e300fa03b4097419f833e2b42035c4791b0e024c09e806b02710f6e1c083cd84c61cca1c0c7e711fd0dc642f829511f50cd6013808d00010bce131891685b7174c47e42cb906e04fc1c3808d13f90a26232845d11a50a06151844884ff1194440426b851e0a34424424189b61472108c2a3023507ce131890c83cb09ac2ba82808317183c071409d813a2e5c2b78afe816b269c1468295141e001c441409d8ad615d457e407b85220a2c14989bd000e21b201ecd9906050026004818b088a00f42c084d30012149c05a403d83ca1114004803d0452175c269863b0a4e07cc05a825704b60dc4317403d813a111400482290bae134c31d861f0a4e07cc19e803d016a327c03d827f0a2a0ca422184c680a732ec340867b01ca380c2648053098907de4a1846710a507d6231885083cb1114004852709a6380c05a40db81b608120e9c04f0429065e487828b1275027604e800903172664296898e814f195c4ca40a18c4e263a04ec009088a027416a8196813b1114053809d045218ec0d28630813b11140c5863b0a4e0284179809c83370b2c47e40a1888a149c31d81a5031608a464f82ef05b6029c2eb825b014203ac03e844f12b6308c4b341978a4e134c14482110c7605bc64f83db0a39062e222852709a6084400480b5834a0f7a053c63b0a4e0ba404ec1a5193d014e17781d2807b134c31d81f3067a0dd464f4009801212bc222401d929a23f40cb88608013149c222800903e2062c01e801d00a611cc334401d8a4e161c34580550f2209fc1948469003900f60f882290c761e5c1008055054a05bc12b401d89261312007c9f3080e11ac1c083e68013111425784450c3e128c00487c70c1a181c3008d84801307d425184bb0c82111425c82290b0e00241b8842b0a4e161c34681f1001d002629380a70c8207d405a842b0692128c0b8809d0011003e21a830a8013003c22281f10d1a07d425c85870482149c00e803d095a04440f2846f093a0cd42388d491a8e344467381f70336002406886ec816b111425d81f509460f342c380b486e318f430f85270cba1354309827f02e222241b883a683eb003c22281f10d1a12e429382290b0e187c158849f1c8607d445882a5007a0b0416a85cf02361adc2d1846f05f210fc2f5895b04fa25c205ac68d0a4e1e42007c00f088a0b540fa400f801e12ec32084450b0e149c05a805109460f34215830b0d1a10d21e6c52700a20b94185863d0b0e1a3449085cf02de366c1b883e9053e0f3425b44a38ed2111221ac4b50b9d02d625d800f0c8202d4215844503e2149c176830a816b11140f8863d07d202d402a434986920b0e1fe82c287d3149c114858709450e060af80fc86cb104c1f4400f888a07d416a8645088a12e42938587095a0d9406f810d03e21a3430f800f0c0617fc21a85cf1afe0dc408f8380886b149c22284ad01be07c402a40df854a10d2007c527088a07d42c384d70e3212b41b28e43058208a40f8868d0972187c25182570e4624842e785a306e212f46c28103001e037c65444bd9c4a0e143b085eb087e20dc4ad41f58a4e07d225dc527088a080411481f100aa0a942c3863b03e6095a14fc67302062a620c5c18b0c02181c306829e8973062c30086070c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe4132892e86130bdc18442b386720aca1f8c40b0fa50a1e111828687872b0455783f11569068e49f8933127224dc1e18930826f02440d182b5056207d409b43ed9306100c4a5426987da09a44c1442b90b62164429812710a10d7613287d8850b0d74146828484d315d413444198c2a1eaa157c93f126e24f449d82af1261101e0b788a886d70b1c1b5440392b225940d8898a87db15e413443e787ce23ec2be894a87d3191c22087bb0cb617a43ab839b12650e9623683a487cf15dc2ba88ec8703179c32c865b0bd20e0455180a5154d00be32387bb0eae1e0429f821d169e2bf40178b2e874f1bc41d343df87ae0f7a1a6c65b0bd22a940528ab0858b0b141a643df95f615f44f643dd8b120b4440040a5858e1ffc05243d3819a01521e7c4a716f90f3631a8b84827f122409f88370b5231b21e5cb3b114e2cda1e4c65915190f0e2978126877b1bc419843b38cbe121a1d8c61716550e0632c865b15710da67488b64836b1814308815f03690c7e2fb831e86bf0d7c2bb85750ae6271a1afc35f13d215f457b435f8af215ec4e5434380860a0a171cd5705c6352a1a0c05104290cf62bf85d882f70ca40bd43398ada15ac4c1404585020112183c2f306720c1c67084ff19c50ce617980d3019634a42818d26866b00141d3433189ba0e9a18ac68905690c4e4018c58860f14044a442f387620eca171c5531ab9071e232865b051e071a16ec2b50562074c15442bb8a52133415d41b38cbe11bc0d9407980f2110216dc62907ee1102078c7bb0f7a1e0407842cb87e60482164c469091e130a162c82b06090a1e14388b9021d0ace4c085731321025e0f1876d012e1cba157c5970179049e1fe812680c311ec030408f8a6e023a096c54102590a7e26d833c852315cc1b440f58cb603d2078c61701e101e62ed80788193117406442898ede0f7201dc585007508267608208831315f40c44285851e219213fc8cd08aa116c469427d888217943158d970356060c03e880f038e29d2138ca2f05162ab201ec913051624fa000c001007909ae14888fc8003078c00041d790a60a54477403184d600c4427400183ae0002112c09308f204e2108c15f055107de49582650fed07d60ef8bc882b72df40ad80e883e721544a2895d031223c20f1c2250322365a0ebc52f130d07462128a5e839f0e44247879a81f31a3c07c407f80fe218c1468876835f06bc22e8465119d06be58f8461117906b60d6887b08c621e20d6c46508ce285a0a1c08d12fd04c601581d7135900060008998825f2b942b78b54825b0b5422c4107998e25fc5a0410586463312080c22307a50006721800081ff007c038408b8fe60994493406b89ae1f1a015c29305222122000c001089a00ac01e404f909a0a5447440458232088c1de403f92fa0ff44ad4031852a26fa015c5870a4e064429a4001800200ac0188039812e1b52018c001005600c4004806b07b500c6000802b0b120b4445183c3065a149c010830703c63662015c02b08a6000429380310c3e161c2eb82010f2e0cac01c898d1c96366c0b7829f0ea500e601887970bae00ac00480450322098c0828a2908c6286a018c645006200e4000800902020f2a01cc009000200c40ca80390d16002401f4045808a29942318a72808b117c22e8a62806300c4227802a806300240008007009e1a3401584530c82149c2c484ed1c9235bc2d28da9011601141e480310856008408840318bfe00c2045c2f305620b2c0af845d08ae0ce44b4403185d20b14158815f07d900ae000803108ea1a2c293808b0c3e161c3cb8a99076a31c40b7802b0ea5022e045803101fe040608c81d1073d03fe018800100120f2a045c001006200240ca80ff00732634293839f00720b9c2018d9b011503fe00480010d1600fe29384191c92169401cc7b90796084c35c40318002001c0188797032210fc322800900621e5c0008007009e080402a85330072064408382c10bd6002417989b304fa2a32018c001000e00fc21f83c90061022e40e8306806306b4018828d026100fe0008039007e00f2027c04f00a20aa40a1403f800e0f243b0812d0c2a12ac32881ad00120acc1658101124a022c0e7403d8012177201cc5270b120004003868d09da39240e185a51b5200e465a860b177a00f43058d97058a05bc6cd803e807b06bc6cd80fe8073000434684ed0b2a175c00382f30ec200241598031026206bc0f9828d0682249200ec27f14e6118444840018002007401c835b025e00f413284330fb100e600e800100461a34293858909da1f5c2d280390f4107ce0f989b70ada26e20f9c5710af62a520d7c131056606bc018411b813606aa00ec8610002007414a828f11d6046c11181d11b2d046e346852702320abc0b782a30806046a0e8c52702de05c420181f31b51007616d801d01dd06b613287f881df1a3415a401d81de029c0008615040622a40c1801c81df03bc4ca40398b120cc401c40ef8a4e1a3427685a51c92080c00080a70c2a122407788a9030606b40e888fc83e70a8c3b941ad8e4a08444a0413180122462097c68d0b1213b416e83c30b4a3b02080c0091235022e00481830346246c492892300fa261203fc295051e267202cc41f0a9d000e32b8a9c800313ec00188af0bae14cc1608041013e00040048027804e016403f826310f5) (ReplayFast.packedGroup 6 0x68a092c679027503964b287d312b1038e43c8125140902d62bc826e8143256c093897c813f0fac1e9409d8a4e113400084050b42174204cccbd043a2c1c2018b00811f107c08940718c420e3431e80b30452038a034c68d0879016624c853b098e11a40208d41106a343419b8d3e80a723d429588f6809713040af87b8808f0f7c0d88986807b131c24b84950d1e36a401e801f008201c201ecda901690086300860f1af6095a009c3750142004c01084d30a6e225c01e80070386072201ec63b0a6e1e5c029402180420b54231802105aa004c33881fb025a11e40508375115210cc023829705420a940ea804b048600f432380590a721eec3e08341071e0c7c38d86a3094a03b41a5830f00d209ec15740698f261b3202cc02105aa135c1a1404b88f21a3c710404780420b5426b89ab050500860108444807b1fec00387610c2a05ec21f8e8280430dd400983f50ed2028445484330042163c03482a1007a080c15581b30096118c16082f903aa0cfc32387bb0f821d5c35181d50ec2011c22080591a76328c5a0404b8c3e104c31e80b31042062c04f403d86ea01a415080210b1e1da400983f50142118c0f382c1035205f40bb84bf03aa0be445484330c8e113c37987bb07d211943c98197009600f2034c37500260fd46ea82f906ea00842c782ad05860ac40218dd503aa10cc32387bb0f821d5c35184330142080c1ba80130ed20fd4227876103aa19cc454861f058208a4023844100b20e841cd807d070a003441c81db09ae299c129861280b30f2c2e28270808f19b40f2809d194604bc105856b15c5010e0dd8bc480431da41ba801307ea028445484330042187c209863d016620840c5801f013e0854021402183aa0be400387610ff6113c2388440802702841ba88a90c82026400982a10ec2011c269879701ca14dc3c182c105aa225c2b48e2500fe07341f78059004201a202cc3750142026402380e505aa38943c185690582004c15087611152134c29b889700fe07343cb82f90166023c17488691c11011e4548669008e04b416a837500260a941508099014222a421980fd00b207bc2c781d50ec218543fd807f04aa1ea43dd8647068e12343b28567033e0a6c5a983f716f50a6e15788fd01e703cc4ca419f833e0f320f7c2d509ae0a0a023c44506ea004c02388a904ea0754101809901420a84219876905f238943b086470f821a8c379829b0881011e22283750132011c454827505f1062e30686070315011e454866906ea004c0f78099014222a421982eb09ae0afc02342eb9c4a0a843b087fb00fe110413a81d4857f0dd400980991c4a0a8405088a908660b0415f845b0c9d0afe3b087fb07c507be2c3868d03dd004e1ba801305aa26ac16142558ec218541a382ea802711141ba80990026375417c41cd88660732009c8a9002619a204fc28305fe0ea2009c3750142027c00984d30f2e03943c1830b05de31bc16f83410b5d004e04f80991c4a1da41ba8099014222a421982ad0406004c20584d70615004e1568413178a02b40bb80df078a004c12a830b1d2a0d0410a82b1094a38ac33e82be813f0dd404c8e25115210cc04f84d301ca14dc3c1863b112e0b0465b85690fbe0f8e03f81cc813f02641ba87691c4a028445484330c2a0ab4101809f0ec237540ea86470f761f0435186f309420a6e38e824f04ba0a6c1f185c488171d8430a87fb00fe0bac22087a90815027e5e2817701be06ec1a08557013d0bae3fd807f0941026645482eb12de081c04c42eb915219a41ba82eb115209d421b446b842a0ffc1fd42eb85d60d3e20b834e8617011c17d889685d70bac2c78783073e083c10180a106ea22a421987b905420c2c0ea82750cd10c2e01187610de6191c22087c10e3a097435185c50b2e1fa41478aca85d722a417584250cd10bae0508375115210cc3dc82a100fe1d8418587fb004611042f286250c4e11ac5998a530916237a144c68f03a621bc2644021811e0bac5ee8020827311e43f68093051204e2089c0931176051a07ec21701fa34dc0894471800e10fa205c6270d562dec14d8b9a85870a0c4148012839b185425584410ca217941cd895a839308a40e440fd871a102c31e80b301f901fe015807e8143057416a80a082f731ec23e40a1839a13542c08375014203dc161878308e205ec19a81bd06810b0e45480a1039a0574701837505fe11cc1f784d50cba187c32082c300d20e4c156824d01d10b0e1f7882105861de2247c2a1090f2f1405681771d2a0952239c375039a0284238c4d50c3e1c3c17c40a18142160470185410f06160426a81bd066902861ba84730b021e0c7018541039a057416088a908660284238447383822f12238c44f07ce10fc1f441cd82ba0b542c0865d0c3e07340ae8e031152116c334446f9216241421f80c888d714dc029446594ae0a2c49e446389ae011a22fcb6f1a762cea1bac92f04c622a448b430b8f2e161c346854103e2173c2d9837506ee131c185445b85fe0bec04fc09f01d51166128887c88af21ec0928a06889311ac2914445915219a2221c65b1281039629b80e485d714dc175443792b60fcc4b343b38d1e0eca21ac94d0936256a219c5271c060002217c7b90422131a0e8c45303a238920d8c98f12b625340d88966876b15fc2d0853b0769100e29d843c8673)) (q (ReplayFast.packedGroup 6 0xce2d383bf0a160454193858300663312025c65b0516128200ec0731601000600e852f13320074000804b09be1a3414c844c808b231c63d401d8096177419c80f906b600fc2ee833906b6012c07c8071023223240c1807d003a18ac4ad886100da065c323853f0f7626541e884dd00d223f200ec5dd00e2232403e822306720d6c02580f909be007453e8197008a2a7c2b9827d0202013a022c5dd009604640a5804480e3177419c835b009603e4038862b12822184036865b051e11042b9857b1332390c47e40718bba0ce41ad804b01f2226c530801d14fa0a3c32d80711c862a7c2b9880f070601e2038c5dd06720d6c53e804b01f22a4c4dd80710af60322040c1c1157d005e26c81bd002d01c6315892e80d3088c029c1bf0eea00645ed86b88097137c4a68081013a177404080530a5614bc000852700960e541ad807100d2022a029c0010cb61134202894103821cea025c0810c8a012c1a3852b0a5e15e400181830c2a014c4ac82c706e204fa029c0030002060c30a80ef040605c439d805308022172040c5dd01e2012c050407396f6049c599404b929a01cc202804b000101ce2ee80f1010201cc2ee8003014a029c4ad862b0d1e000c09083ef086e21841cf82c9051e07641438940814f00c40eb837104be0fbc1cf828902e5029601180730af2000c0c1880d07de190416c895b058e362c64d80d50a8e073c21b407381021774001818304ca01cc05280a706b60d7414a818d0fc5029e06c803104460a046ce811b10de1262052c0a704ca000c0c180a506b60d7412587f4814b15e40018183004604ac6c582c712ad01ce311865d0afe02c41bf83b51c8602dc22980d5014a01cc01840d58cb225c2052c5790762362c26682c712a9020604085dd0006060c05280d501ca06343118593050a0ecc02240a58bba188c00180a5009e16141d9889b051e0e7c53081d9050d029606a80030bba060c05280f186b60ce2052c0f10bce196c2f48a7d014a0ee453040f18af2362c163891c8103177400180d5030602040728e43009d0396095892881ab119c42640818c4619742bf80b106fe0ed405b84530792390c0408073050902062bc83b11b1613341638a7680e70704143405981aa09ca02bc621071e04d2025c3b50899000e0018013130d000e1ba80031cc6012a015ce851215000e4a68057000603f41ba8729068e00ac02c866901e2002416d8009014209dc4b340578102000c1ba8729068e00ac4be8057120623b44a58267030a1fac0d0880e80af004c001802b06ea1ca41a380fd010225f43348009122e015c04183f707de2184050807312cd015e004812705b6020c1f7805711e209dc47740578c2a12ac32684a10f52114435a8dab05b6049c0c2816b195e0ec416084cb0bde08dc03e80e5017a165402b83f104f207cc4b186811169015e30a842b12ae062463f80568103390c04041a187fa0fdc4a1827712890206001802b06ea1ca4004834712fa03f447e891702d6020c4ca83f70e7616844b38177010103f600982691c860f7a038c1f706b62562015c003002600ac03887291c86038e134834712fa19a407180f18cb6029c45f894081c7002416d894d12ce003c05040718056004c32085dd02320164721883f04d2110c55480c906720d6c4ad4059800625f2015c0030026190430a8445005620fc2a3835f06ea0d1c025808312fa0ff41fb80590b52122418d8c5a80b30164071800f816618f46ea80d5001d00ae2228003002618541ba872900120d1c01583df010625f41fe83f701e216a4244865512b601c44b340f180b2038c31e87cd01e1038e47881a112c101664aa81a111dd00ae1a3800901c6190c52383f7120e059c004805901c60fdc004802b120e03c605980f101fa0a9419d40f18cba01c2015c02b08dd038e015863f0106110402cc059007501ce32c804100e627842a780d50f3d01ce0c283e480b3188432c865b1a4228fc50a857f089100ee5238a33024e2892001c03b040e004c4c3801300061ca401d805900e6008c134868f116212c413a8009086e02d615e803c81070c6c406407394a2011e13a868f1162002405a804708b218a416781ad0c2a191c3dd8457036e038a023c2750d1e22c400482cf008d016600989870026000c01d836700e6008c72183df0e5209d4004894d063601640d840738006012e3948916808f1854566804714b100f6220880d0bce08d41a6403b80061ca4334402b8af615e44cf4003802600f4202833900060d6c2ee40038672004c001802b023210ba015c0830056098c039891b123e0b2c48e402b920a240c4fb812107e6241a001c0030bba365c08c87b905d206d415440039152000a013c26907d9000e1ed82070056004c30a8027122e098c48e891b124e24944268003009500ae1ed868f08361a3c1ed802b0562131c0af868f056200ec154402b804e00f400986410a8e185448b8263005623a448e891b124e24940c28c5b06d5012e149836a808f1eec0d6857301e2115c16380e2807b390c454803d008e16941ed853b084a1cfc0258da8808f00f445483db0a76004424c403d91520d9c1ed80130f72109402582a907b6009c01e8046826f042c09b41978cca0eaa0bdc4db0391052e32f83a4823b196408e400f871a003a06ac0d5042d03d614780f4825f15b40a5412d8516) (ReplayFast.packedGroup 6 0x5c72180fc804f003c00a801705f2390c15682a102e207a407e40178c42051c11281df03ba199c3f68bc50ede04d200ac00f007a033c0078e43002a009c00b8002804f00540078e430216036200ec63b0452069412b4015801e00f420f8015000611dc06d4015801e00f400e8015041a022a00ec08b02e22f6a00ac41f00ae18ec721808b003e0ad4074867b105e03945ee8240801f003c01e84df002a18f4059841302a609d44108dd5054a0074155855706ca0f6420982e505b20c0a00ec0b3082620846ea82a5003e18f415a80550cf6079c1b28177040900560078e430012137c17c802f0056075432387bb0f020074016898b099a009c2c8847b077600dc0bb80df0f2a0d5400a82c1064a0acc273402789be113c013402d803a003c016847b077600dc00a813b02ee037c0dd879506460452016c573089e06c200ec00f05f2390c00484df055a0df4150844f04d2007401d402b805e003c17c8e43001201b400181d50c8e1eec3ab802b040600b400481d505f2191c3e086a30f761e04721804511c200d414885970582265445f8d9f019100d60ea82f90c8e1eec3ab806d00c900ae004802f03aa003c17c86470f761d5c721806d0fda00ac016cb3b10be244c0a18964805701b400481d505f2191c3dd87571c86000c2c881ed00ca00d43c0804505220b04026802b0542013c243402b8ae600b4015404d801211b402682a10191019642e8961121e050c4aa402f801e0be4721800909be060c0ea86470a7e1eec3c08065005e07840ec8175066a0acc10e8988805f137c0ea8e430306002415a867b02ea05c419a81e9005d019600481d5001e0be432387bb0f02390c0c18045131608740ea8b3b01622962022c009008a0382016c231122d00ae00484430121003e004800f007a00ac052802d0006051c515809302ca20e411281db015e0c62016c20d083e18842c882b708ee374c1688609061a1bfc0168064814b107c07980030b2211dc16881e7061a05dc03c402b807a390c26f818303aa03bc134802b03b2077c5e28147068e038c12784b1014a0fdc22c402b807a137c077841f1c8603cc071802b02020972015c03d09be03bc721841f01e6038c1a3826903aa060c004802b008a39b405240f3855a0a8409c40ef883e11dc168830d02de01e2015c4df1c86038c01583f712cd03860d7880f1cda294a06dc2d1061a069403c408b89b618ec11481a504b6095c40f877080f305e406d827880df1ecc10b83731bee05bc21d40438cba0eda01ec3d50cd2010c0a7803d0086103c32084df073e072c107827504ee151a034c36500a9010e01e864109be1a3c1cf820f0a8e18ec07c83f5084a000c26486770cfe0ccc6c2403d9c86010c394803c8087063401ec66909be19042a3803d05d2104c0598873034a081201ec0690e52137c320806900de022c2c88547002e00dc1be83bb00e207fc07480af0f2a06ec03c4017808601b417c800909be00f4064801705661d840488231110d032606482f90ae6139407086470f761d5c22f40c98ebe01b417c86170206024615e8440811716442a3863b083e0adc23b82d11ba618440bd817710ae03241aa82f7006a022a037c0690006024405a84df00d2000c6e586410a8e024400482f904d2045c060863b038a2f141508227117e05fc45882ad04b214f433e823d027a01f403780dd016e113c01d8231086902de6858e4719bd02d626f80031b96113c00482f904d202dc01d8231016902de17c80f28123107c05b4069831a024406084df0c82151c31d81c501de0be4085811708f600dc03881ff027601a40888d850726111c00a410b830618ec004803d02de27c201ec06d05f2137c08582b30079042e17c8017021615cc07086470f761d9c0cf410b8f420be430b880d0207093c55b84b11466222c08e8a3e81df151c20f82b705a2374c3088171034a2f6c06f885705ee022e04580548123024407782f901fa04060b88bc481fb372c0c1800901e7137c134844f007604b440640ef8122063406cce250306002426f826905f2203401d82930855024620f8091016f051c51582ff02660892048c4df06b619042a38057001a09a420f81830c7600241a380f101de19ec340858501b209e41608d8b012202da078c0ad0156043a02bc65f00ad03be1ad834709be19042a3826903060024077803d01cb13640b880e481df137c320854706b60d1c0c1800909b605c40728091932a04ac048824e81cb22dc18b85a70651036620f86210c7608a426d81a510ae037c17b82b50f2a08341738525077e3a1c182810305e23782064c0af02fa096a05bc71d0a7e18a455b403d901a093c38e812f04a2231200ec1d50c8e1eec3c0803d0462087400e40b18eae15cc33586630cda02c426680b709ca08d41d040b78eae1c343c0861709d61f2c11783970f6102c65a888dd02862cc2052c0090c8e1eec3c0821d0f3214fc441828f14ae22fc507409187ee2ada006c53d117e1d7a000c3390122177400084df07f2003405840918bba137c00080a5067100362ee80010122042c09b800d0cfa077c1568157055100be6fc802e8163024439740a7931e03cc4a040a581220fe45df872e8143114446c83b0813b11ec092408b8a8e0b9c182407988f604ec1a9832302a901ce743801480e30bec658406991822f1a027cae900a9))) (q (q (ReplayFast.packedGroup 6 0x4c4cd400b8a4e00fc001803500be390c01e81fb0bf2163c15882ad0cfa080c02380e9015e1e541ab818f0046002c16982f905c2005c114872b001e04cc11e80ad00920f0c0ce878b0039003e395813b087207ac0768181035206ec3c583990785002e01e803500420304001858f022e003c01182d30452004c025823d009200140ce8d4f19d234f46a68d431ab2002c0a280308097071421c80b7030216ac0ce8ce901523562023c2fb004500de2c8803708f61ada01ac03500be00f4001864f008b116c011404185620ad41528794806b000c01e82d50047163c26b818f0505004632c83ae8007011c011802f008e00d401183f501f2000c0ca801107ea03e4020868f0089011e33480348023150400840458746109423580fe806b266c1c48022805f103c0e580348047008c025803d0cd201640a980128047012c02f8045004600ac4be804b00be011401182f90012003c0238acd0f761e4c4c384b300aa075401780571a4204a452b8595088201ec268855903522f1421f40478096017c0228023001e09ac02389870966066a011c68d0046107c03581950006162416883dd08ee2fdc44c8305061a0b1428685d4808b25f40268455007a017c015804b0f460112026c03d009a0f9c16985d70ad216dc027815c809b012c02683c7122e011e17c800912ce256c31482db008e065c06a808d02fe2182026c04b007a017c00487a3009a07ec247875f07ce01fc16d896680bf19a4025405985a6163430f863d0166062c0a98282809b107c16a858d057211dc2eb816f009901560f8820100aa069406f40578b0e048a017c1f10a821a3407b816f01be00ba027c1710662232c371404d80f20b12025c03f1335012626a8334808f110c22040458a7209fc484832d04ce1fba01fcca10a8600f60078986807723f40538998805b00b447240118d1e109424c84c70e7e004415882130e0100d61038274805f15fc37885ce8047390c011402d95a603d45b8401d8096382a007c01d001e266a00ec637047600740168453005e087c32f81fd089d00ce19f8037013900763d3802d07aa00bc0168033148e18dc2fa80331b920fbc3448c3b003a10546508a3314a628e452c8a15070e05242b98a2500e202140e3888a80671a2461d801d082a18dc2fa895b131e259c4a089990c5a0e1c32d828b04360a7200ec661003900b66e484290d1218dc01682210e5205bc61d8630805b3724208868919423724180844b09be065405c82d70ff200b466b80cb1a4900c60fc8062805f10746e4402d818e034c66440278e222fb200ec2270542017c0564017948a28dc518400f801e137c00e872902e22f140b782210c46009c00b802d005e046c1cf81cb0f7211d420682a50c6239442ff816103e900be1a78026805b1ca40ba816f0d1e23441108623001219040ac86310c0618ec016841702360e7c3dc80cd07d636a4317854705e61fe2016c46914bd009e0078033003a1ca4007817502e22f140c18017004e088431180090692090c04b86f90e1e31e401883470ebe19dc4b58d8a804f00743948171178a060c0078009004e20244be895b128223f4146845d1019009e018897d10c21184406401d8cd2005e007800909be005c3118dc11b961ca41ad807d030605c40b78bc500ee037c00e868f073e03e42128203099207441eb8bcb07fe11ac3408333070204d41fd83bd005a376c0188027076204ac1f984cd169d00b61eb802d004e2762016c1070eb616a427782c70131009e5588321166d007600780170e5205bc03b817102ea370403e835b004e00742b6857b07ae0d6424289e113ea2764123830f0e3d009e00b800f09be1ca40b8801d07ae052c0628648803b005c6e5800f0e5205bc0b88bc500ee060c1ad800905f200c4036880c802f003c26f8027002e065407c8002802f003c0198017007e009c00b806d0059005e007803309be003c00b8027032a000c01e803b04fe00d41f7800902620adc6e9807d0c0603c400e875f030a00ba01ec027007609fc016c00f001204c4016403b89be003c0138195054e000a01ac07513c9009e1fa800f004e00ce2bd88fc805f185c0504027804e0fbc007802f05f202cc073807d1042059c31e8617005610fc00f80330ebe13c434a8035148e0ff45194035863605b44a0403383320e44034402f812601240894027804e003c004802b005a10fc1508081000d00b6041891680571c4c4be4027801e008e196808e803b291c51c8a150cb60b6a00bc6f91b0e18f4004805900060f8403740158afe0e9a007c3d50cd2003c00a80f9004d005600a863b001e00f4721868f05620a941cf820d116200240c181e103be081c3ca836d01f2005c02384b1004604ac4ca4015801e005400e802787ea000a00bc4750d1e005a00ec0f9001d0056007868f05620a941cf820d1162390c0f081df040e03e400a8475002f394435b85fb013d005613a84df04d2008c0d8400f807a003c0678017002a003c015820d004e164401b801d05420a9402a81050139009e10684df007a009c31d8e43016a089c1508bc5015622c412c823d00aa19f409e82e705b20374184402b801e005400b80271c860ab41be82a10169009e0a3802703b605ea013c41f01e5005e007803d019e003c00a8017007a390c17c802703b22f14015829f034a01cc06f80328057) (ReplayFast.packedGroup 5 0x23444c38bed060a016c3c382c10ffa1f84408800f0c9a00ba008c00b0d1236ec30281cb00222f0408d400b8016245a008c6891b7618140d580a31b9213043dc802d02be0aa400d8d9c8017002c72989988017006416085b5003a00443448d790a4e36ec3008603075a29fc2a18967130e15cc14887870b521e0432686510f52007c010897d0326256c1688421068e25344308e2306f600bc05e894111fa002c011401f8062007a010c6891af229fc6e484c105fe0f3a00fcdc9125d00666e4892f0d1236ec30180250b6a00746bc85ff14fe372430e854304c21fe400c8c8d1886056c15a801f042a2544014898680331a246bc8543130e1a246bc85431b76180c01284a90032086430d822d003a004429386250c020eb453f8e6312ce009c0108187006626540058443053a0e1c1c5895b0a9e25c2014c967129a05244ad40258d1235e42a185b50a4e36ec3008603075a29fc6e482610ff225f45db80f9098211fc016846905fa306c108846b001626544ad894d130e09244b8401988a608fc015400b81ae002c00c85b10ef900761d6898e80231a240088a7f12cd004600e895b004a1a246dd860500fa06ac30181b906c61b94534826d08a60b0406a897d122e004c4a689710c3608cc0448e5313320dec2ba801118ca318c0b18028804b00743448dbb00fa180c430802512b5007601a808700fa00743fc40358d1236ec302807d0356245a00ec68914fe1a246e4801d0561000600180008067165c32b857306a20d8440b8c21070e0e2c166403184c21fe2017c4670afa0d12016c4270d0d008e18e899880430b5c4c340018002261a00ec3c101cd005e00185dc8027000c48b8261125d003e408884506f620ca006c42d0939002e0df823902ea08ac0b981410032014c64a4009867a120a002c3691699000e0018729032200f2001c00500be10c4001868f005e081c1cf8e43008222c4101803d0c3e163c1d9800d084a03e41fa84c90982114c23f836f06e60ddc3df82df001e1a644ca800b001226644c782e30ad6165c16784b10831003e001800500be00f41fa82070089002e02e85f90f1600b2002c003007a193c002805f000600f4011841305fe2082002c003007a001429b864e800b00f4001864f000600f400282ff00450016293803f000600d402f803d03f6163c30f800b054a0a8400982ab036600dc019800501d603a426b807d001e077c35b899b0cee075417c8647049a1eec1c28016800b000c01a800b007a004c15581b3093a187c15280370f2a390c2c782f509ae0c2c0ec8049000a0cbc1bc4013806a000c01f803d031e004a00bc757073a256a009c37d001f)) (q (ReplayFast.packedGroup 4 0x1fe462c80110c060034738801f10560c1a00bc0011b7e003c05d800904221fe40088066802b0004002841d07de261c4a682bb12b500360008415131d00260008005083a003c464809b0002003c34488d10ff236fc0058409002e003401240078002001420e800f082a002c2fa85450012390c30286010626046c0b88027054600540034027800217d43028005083a003c08d8e4f041236fc00582110022180c3fc80bb1ce2007c012c02300cd002e00580008047259c240897c80430c444b8401f823e25c200bc10912e1002634680088003266c00081e3002d00766608cc280330064021401b88da25c200cc0190c3a266a00cc623002d004e00987f880231a24468800f88520012005c423000900260288213001100163448d790a8a002c051818d1b9224bc18a800b0d1236ec30280a31af2150c0b88183075a266400e860114fe18741a085b105da003c6ec80050236261c5f6877f0ace004416c830480232f84030803a800b3724344800b014636ec3028dd90022003c01583ad14fe35e42a1834105da16c40e984a5017e05c40c184071332149c3008603177a056c0a68245012a043418282c105b22f843b08151023e3634002400f875a1a2453f800b1af2150c051834105da36ec6e481d3017e00440c18999003a180c1ad8dd30072) (q (ReplayFast.packedGroup 2 0x30c0688ccd19aa1424665400d803a032c6898d170a123452005c0010d1236fc00780bb000e0024738807d0016005c01180fb0422393c16e800d004205a400c832a801b00046df800b002e008c00d80010022001c4cc8543002a0032008c0011b7e002c00b8023000e10540d3800f0176002472785b10422) (ReplayFast.packedGroup 1 0x8003001e004a001c00300021a241588001000a003c3fc8dbf017610540d380070012393c2d8801106020bd4005898f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30046 : (runProg 6 (evenMask 217) (s30046,get4 s30046 0) p30046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h80 h81 h84 h87 h94 h96 h100 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have good : Claims4 f s30046 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z5323,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,Z6168,Z2258,Z2258⟩,(R u121 Z2955 121)⟩,⟨⟨Z450,Z4946,Z450,Z450⟩,⟨Z1487,Z5474,Z1487,Z1487⟩,⟨Z2402,Z6500,Z2402,Z2402⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z623 u5 5),(R (R Z5074 u20 20) u84 84),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u100 Z1864 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2620,(R Z6896 u104 104),Z2620,Z2620⟩,Z3534⟩,⟨⟨(R u81 Z859 81),(R (R Z5179 u20 20) u84 84),(R u81 Z859 81),(R u81 Z859 81)⟩,⟨Z2054,(R (R Z5849 u63 63) u127 127),Z2054,Z2054⟩,(R u126 Z2803 126),Z3776⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4872,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R u121 Z1265 121),Z5370,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2284,Z6244,Z2284,Z2284⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z493,Z4972,Z493,Z493⟩,⟨(R u96 Z1580 96),(R (R Z5508 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2450 u127 127),(R Z6636 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3328⟩,⟨⟨Z658,(R (R Z5094 u20 20) u84 84),Z658,Z658⟩,⟨(R Z1897 u5 5),Z5771,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2663,(R Z7164 u104 104),Z2663,Z2663⟩,Z3609⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5198,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z2162,(R (R Z5870 u63 63) u127 127),Z2162,Z2162⟩,Z2852,Z3823⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4899,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨Z2330,(R Z6328 u80 80),Z2330,Z2330⟩,Z3071⟩,⟨⟨Z546,Z5019,Z546,Z546⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R (R Z2502 u80 80) u104 104),Z6735,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1948,(R (R Z5795 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u100 Z2704 100),(R Z7559 u104 104),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3670⟩,⟨⟨(R u81 Z1067 81),Z5258,(R u81 Z1067 81),(R u81 Z1067 81)⟩,⟨Z2209,Z6004,Z2209,Z2209⟩,Z2897,Z3862⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1397 28),(R (R Z5430 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2364 62),Z6408,(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z587,(R (R Z5053 u63 63) u127 127),Z587,Z587⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5716 u63 63) u127 127),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2564,Z6811,Z2564,Z2564⟩,Z3469⟩,⟨⟨(R Z754 u80 80),(R (R Z5160 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2766,Z3718⟩,⟨⟨Z1115,(R (R Z5291 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2235,Z6048,Z2235,Z2235⟩,(R u57 Z2938 57),(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1206 u32 32),Z5331,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2271,Z6184,Z2271,Z2271⟩,(R u121 Z2959 121)⟩,⟨⟨Z457,Z4950,Z457,Z457⟩,⟨Z1499,Z5483,Z1499,Z1499⟩,⟨(R Z2425 u63 63),Z6524,(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z635,(R (R Z5080 u20 20) u84 84),Z635,Z635⟩,⟨(R u100 Z1868 100),Z5750,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2632,Z6900,Z2632,Z2632⟩,Z3550⟩,⟨⟨(R (R Z885 u17 17) u20 20),(R (R Z5183 u20 20) u84 84),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z2812 126),Z3783⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4882 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u121 (R u81 Z1276 81) 121),Z5375,(R u121 (R u81 Z1276 81) 121),(R u121 (R u81 Z1276 81) 121)⟩,⟨(R u100 Z2288 100),Z6268,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z515 u3 3),Z5002,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5545,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2454,Z6660,Z2454,Z2454⟩,Z3352⟩,⟨⟨Z669,(R (R Z5098 u20 20) u84 84),Z669,Z669⟩,⟨(R (R Z1919 u69 69) u97 97),Z5775,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2667,(R Z7195 u80 80),Z2667,Z2667⟩,Z3620⟩,⟨⟨Z1023,Z5204,Z1023,Z1023⟩,⟨Z2185,Z5890,Z2185,Z2185⟩,(R Z2872 u127 127),Z3827⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4904 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1349 28),Z5403,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2342,(R Z6348 u80 80),Z2342,Z2342⟩,Z3114⟩,⟨⟨Z553,Z5031,Z553,Z553⟩,⟨Z1730,Z5577,Z1730,Z1730⟩,⟨(R (R Z2506 u80 80) u104 104),Z6750,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3417⟩,⟨⟨(R u7 Z716 7),(R (R Z5144 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1957,(R (R Z5801 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2719,Z7682,Z2719,Z2719⟩,Z3689⟩,⟨⟨Z1078,Z5264,Z1078,Z1078⟩,⟨Z2216,Z6016,Z2216,Z2216⟩,Z2911,Z3873⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4927,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5459,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u126 Z2377 126),(R Z6432 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u62 Z3190 62)⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5058 u20 20) u84 84),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u100 Z1799 100),Z5725,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2582,Z6880,Z2582,Z2582⟩,Z3491⟩,⟨⟨Z780,(R (R Z5165 u20 20) u84 84),Z780,Z780⟩,⟨(R u7 Z1996 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2772,Z3737⟩,⟨⟨(R Z1126 u94 94),Z5300,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,(R u57 Z2943 57),(R (R Z4754 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4858 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1224,Z5336,Z1224,Z1224⟩,⟨(R u100 Z2276 100),Z6208,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z478,Z4956,Z478,Z478⟩,⟨(R u62 Z1518 62),Z5491,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2429,Z6576,Z2429,Z2429⟩,Z3317⟩,⟨⟨(R Z649 u69 69),(R (R Z5084 u20 20) u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1876,Z5758,Z1876,Z1876⟩,⟨Z2648,Z7031,Z2648,Z2648⟩,Z3568⟩,⟨⟨(R u81 Z899 81),(R (R Z5187 u20 20) u84 84),(R u81 Z899 81),(R u81 Z899 81)⟩,⟨(R u121 Z2121 121),(R (R Z5859 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z2818 126),Z3801⟩⟩,⟨⟨⟨Z287,Z4887,Z287,Z287⟩,⟨(R u28 Z1299 28),Z5380,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2304,Z6288,Z2304,Z2304⟩,(R u57 Z3034 57)⟩,⟨⟨Z526,Z5008,Z526,Z526⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z5550 u63 63) u127 127),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2461,(R Z6684 u104 104),Z2461,Z2461⟩,Z3359⟩,⟨⟨Z678,(R (R Z5104 u20 20) u84 84),Z678,Z678⟩,⟨(R (R Z1923 u69 69) u97 97),Z5780,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7214,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3644⟩,⟨⟨Z1038,Z5211,Z1038,Z1038⟩,⟨Z2189,Z5930,Z2189,Z2189⟩,(R (R Z2876 u87 87) u127 127),Z3835⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4910 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,(R (R Z5407 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,(R Z3121 u92 92)⟩,⟨⟨(R u28 Z560 28),Z5040,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1749 100),(R (R Z5585 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3428⟩,⟨⟨(R u7 Z723 7),(R (R Z5149 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1973 u104 104),Z5808,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2732,(R Z7809 u104 104),Z2732,Z2732⟩,Z3694⟩,⟨⟨Z1098,Z5268,Z1098,Z1098⟩,⟨Z2222,Z6029,Z2222,Z2222⟩,Z2926,Z3877⟩⟩,⟨⟨⟨(R (R Z386 u80 80) u104 104),Z4935,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1455,Z5465,Z1455,Z1455⟩,⟨(R u126 Z2386 126),Z6452,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z605,(R (R Z5064 u20 20) u84 84),Z605,Z605⟩,⟨(R u100 Z1847 100),Z5736,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2607,Z6887,Z2607,Z2607⟩,Z3501⟩,⟨⟨(R u81 (R u65 Z843 65) 81),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127),(R u81 (R u65 Z843 65) 81),(R u81 (R u65 Z843 65) 81)⟩,⟨(R u71 Z2019 71),(R (R Z5837 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z2781 62),Z3754⟩,⟨⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,(R u57 Z2947 57),(R (R Z4761 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4864,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u57 Z1239 57),Z5365,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z6224,Z2280,Z2280⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4964,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R Z1574 u32 32),Z5499,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2438,Z6600,Z2438,Z2438⟩,Z3321⟩,⟨⟨Z653,(R (R Z5088 u20 20) u84 84),Z653,Z653⟩,⟨Z1888,Z5764,Z1888,Z1888⟩,⟨Z2658,Z7065,Z2658,Z2658⟩,Z3589⟩,⟨⟨Z935,(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127),Z935,Z935⟩,⟨Z2151,(R (R Z5865 u63 63) u127 127),Z2151,Z2151⟩,Z2829,Z3808⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4892,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5389 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2316,(R Z6304 u80 80),Z2316,Z2316⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5014,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u1 Z1666 1),Z5560,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),Z6700,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3376⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨Z2697,(R Z7464 u80 80),Z2697,Z2697⟩,Z3651⟩,⟨⟨(R (R Z1049 u5 5) u17 17),Z5218,(R (R Z1049 u5 5) u17 17),(R (R Z1049 u5 5) u17 17)⟩,⟨Z2200,(R Z5972 u80 80),Z2200,Z2200⟩,Z2884,Z3854⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4914 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u92 92),(R (R Z5416 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2356 62),Z6392,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z566 28),Z5045,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5711,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u121 Z2544 121),(R Z6789 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3445⟩,⟨⟨(R u71 Z746 71),(R (R Z5154 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1981 7),Z5814,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2741,(R Z7845 u104 104),Z2741,Z2741⟩,Z3710⟩,⟨⟨Z1103,(R (R Z5276 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2228,Z6036,Z2228,Z2228⟩,(R Z2930 u104 104),(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4941,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1464,Z5469,Z1464,Z1464⟩,⟨(R u126 Z2393 126),(R Z6476 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3200 126)⟩,⟨⟨Z615,(R (R Z5069 u20 20) u84 84),Z615,Z615⟩,⟨(R u100 Z1854 100),Z5741,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2612,Z6892,Z2612,Z2612⟩,Z3519⟩,⟨⟨(R u81 (R u65 Z851 65) 81),(R (R Z5175 u20 20) u84 84),(R u81 (R u65 Z851 65) 81),(R u81 (R u65 Z851 65) 81)⟩,⟨(R Z2024 u104 104),(R (R Z5842 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u62 Z2789 62),Z3760⟩,⟨⟨(R u7 Z1143 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6118,Z2249,Z2249⟩,(R u121 Z2951 121),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4798 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R (R Z5326 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2261,Z6172,Z2261,Z2261⟩,(R u121 Z2956 121)⟩,⟨⟨Z452,Z4947,Z452,Z452⟩,⟨(R Z1495 u94 94),Z5479,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2403,Z6508,Z2403,Z2403⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R Z625 u5 5),(R (R Z5077 u20 20) u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5747,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2623,Z6897,Z2623,Z2623⟩,Z3545⟩,⟨⟨Z864,(R (R Z5180 u20 20) u84 84),Z864,Z864⟩,⟨(R Z2055 u36 36),Z5850,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z2806 126),Z3778⟩⟩,⟨⟨⟨Z247,Z4874,Z247,Z247⟩,⟨(R u121 Z1268 121),Z5371,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2285 100),Z6248,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z503,Z4975,Z503,Z503⟩,⟨(R u96 Z1582 96),Z5534,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2451 u127 127),Z6644,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3335⟩,⟨⟨Z660,(R (R Z5095 u20 20) u84 84),Z660,Z660⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨Z2664,Z7167,Z2664,Z2664⟩,Z3610⟩,⟨⟨(R (R Z943 u3 3) u17 17),Z5201,(R (R Z943 u3 3) u17 17),(R (R Z943 u3 3) u17 17)⟩,⟨Z2171,(R (R Z5871 u63 63) u127 127),Z2171,Z2171⟩,Z2854,Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4900 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1344 28),Z5399,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2332,(R (R Z6332 u80 80) u104 104),Z2332,Z2332⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z549 28),(R (R Z5020 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1717,(R (R Z5571 u63 63) u127 127),Z1717,Z1717⟩,⟨(R Z2503 u80 80),Z6741,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R (R Z5138 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1949,Z5796,Z1949,Z1949⟩,⟨(R u100 Z2706 100),Z7563,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3671⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5260,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2210,Z6008,Z2210,Z2210⟩,(R Z2899 u64 64),Z3863⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4921,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1398 28),Z5454,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2365 62),Z6416,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5055 u63 63) u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1791 u3 3),Z5721,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2576,Z6817,Z2576,Z2576⟩,Z3470⟩,⟨⟨Z762,(R (R Z5161 u20 20) u84 84),Z762,Z762⟩,⟨(R u7 Z1992 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2767,Z3719⟩,⟨⟨Z1118,Z5294,Z1118,Z1118⟩,⟨Z2236,Z6052,Z2236,Z2236⟩,(R u57 Z2939 57),(R (R Z4751 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5333,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2272,Z6188,Z2272,Z2272⟩,(R u121 Z2960 121)⟩,⟨⟨Z458,(R (R Z4951 u63 63) u127 127),Z458,Z458⟩,⟨(R u62 Z1507 62),Z5484,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2426 u63 63),Z6528,(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R u126 Z3304 126)⟩,⟨⟨Z641,(R (R Z5081 u20 20) u84 84),Z641,Z641⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5752 u63 63) u127 127),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2635,Z6955,Z2635,Z2635⟩,Z3551⟩,⟨⟨(R (R Z887 u17 17) u20 20),(R (R Z5184 u20 20) u84 84),(R (R Z887 u17 17) u20 20),(R (R Z887 u17 17) u20 20)⟩,⟨(R u57 Z2095 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z2813 126),Z3789⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4883,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u121 (R u81 Z1279 81) 121),Z5376,(R u121 (R u81 Z1279 81) 121),(R u121 (R u81 Z1279 81) 121)⟩,⟨Z2291,Z6272,Z2291,Z2291⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z518 u3 3),Z5005,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u96 Z1641 96),Z5547,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2456,Z6664,Z2456,Z2456⟩,Z3353⟩,⟨⟨Z675,(R (R Z5099 u20 20) u84 84),Z675,Z675⟩,⟨(R (R Z1920 u69 69) u97 97),Z5776,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2668,(R Z7198 u80 80),Z2668,Z2668⟩,Z3633⟩,⟨⟨Z1025,Z5206,Z1025,Z1025⟩,⟨Z2186,(R Z5894 u80 80),Z2186,Z2186⟩,(R (R Z2873 u87 87) u127 127),Z3829⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4905 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z5404,Z1358,Z1358⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,Z3118⟩,⟨⟨(R u28 Z554 28),Z5032,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1732,(R (R Z5580 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2507,Z6751,Z2507,Z2507⟩,Z3422⟩,⟨⟨(R u7 Z719 7),(R (R Z5145 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1960,Z5802,Z1960,Z1960⟩,⟨Z2722,Z7683,Z2722,Z2722⟩,Z3690⟩,⟨⟨Z1082,Z5265,Z1082,Z1082⟩,⟨Z2217,Z6020,Z2217,Z2217⟩,Z2917,Z3874⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4931,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z5460,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6436,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5059 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1808,Z5728,Z1808,Z1808⟩,⟨Z2584,Z6884,Z2584,Z2584⟩,Z3493⟩,⟨⟨(R Z782 u32 32),(R (R Z5168 u20 20) u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2774 62),Z3738⟩,⟨⟨(R Z1127 u94 94),Z5301,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2240,Z6080,Z2240,Z2240⟩,(R u57 Z2944 57),(R (R Z4757 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨(R u96 Z1228 96),Z5337,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2277 100),Z6212,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u121 Z2964 121)⟩,⟨⟨Z479,Z4959,Z479,Z479⟩,⟨(R u62 Z1519 62),(R (R Z5493 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2431,Z6580,Z2431,Z2431⟩,Z3318⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R (R Z5085 u20 20) u84 84),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨Z1877,Z5759,Z1877,Z1877⟩,⟨Z2649,Z7040,Z2649,Z2649⟩,Z3569⟩,⟨⟨Z908,(R (R Z5188 u20 20) u84 84),Z908,Z908⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z5861 u63 63) u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2821,Z3803⟩⟩,⟨⟨⟨Z288,(R (R Z4888 u63 63) u127 127),Z288,Z288⟩,⟨(R u28 Z1300 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2308,Z6292,Z2308,Z2308⟩,(R u121 Z3046 121)⟩,⟨⟨Z529,Z5010,Z529,Z529⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5552,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2463,(R Z6688 u104 104),Z2463,Z2463⟩,Z3372⟩,⟨⟨Z683,(R (R Z5105 u20 20) u84 84),Z683,Z683⟩,⟨Z1924,(R (R Z5782 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2693,Z7224,Z2693,Z2693⟩,Z3645⟩,⟨⟨(R (R Z1044 u5 5) u17 17),Z5212,(R (R Z1044 u5 5) u17 17),(R (R Z1044 u5 5) u17 17)⟩,⟨Z2194,Z5956,Z2194,Z2194⟩,(R (R Z2877 u87 87) u127 127),Z3837⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4911 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,(R (R Z5411 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2348,Z6376,Z2348,Z2348⟩,(R Z3123 u92 92)⟩,⟨⟨(R u28 Z563 28),(R (R Z5041 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1750 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),Z6762,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3430⟩,⟨⟨(R u7 Z725 7),(R (R Z5150 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1974 u104 104),(R (R Z5810 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2735,Z7812,Z2735,Z2735⟩,Z3696⟩,⟨⟨Z1100,Z5270,Z1100,Z1100⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,(R Z2927 u104 104),Z3878⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z4936 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1458,Z5466,Z1458,Z1458⟩,⟨(R u126 Z2388 126),Z6460,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3195 126)⟩,⟨⟨Z606,(R (R Z5066 u20 20) u84 84),Z606,Z606⟩,⟨(R u100 Z1848 100),(R (R Z5737 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2608,Z6888,Z2608,Z2608⟩,Z3503⟩,⟨⟨(R u81 (R u65 Z845 65) 81),(R (R Z5172 u20 20) u84 84),(R u81 (R u65 Z845 65) 81),(R u81 (R u65 Z845 65) 81)⟩,⟨(R u71 Z2021 71),Z5838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z2783 62),Z3756⟩,⟨⟨(R u7 Z1137 7),Z5308,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z6100,Z2245,Z2245⟩,(R u57 Z2948 57),(R (R Z4763 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z4866,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u57 Z1242 57),Z5366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6232,Z2281,Z2281⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z4965 u63 63) u127 127),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5502 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2440,Z6623,Z2440,Z2440⟩,Z3322⟩,⟨⟨Z654,(R (R Z5091 u20 20) u84 84),Z654,Z654⟩,⟨(R Z1893 u5 5),Z5766,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2660,(R (R Z7077 u80 80) u104 104),Z2660,Z2660⟩,Z3591⟩,⟨⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127),(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨Z2157,(R (R Z5867 u63 63) u127 127),Z2157,Z2157⟩,(R Z2846 u63 63),Z3809⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4893 u63 63) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5391,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2318,(R Z6308 u80 80),Z2318,Z2318⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z5015,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u1 Z1672 1),(R (R Z5565 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),Z6708,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3378⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1937,(R (R Z5787 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u100 Z2698 100),(R Z7465 u80 80),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3661⟩,⟨⟨(R u81 Z1054 81),(R (R Z5221 u63 63) u127 127),(R u81 Z1054 81),(R u81 Z1054 81)⟩,⟨Z2204,Z5976,Z2204,Z2204⟩,Z2885,Z3859⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4915 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u92 92),(R (R Z5417 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2358 62),Z6395,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z574,(R (R Z5046 u63 63) u127 127),Z574,Z574⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R u121 (R u81 Z2548 81) 121),(R Z6790 u80 80),(R u121 (R u81 Z2548 81) 121),(R u121 (R u81 Z2548 81) 121)⟩,Z3454⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1984 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2743,Z7849,Z2743,Z2743⟩,Z3712⟩,⟨⟨Z1105,Z5278,Z1105,Z1105⟩,⟨Z2230,Z6040,Z2230,Z2230⟩,(R u57 Z2933 57),Z4736⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4942,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1470,Z5471,Z1470,Z1470⟩,⟨(R u126 Z2394 126),Z6480,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3201 126)⟩,⟨⟨Z618,(R (R Z5070 u20 20) u84 84),Z618,Z618⟩,⟨(R u100 Z1858 100),(R (R Z5742 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2613,Z6893,Z2613,Z2613⟩,Z3521⟩,⟨⟨(R u81 (R u65 Z853 65) 81),(R (R Z5176 u20 20) u84 84),(R u81 (R u65 Z853 65) 81),(R u81 (R u65 Z853 65) 81)⟩,⟨Z2044,(R (R Z5846 u63 63) u127 127),Z2044,Z2044⟩,(R u62 Z2790 62),Z3762⟩,⟨⟨(R u7 Z1145 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z6134,Z2252,Z2252⟩,(R u121 Z2952 121),Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5329,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2269,(R Z6176 u80 80),Z2269,Z2269⟩,(R u121 Z2957 121)⟩,⟨⟨Z453,Z4948,Z453,Z453⟩,⟨(R Z1496 u94 94),(R (R Z5480 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2405,Z6512,Z2405,Z2405⟩,(R u126 Z3301 126)⟩,⟨⟨Z628,(R (R Z5078 u20 20) u84 84),Z628,Z628⟩,⟨(R (R u100 Z1866 100) u104 104),Z5748,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2625,Z6898,Z2625,Z2625⟩,Z3546⟩,⟨⟨Z882,(R (R Z5181 u20 20) u84 84),Z882,Z882⟩,⟨Z2083,(R (R Z5851 u63 63) u127 127),Z2083,Z2083⟩,(R u126 Z2807 126),Z3780⟩⟩,⟨⟨⟨Z265,(R (R Z4875 u63 63) u127 127),Z265,Z265⟩,⟨(R u121 (R u81 Z1270 81) 121),(R (R Z5372 u63 63) u127 127),(R u121 (R u81 Z1270 81) 121),(R u121 (R u81 Z1270 81) 121)⟩,⟨(R u100 Z2286 100),Z6252,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3018⟩,⟨⟨Z506,Z4976,Z506,Z506⟩,⟨(R u96 Z1585 96),(R (R Z5541 u63 63) u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2452 u127 127),Z6652,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3337⟩,⟨⟨Z663,(R (R Z5096 u20 20) u84 84),Z663,Z663⟩,⟨Z1900,(R (R Z5773 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2665,(R Z7188 u80 80),Z2665,Z2665⟩,Z3611⟩,⟨⟨(R u81 Z958 81),Z5202,(R u81 Z958 81),(R u81 Z958 81)⟩,⟨Z2177,(R (R Z5872 u63 63) u127 127),Z2177,Z2177⟩,Z2857,Z3825⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4902 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5401,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2336,(R Z6336 u80 80),Z2336,Z2336⟩,(R u28 Z3091 28)⟩,⟨⟨Z551,(R (R Z5028 u63 63) u127 127),Z551,Z551⟩,⟨Z1720,Z5574,Z1720,Z1720⟩,⟨(R (R Z2504 u80 80) u104 104),Z6747,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3388⟩,⟨⟨(R u7 Z713 7),(R (R Z5139 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1950,Z5799,Z1950,Z1950⟩,⟨(R u100 Z2709 100),Z7602,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3675⟩,⟨⟨Z1076,Z5261,Z1076,Z1076⟩,⟨Z2212,(R Z6012 u104 104),Z2212,Z2212⟩,(R Z2900 u64 64),Z3866⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4922,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1404 28),Z5457,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2367 62),Z6424,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z594 u80 80),(R (R Z5056 u63 63) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u100 Z1796 100),Z5722,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2579,Z6868,Z2579,Z2579⟩,Z3471⟩,⟨⟨Z771,(R (R Z5162 u20 20) u84 84),Z771,Z771⟩,⟨(R u7 Z1993 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2770,Z3733⟩,⟨⟨(R Z1123 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2237,Z6056,Z2237,Z2237⟩,(R u57 Z2940 57),(R (R Z4752 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4812 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1222 96),Z5334,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2273 100),Z6192,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z459,Z4952,Z459,Z459⟩,⟨(R u62 Z1509 62),(R (R Z5487 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2427 u63 63),Z6532,(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5082 u20 20) u84 84),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5754,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2645,Z6957,Z2645,Z2645⟩,Z3564⟩,⟨⟨(R u81 Z895 81),(R (R Z5185 u20 20) u84 84),(R u81 Z895 81),(R u81 Z895 81)⟩,⟨(R u121 Z2112 121),Z5857,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z2815 126),Z3794⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4885,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1288,Z5378,Z1288,Z1288⟩,⟨Z2295,(R Z6276 u104 104),Z2295,Z2295⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z519 u3 3),Z5006,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5548,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2458,Z6672,Z2458,Z2458⟩,Z3355⟩,⟨⟨Z676,(R (R Z5100 u20 20) u84 84),Z676,Z676⟩,⟨(R Z1921 u69 69),(R (R Z5778 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2671,(R Z7199 u80 80),Z2671,Z2671⟩,Z3635⟩,⟨⟨Z1027,(R (R Z5207 u63 63) u127 127),Z1027,Z1027⟩,⟨Z2187,Z5906,Z2187,Z2187⟩,(R Z2874 u87 87),Z3830⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4906 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1379,Z5405,Z1379,Z1379⟩,⟨Z2345,Z6356,Z2345,Z2345⟩,(R Z3119 u92 92)⟩,⟨⟨Z555,(R (R Z5035 u63 63) u127 127),Z555,Z555⟩,⟨(R Z1734 u36 36),Z5582,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3425⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1971 u104 104),(R (R Z5806 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2723,Z7684,Z2723,Z2723⟩,Z3691⟩,⟨⟨Z1087,Z5266,Z1087,Z1087⟩,⟨Z2219,Z6024,Z2219,Z2219⟩,Z2922,Z3875⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4932,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1449,(R (R Z5463 u63 63) u127 127),Z1449,Z1449⟩,⟨(R u126 Z2382 126),Z6440,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u62 Z3192 62)⟩,⟨⟨Z599,(R (R Z5062 u20 20) u84 84),Z599,Z599⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z5731 u63 63) u127 127),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,Z3495⟩,⟨⟨(R Z783 u32 32),(R (R Z5169 u20 20) u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2016 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z2777 62),Z3739⟩,⟨⟨(R Z1128 u94 94),(R (R Z5302 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2241,(R Z6084 u104 104),Z2241,Z2241⟩,(R u57 Z2945 57),(R (R Z4758 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4861,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5339 u63 63) u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2278,(R Z6216 u104 104),Z2278,Z2278⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z482,Z4960,Z482,Z482⟩,⟨(R u62 Z1520 62),Z5495,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,(R Z6584 u104 104),Z2432,Z2432⟩,Z3319⟩,⟨⟨(R (R Z651 u69 69) u73 73),(R (R Z5086 u20 20) u84 84),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨Z1879,(R (R Z5760 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2651,Z7046,Z2651,Z2651⟩,Z3570⟩,⟨⟨(R (R Z916 u66 66) u84 84),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z2136,(R (R Z5862 u63 63) u127 127),Z2136,Z2136⟩,Z2825,Z3805⟩⟩,⟨⟨⟨Z289,Z4890,Z289,Z289⟩,⟨(R u28 Z1302 28),Z5386,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,(R Z6296 u80 80),Z2310,Z2310⟩,(R u121 Z3047 121)⟩,⟨⟨Z538,(R (R Z5011 u63 63) u127 127),Z538,Z538⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5557,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2469,Z6692,Z2469,Z2469⟩,Z3373⟩,⟨⟨Z685,(R (R Z5106 u20 20) u84 84),Z685,Z685⟩,⟨Z1925,Z5783,Z1925,Z1925⟩,⟨Z2694,Z7262,Z2694,Z2694⟩,Z3647⟩,⟨⟨(R (R Z1046 u5 5) u17 17),Z5215,(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z2196,Z5964,Z2196,Z2196⟩,Z2878,Z3839⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z4912 u20 20) u84 84),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R Z1388 u92 92),Z5412,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2351 62),Z6380,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3124⟩,⟨⟨Z564,Z5042,Z564,Z564⟩,⟨(R u100 Z1752 100),Z5709,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2538 121),Z6763,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩,⟨⟨(R u71 Z742 71),(R (R Z5152 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1976 u104 104),Z5811,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2738,(R Z7833 u104 104),Z2738,Z2738⟩,Z3707⟩,⟨⟨Z1101,Z5271,Z1101,Z1101⟩,⟨Z2224,Z6031,Z2224,Z2224⟩,(R Z2928 u104 104),Z3879⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4937,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1459,Z5467,Z1459,Z1459⟩,⟨(R u126 Z2390 126),Z6468,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3197 126)⟩,⟨⟨Z609,(R (R Z5067 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1852 100),Z5739,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2610,Z6889,Z2610,Z2610⟩,Z3505⟩,⟨⟨(R u81 (R u65 Z847 65) 81),(R (R Z5173 u20 20) u84 84),(R u81 (R u65 Z847 65) 81),(R u81 (R u65 Z847 65) 81)⟩,⟨(R u71 Z2022 71),Z5839,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z2786 62),Z3757⟩,⟨⟨(R u7 Z1139 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,Z6108,Z2246,Z2246⟩,(R u121 Z2949 121),(R (R Z4764 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z4867 u63 63) u127 127),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R u57 Z1248 57),Z5367,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),(R Z6236 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4969,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5505 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2448 u127 127),Z6628,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3323⟩,⟨⟨Z655,(R (R Z5092 u20 20) u84 84),Z655,Z655⟩,⟨(R Z1894 u5 5),(R (R Z5767 u63 63) u127 127),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2661,(R Z7079 u80 80),Z2661,Z2661⟩,Z3595⟩,⟨⟨(R (R (R Z940 u3 3) u17 17) u20 20),Z5194,(R (R (R Z940 u3 3) u17 17) u20 20),(R (R (R Z940 u3 3) u17 17) u20 20)⟩,⟨Z2159,(R (R Z5868 u63 63) u127 127),Z2159,Z2159⟩,(R Z2850 u63 63),Z3818⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4897 u63 63) u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1339 u94 94),Z5393,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2320,(R Z6316 u80 80),Z2320,Z2320⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z544 u67 67),Z5016,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u1 Z1674 1),Z5566,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2478 u64 64),Z6712,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3382⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5111 u20 20) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1942,(R (R Z5788 u63 63) u127 127),Z1942,Z1942⟩,⟨(R u100 Z2700 100),(R Z7485 u80 80),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3663⟩,⟨⟨(R u81 Z1056 81),Z5230,(R u81 Z1056 81),(R u81 Z1056 81)⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,Z2888,Z3860⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4916 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1392 u92 92),Z5425,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2360 62),Z6400,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z576,Z5048,Z576,Z576⟩,⟨(R (R Z1787 u3 3) u36 36),Z5714,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 (R u81 Z2551 81) 121),(R Z6791 u80 80),(R u121 (R u81 Z2551 81) 121),(R u121 (R u81 Z2551 81) 121)⟩,Z3456⟩,⟨⟨(R u71 Z749 71),(R (R Z5158 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1986 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2744,Z7851,Z2744,Z2744⟩,Z3713⟩,⟨⟨Z1108,(R (R Z5284 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2232,(R Z6044 u80 80),Z2232,Z2232⟩,(R u57 Z2935 57),Z4745⟩⟩,⟨⟨⟨Z440,Z4943,Z440,Z440⟩,⟨Z1471,(R (R Z5472 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2396,Z6484,Z2396,Z2396⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z620 u5 5),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u100 Z1859 100),Z5743,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2616,Z6894,Z2616,Z2616⟩,Z3524⟩,⟨⟨(R u81 (R u65 Z854 65) 81),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127),(R u81 (R u65 Z854 65) 81),(R u81 (R u65 Z854 65) 81)⟩,⟨(R Z2052 u36 36),Z5847,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u62 Z2792 62),Z3763⟩,⟨⟨(R u7 Z1146 7),Z5318,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z6142,Z2254,Z2254⟩,(R u121 Z2953 121),(R (R Z4783 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),Z4804,(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17)⟩,⟨(R Z1205 u20 20),Z5330,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2270 100),Z6180,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u121 Z2958 121)⟩,⟨⟨Z456,Z4949,Z456,Z456⟩,⟨(R Z1498 u94 94),Z5481,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2423,(R Z6516 u104 104),Z2423,Z2423⟩,(R u126 Z3302 126)⟩,⟨⟨Z629,(R (R Z5079 u20 20) u84 84),Z629,Z629⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5749 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2630,Z6899,Z2630,Z2630⟩,Z3547⟩,⟨⟨Z884,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127),Z884,Z884⟩,⟨(R u57 Z2086 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z2809 126),Z3782⟩⟩,⟨⟨⟨Z267,Z4879,Z267,Z267⟩,⟨(R u121 Z1274 121),Z5374,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2287,Z6260,Z2287,Z2287⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z514 u3 3),(R (R Z4978 u63 63) u127 127),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1591,Z5543,Z1591,Z1591⟩,⟨(R Z2453 u127 127),(R Z6656 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3351⟩,⟨⟨Z664,(R (R Z5097 u20 20) u84 84),Z664,Z664⟩,⟨Z1905,Z5774,Z1905,Z1905⟩,⟨Z2666,(R Z7189 u80 80),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5203,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2183,Z5883,Z2183,Z2183⟩,Z2863,Z3826⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4903 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1347 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2339,(R Z6340 u80 80),Z2339,Z2339⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z552 28),Z5029,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1729,(R (R Z5576 u63 63) u127 127),Z1729,Z1729⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6749 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3390⟩,⟨⟨(R u7 Z714 7),(R (R Z5142 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1955,Z5800,Z1955,Z1955⟩,⟨(R Z2714 u84 84),Z7627,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3677⟩,⟨⟨Z1077,Z5262,Z1077,Z1077⟩,⟨Z2213,Z6014,Z2213,Z2213⟩,(R Z2904 u64 64),Z3868⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4926,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1410 28),Z5458,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2368 62),Z6428,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3183 62)⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5057 u20 20) u84 84),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u100 Z1797 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2581,Z6878,Z2581,Z2581⟩,Z3472⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1995 7),Z5828,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2771,Z3735⟩,⟨⟨(R Z1124 u94 94),Z5299,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,(R u57 Z2942 57),(R (R Z4753 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4855,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1223 96),Z5335,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2275,Z6200,Z2275,Z2275⟩,(R u121 Z2962 121)⟩,⟨⟨Z461,Z4955,Z461,Z461⟩,⟨(R u62 Z1510 62),Z5490,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,Z6572,Z2428,Z2428⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5083 u20 20) u84 84),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨Z2646,(R Z7027 u104 104),Z2646,Z2646⟩,Z3566⟩,⟨⟨(R u81 Z897 81),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127),(R u81 Z897 81),(R u81 Z897 81)⟩,⟨(R u121 Z2115 121),Z5858,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z2816 126),Z3799⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4886,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u28 Z1291 28),Z5379,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2299,Z6284,Z2299,Z2299⟩,(R u57 Z3033 57)⟩,⟨⟨Z525,Z5007,Z525,Z525⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5549,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2459,(R Z6680 u104 104),Z2459,Z2459⟩,Z3357⟩,⟨⟨Z677,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127),Z677,Z677⟩,⟨(R (R Z1922 u69 69) u97 97),Z5779,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2677,(R Z7200 u80 80),Z2677,Z2677⟩,Z3642⟩,⟨⟨Z1032,Z5208,Z1032,Z1032⟩,⟨Z2188,Z5918,Z2188,Z2188⟩,(R (R Z2875 u87 87) u127 127),Z3833⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4907 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z5406,Z1384,Z1384⟩,⟨Z2346,Z6360,Z2346,Z2346⟩,(R Z3120 u92 92)⟩,⟨⟨(R u28 Z556 28),Z5037,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1735 u36 36),(R (R Z5583 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2512 57),Z6760,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3427⟩,⟨⟨(R u7 Z722 7),(R (R Z5148 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1972 u104 104),Z5807,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2731,Z7793,Z2731,Z2731⟩,Z3692⟩,⟨⟨Z1093,(R (R Z5267 u63 63) u127 127),Z1093,Z1093⟩,⟨Z2220,Z6028,Z2220,Z2220⟩,(R Z2925 u104 104),Z3876⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4933,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1450,Z5464,Z1450,Z1450⟩,⟨(R u126 Z2384 126),Z6448,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u62 Z3193 62)⟩,⟨⟨Z603,(R (R Z5063 u20 20) u84 84),Z603,Z603⟩,⟨(R u100 Z1846 100),Z5734,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2586,(R Z6886 u80 80),Z2586,Z2586⟩,Z3498⟩,⟨⟨(R u81 (R u65 Z840 65) 81),(R (R Z5170 u20 20) u84 84),(R u81 (R u65 Z840 65) 81),(R u81 (R u65 Z840 65) 81)⟩,⟨(R u71 Z2018 71),(R (R Z5836 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z2780 62),Z3741⟩,⟨⟨(R u7 Z1132 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,(R u57 Z2946 57),(R (R Z4760 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4862,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1235,Z5363,Z1235,Z1235⟩,⟨(R u100 Z2279 100),Z6220,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z485,Z4962,Z485,Z485⟩,⟨Z1553,(R (R Z5498 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2434,Z6592,Z2434,Z2434⟩,Z3320⟩,⟨⟨Z652,(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),Z652,Z652⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,⟨Z2656,Z7052,Z2656,Z2656⟩,Z3585⟩,⟨⟨Z917,(R (R Z5190 u20 20) u84 84),Z917,Z917⟩,⟨Z2145,Z5863,Z2145,Z2145⟩,Z2826,Z3806⟩⟩,⟨⟨⟨Z293,Z4891,Z293,Z293⟩,⟨Z1313,Z5388,Z1313,Z1313⟩,⟨Z2313,(R Z6300 u80 80),Z2313,Z2313⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5013,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u1 Z1663 1),(R (R Z5558 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6695,Z2472,Z2472⟩,Z3375⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5108 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1928,(R (R Z5785 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u100 Z2695 100),(R (R Z7463 u80 80) u104 104),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3649⟩,⟨⟨(R Z1047 u5 5),Z5216,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,Z2881,Z3840⟩⟩,⟨⟨⟨Z334,(R (R Z4913 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1389 u92 92),(R (R Z5414 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2354 62),Z6387,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u28 Z565 28),Z5044,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨(R u121 (R u81 Z2542 81) 121),(R Z6779 u80 80),(R u121 (R u81 Z2542 81) 121),(R u121 (R u81 Z2542 81) 121)⟩,Z3443⟩,⟨⟨(R u71 Z745 71),(R (R Z5153 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1977,(R (R Z5813 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2740,Z7838,Z2740,Z2740⟩,Z3708⟩,⟨⟨Z1102,Z5273,Z1102,Z1102⟩,⟨Z2226,Z6032,Z2226,Z2226⟩,(R Z2929 u104 104),Z3881⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4938,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5468,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3198 126)⟩,⟨⟨Z612,(R (R Z5068 u20 20) u84 84),Z612,Z612⟩,⟨(R u100 Z1853 100),Z5740,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2611,Z6890,Z2611,Z2611⟩,Z3506⟩,⟨⟨(R u81 (R u65 Z849 65) 81),(R (R Z5174 u20 20) u84 84),(R u81 (R u65 Z849 65) 81),(R u81 (R u65 Z849 65) 81)⟩,⟨(R u71 Z2023 71),Z5840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z2787 62),Z3759⟩,⟨⟨(R u7 Z1141 7),Z5310,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z6112 u80 80),Z2248,Z2248⟩,(R u121 Z2950 121),(R (R Z4765 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z4869,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u57 Z1251 57),Z5369,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2283 100),Z6240,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4971,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1579 u63 63),(R (R Z5507 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2449,Z6632,Z2449,Z2449⟩,Z3326⟩,⟨⟨Z657,(R (R Z5093 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1895 u5 5),Z5769,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2662,(R Z7158 u104 104),Z2662,Z2662⟩,Z3596⟩,⟨⟨(R (R (R Z941 u3 3) u17 17) u20 20),Z5197,(R (R (R Z941 u3 3) u17 17) u20 20),(R (R (R Z941 u3 3) u17 17) u20 20)⟩,⟨Z2161,Z5869,Z2161,Z2161⟩,(R Z2851 u63 63),Z3820⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4898,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5396 u63 63) u127 127),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2325,(R Z6324 u80 80),Z2325,Z2325⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z5017,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u1 Z1675 1),Z5568,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2501 u104 104),Z6713,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3384⟩,⟨⟨Z705,(R (R Z5112 u20 20) u84 84),Z705,Z705⟩,⟨Z1945,Z5794,Z1945,Z1945⟩,⟨Z2703,Z7555,Z2703,Z2703⟩,Z3665⟩,⟨⟨Z1058,(R (R Z5234 u63 63) u127 127),Z1058,Z1058⟩,⟨Z2207,Z5984,Z2207,Z2207⟩,Z2890,Z3861⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4918 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,Z5427,Z1393,Z1393⟩,⟨(R u62 Z2362 62),Z6404,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z581,(R (R Z5050 u63 63) u127 127),Z581,Z581⟩,⟨(R (R Z1788 u3 3) u36 36),Z5715,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2560,Z6802,Z2560,Z2560⟩,Z3458⟩,⟨⟨(R u71 Z751 71),(R (R Z5159 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1987 7),Z5819,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2761,Z3716⟩,⟨⟨Z1114,Z5288,Z1114,Z1114⟩,⟨Z2233,Z6047,Z2233,Z2233⟩,(R u57 Z2936 57),Z4747⟩⟩,⟨⟨⟨Z447,Z4945,Z447,Z447⟩,⟨Z1472,Z5473,Z1472,Z1472⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z621 u5 5),(R (R Z5073 u20 20) u84 84),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z1860 100),Z5744,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2619,Z6895,Z2619,Z2619⟩,Z3531⟩,⟨⟨(R u81 (R u65 Z856 65) 81),(R (R Z5178 u20 20) u84 84),(R u81 (R u65 Z856 65) 81),(R u81 (R u65 Z856 65) 81)⟩,⟨(R Z2053 u36 36),Z5848,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z2800 126),Z3775⟩,⟨⟨(R u7 Z1148 7),Z5321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z6158,Z2255,Z2255⟩,(R u121 Z2954 121),Z4793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30046 ok30046)
