import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412490000317058220056) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 94562295382060) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120868937) (lf 8855337977568157040698) (lf 8120868937) (lf 8120868937)) (node (lf 3178761) (lf 8191291192222633558024) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 8486466127796380549144) (lf 1204243) (lf 1204243)) (node (lf 483357) (lf 8855419034664868462636) (lf 483357) (lf 483357)) (node (lf 15504007331) (lf 1117012562409111616) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 1044936278686892054) (lf 3522881) (lf 3522881))) (node (node (lf 720660063086346376) (lf 900805692213428252) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023044291) (lf 954875276826345524) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404873) (lf 8855446073854818779212) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506545) (lf 8191291207615796346916) (lf 3506545) (lf 3506545))) (node (node (lf 11476983971) (lf 1035930175722176552) (lf 11476983971) (lf 11476983971)) (node (lf 12396644407632368042000) (lf 1080966172666970166) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 9150639026026098540640) (lf 679987) (lf 679987)) (node (lf 117653516058635) (lf 1044949475108126800) (lf 117653516058635) (lf 117653516058635)))) (node (node (node (lf 1409359877) (lf 1035911484024455192) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 981879282806997036) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558297154224275482) (lf 8855464078357723643962) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 46731190542357) (lf 9150620972045170425880) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672799) (lf 109955995058228) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029942616103) (lf 1144040757645852736) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 1071957876719599642) (lf 3244369) (lf 3244369))) (node (node (lf 119859250946194) (lf 8855446047466539712540) (lf 119859250946194) (lf 119859250946194)) (node (lf 13490512009) (lf 1117009263874179124) (lf 13490512009) (lf 13490512009)) (node (lf 13355938164155175485482) (lf 8412724220483030745172) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408255) (lf 1071957877524906022) (lf 3408255) (lf 3408255))) (node (node (lf 15302172834) (lf 963880277192015912) (lf 15302172834) (lf 15302172834)) (node (lf 14430150867) (lf 1026930672914726966) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 9372063014101892137072) (lf 8523800631) (lf 8523800631)) (node (lf 1053954470104891403) (lf 8781587036667273412678) (lf 1053954470104891403) (lf 1053954470104891403)))) (node (node (node (lf 13423018121) (lf 954846689523925016) (lf 13423018121) (lf 13423018121)) (node (lf 16107577516) (lf 981879282807078956) (lf 16107577516) (lf 16107577516)) (node (lf 69825364451415) (lf 954875276826345536) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 5903633724897170210836) (lf 3244321) (lf 3244321))) (node (node (lf 1237015) (lf 774704901304713244) (lf 1237015) (lf 1237015)) (node (lf 1859779) (lf 963872580610506804) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 9150539933640156676168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162463) (lf 855785095008075808) (lf 3162463) (lf 3162463))) (node (node (lf 87971467526284) (lf 3624304680) (lf 87971467526284) (lf 87971467526284)) (node (lf 129206375243971) (lf 1144034160575987764) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 9150666041026793046100) (lf 132507192090855) (lf 132507192090855)) (node (lf 900814488306286603) (lf 8191264189316566958122) (lf 900814488306286603) (lf 900814488306286603))) (node (node (lf 57727649128487) (lf 1008923970718318632) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376054855) (lf 1117010363385823286) (lf 6376054855) (lf 6376054855)) (node (lf 16712016057) (lf 6493992579054663139336) (lf 16712016057) (lf 16712016057)) (lf 1080987063388209163))) (node (node (node (lf 13691486349) (lf 8855337958876459368472) (lf 13691486349) (lf 13691486349)) (node (lf 1515672) (lf 8265060173910305767468) (lf 1515672) (lf 1515672)) (node (lf 1585320401457250336) (lf 1080980466318344256) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244331) (lf 5903651740395191353366) (lf 3244331) (lf 3244331))) (node (node (lf 1677910025) (lf 1008892084880834588) (lf 1677910025) (lf 1677910025)) (node (lf 125358017413314) (lf 126450682822708) (lf 125358017413314) (lf 125358017413314)) (node (lf 66527500754985) (lf 9150611991234194735176) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424615) (lf 8191102056431446442020) (lf 3424615) (lf 3424615))) (node (node (lf 87045020344130017658339344) (lf 4295409704) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1712327) (lf 1080992560946430004) (lf 1712327) (lf 1712327)) (node (lf 13577312605488242360368) (lf 8412724223781565628506) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 112155286749195) (lf 891817192172601406) (lf 112155286749195) (lf 112155286749195))) (node (node (lf 129205167022243) (lf 1053967664244621352) (lf 129205167022243) (lf 129205167022243)) (node (lf 1108003719927611542) (lf 1144046255204073526) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148553160883421374) (lf 7305703361494888349704) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 83566373699608)))) (node (node (node (node (lf 548869) (lf 9150359763266782461976) (lf 548869) (lf 548869)) (node (lf 95119165653132) (lf 963864884029063212) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510157849) (lf 7896161328929044070458) (lf 6510157849) (lf 6510157849)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 8265123213309972791320) (lf 10134659219) (lf 10134659219)) (node (lf 434221) (lf 8855446056262632734764) (lf 434221) (lf 434221)) (node (lf 1876069) (lf 1053965465221333056) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 8191210135125922136086) (lf 3227975) (lf 3227975))) (node (node (lf 828750302635262088) (lf 981870486714056732) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 5436416071) (lf 1035940071326974004) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 9150666036628746534988) (lf 136904835899593) (lf 136904835899593)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 112155286831144) (lf 15235113123) (lf 15235113123)) (node (lf 14027432137) (lf 116553870213174) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 9372063005305799114848) (lf 2023603) (lf 2023603)) (node (lf 125351036977163) (lf 1071984267011932264) (lf 125351036977163) (lf 125351036977163)))) (node (node (node (lf 73735) (lf 1143997876691959832) (lf 73735) (lf 73735)) (node (lf 26941055115281) (lf 1080958476085542956) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066907) (lf 9372062984415078187066) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 828759097855049740) (lf 3326229) (lf 3326229))) (node (node (lf 83417800140907063963435012) (lf 774704900767809564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2080959) (lf 119852807667764) (lf 2080959) (lf 2080959)) (node (lf 108203214782563847118798918) (lf 1117024657037197376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 8191291202118238208026) (lf 3391829) (lf 3391829))) (node (node (lf 15944730714125) (lf 94562295316520) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399305) (lf 1026938369496236084) (lf 14027399305) (lf 14027399305)) (node (lf 130857656139946) (lf 9150593983432754987092) (lf 130857656139946) (lf 130857656139946)) (node (lf 3539327) (lf 8781505954281794551846) (lf 3539327) (lf 3539327))) (node (node (lf 56628540153895) (lf 1080973869248479272) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 1117002666804314166) (lf 14698602707) (lf 14698602707)) (node (lf 17114800375) (lf 828743704423596040) (lf 17114800375) (lf 17114800375)) (node (lf 1144030862041055243) (lf 8560289163674697580624) (lf 1144030862041055243) (lf 1144030862041055243)))) (node (node (node (lf 106507) (lf 1026904284635594776) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1053936877918748716) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195735) (lf 1026932871938015296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227941) (lf 7674566191972782178324) (lf 3227941) (lf 3227941))) (node (node (lf 118207768879251) (lf 7822194192156302082076) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161633475) (lf 1035930175722176564) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 8634040106774604464200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375457) (lf 999900283084193824) (lf 3375457) (lf 3375457))) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 129207314768067) (lf 1080987063388209204) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 9150566962934502342742) (lf 16040943847) (lf 16040943847)) (node (lf 102258474123275) (lf 909828291610361904) (lf 102258474123275) (lf 102258474123275))) (node (node (lf 57727112224777) (lf 1117010363385823272) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834326425623) (lf 1026943867054456886) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640414) (lf 8191093033839028895752) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1080992560946429963))) (node (node (node (lf 253963) (lf 8412634115505134338072) (lf 253963) (lf 253963)) (node (lf 16644513944) (lf 8265096202707324796972) (lf 16644513944) (lf 16644513944)) (node (lf 15101206689) (lf 1008923970718318656) (lf 15101206689) (lf 15101206689)) (node (lf 3326257) (lf 7010483406417541988374) (lf 3326257) (lf 3326257))) (node (node (lf 2214797321) (lf 1080949679992504348) (lf 2214797321) (lf 2214797321)) (node (lf 1630279) (lf 139646432968756) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 9150620998433449492552) (lf 62129454227497) (lf 62129454227497)) (node (lf 3441003) (lf 7305703376888051138596) (lf 3441003) (lf 3441003))) (node (node (lf 10805805208) (lf 123151745204264) (lf 10805805208) (lf 10805805208)) (node (lf 1827019) (lf 1144046255204073524) (lf 1827019) (lf 1827019)) (node (lf 16175194321) (lf 9150621008329054142554) (lf 16175194321) (lf 16175194321)) (node (lf 139646432886795) (lf 1044939579503476798) (lf 139646432886795) (lf 139646432886795))) (node (node (lf 1053944578930204834) (lf 1053968763756265512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839167561) (lf 954865381221597242) (lf 5839167561) (lf 5839167561)) (node (lf 2040049) (lf 855785093397463048) (lf 2040049) (lf 2040049)) (lf 1008889885857480728)))) (node (node (node (node (lf 286739) (lf 83567179104280) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 1035922479140732972) (lf 7449485359) (lf 7449485359)) (node (lf 12691792315561036808216) (lf 8265105217603160948794) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244535) (lf 9371972904725949218860) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 1035953265466703936) (lf 195719848542244) (lf 195719848542244)) (node (lf 3195211) (lf 7674611231267590848538) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 1053928081825726492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899528713) (lf 1144026463994478644) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621465800) (lf 8412679184486756958292) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3449251) (lf 8191147093527231856678) (lf 3449251) (lf 3449251))) (node (node (lf 55528357437477) (lf 123151745286184) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085556937) (lf 125351036977206) (lf 123709085556937) (lf 123709085556937)) (node (lf 135255098540210) (lf 9150666049822886068324) (lf 135255098540210) (lf 135255098540210)) (node (lf 136347495432203) (lf 8781541996272953114686) (lf 136347495432203) (lf 136347495432203)))) (node (node (node (lf 1122313) (lf 1143997876691976216) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 8264979109117012951084) (lf 62126769446953) (lf 62126769446953)) (node (lf 122060489244826) (lf 981894675969933376) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277079) (lf 1044936278015803404) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235091) (lf 85766202261532) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356162593) (lf 128649974431796) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 8633995070778330677320) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227993) (lf 828752502127362080) (lf 3227993) (lf 3227993))) (node (node (lf 88521223397525) (lf 981879282806915112) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663051) (lf 1117010363385823284) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 9150611997831264501844) (lf 62129856929895) (lf 62129856929895)) (node (lf 94560953106443) (lf 8781587019075087368230) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 15436406946) (lf 1080976068271767592) (lf 15436406946) (lf 15436406946)) (node (lf 14698569875) (lf 1117004865827602486) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 6493929528659879837704) (lf 17114783959) (lf 17114783959)) (lf 1080981565829988363))) (node (node (node (lf 1155085) (lf 1116976278525181976) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 7527172396562072010796) (lf 3557072917) (lf 3557072917)) (node (lf 140202699612375) (lf 1117004865827602496) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227943) (lf 891813891221798932) (lf 3227943) (lf 3227943))) (node (node (lf 14362542231) (lf 85765531271196) (lf 14362542231) (lf 14362542231)) (node (lf 14295867587) (lf 1144016568389681204) (lf 14295867587) (lf 14295867587)) (node (lf 62129454243941) (lf 8855419050058031251528) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375461) (lf 8560145022098342395936) (lf 3375461) (lf 3375461))) (node (node (lf 4228112407) (lf 123151745187880) (lf 4228112407) (lf 4228112407)) (node (lf 182524299550794) (lf 1053967664244621364) (lf 182524299550794) (lf 182524299550794)) (node (lf 1974385) (lf 8855446079352376918102) (lf 1974385) (lf 1974385)) (node (lf 117653515960331) (lf 1071957878195994672) (lf 117653515960331) (lf 117653515960331))) (node (node (lf 10920940892388331929608) (lf 1080983764853276712) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 118211661586583) (lf 1080989262411497526) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783983) (lf 7010510420318724866056) (lf 17114783983) (lf 17114783983)) (lf 6346382606463792283672))) (node (node (node (lf 2214731789) (lf 8265096191712208519192) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 8043744281021662281772) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181475939) (lf 1080981565829988416) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8560027923010472411158) (lf 3522869) (lf 3522869))) (node (node (lf 88520954929289) (lf 900805692213346332) (lf 88520954929289) (lf 88520954929289)) (node (lf 12027736550504451858438) (lf 981894675969933364) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66528037642313) (lf 9371999941716876279880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 855785095276511268) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 139646432886824) (lf 1335331) (lf 1335331)) (node (lf 1958111) (lf 918836583665713206) (lf 1958111) (lf 1958111)) (node (lf 132506789224625) (lf 9372063002007264231514) (lf 132506789224625) (lf 132506789224625)) (node (lf 1008908577555300363) (lf 999907981276201030) (lf 1008908577555300363) (lf 1008908577555300363))) (node (node (lf 3288703019) (lf 1080992560946429992) (lf 3288703019) (lf 3288703019)) (node (lf 8120967255) (lf 1026922976333267002) (lf 8120967255) (lf 8120967255)) (node (lf 3187075) (lf 999900281473581064) (lf 3187075) (lf 3187075)) (lf 1080947480969150488)))) (node (node (node (node (lf 1597587) (lf 963853888912785432) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1144008871808237612) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 8486511182484352008250) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 9371954879332323426328) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 9150666019036560490540) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241445) (lf 1144039658134208576) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 855785094605422618) (lf 3457357) (lf 3457357))) (node (node (lf 120409073868947) (lf 8265042150715703230492) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729796874249) (lf 1026937269984591924) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 9150548947436481200212) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 131948912050216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 136347495432246) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 9372026979807314968678) (lf 8121147479) (lf 8121147479)) (node (lf 1053952271081603083) (lf 8781587032269226901566) (lf 1053952271081603083) (lf 1053952271081603083)))) (node (node (node (lf 79791760605864921497911300) (lf 8264979098121896673304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450156) (lf 900814488306450476) (lf 1450156) (lf 1450156)) (node (lf 53332690034775) (lf 1053952271081603136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 7674755338759085572108) (lf 3195163) (lf 3195163))) (node (node (lf 954848893111279762) (lf 1026906483658653724) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 5570617411) (lf 102258876825652) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 8412670170690432434248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 8560036935707285307424) (lf 3391835) (lf 3391835))) (node (node (lf 720662262378037388) (lf 1053936877918584872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328519691929477130) (lf 1035947767908483124) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 69826572574767) (lf 9371981933915436531796) (lf 69826572574767) (lf 69826572574767)) (node (lf 139646432772107) (lf 828759099868315690) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 26940786663461) (lf 1035944469373550632) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916693) (lf 1117009263874179126) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161192) (lf 828750301493461000) (lf 206716307161192) (lf 206716307161192)) (lf 1053962166686400523))) (node (node (node (lf 81000834017453136398098442) (lf 7896107267041817853976) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11437512784544503578662) (lf 8265042159511796252716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 1008922871206674496) (lf 6510338129) (lf 6510338129)) (node (lf 3457321) (lf 7674701299961603538964) (lf 3457321) (lf 3457321))) (node (node (lf 13745439023113) (lf 918820090991247388) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369609417) (lf 117653516058676) (lf 15369609417) (lf 15369609417)) (node (lf 66528037642343) (lf 8855446071655795523656) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506533) (lf 6494001601647080685604) (lf 3506533) (lf 3506533))) (node (node (lf 35736342732825) (lf 131948911951912) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758980237) (lf 1053968763756265524) (lf 13758980237) (lf 13758980237)) (node (lf 62129454063665) (lf 9150621006130030886998) (lf 62129454063665) (lf 62129454063665)) (node (lf 136347495333895) (lf 8560145030894435418160) (lf 136347495333895) (lf 136347495333895))) (node (node (lf 90068884478223274941366282) (lf 1080987063388209192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116066455) (lf 1144040757645852726) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114587327) (lf 8560036922513145774088) (lf 17114587327) (lf 17114587327)) (lf 8264843990133075312664))) (node (node (node (lf 3288473609) (lf 9371900836136794882072) (lf 3288473609) (lf 3288473609)) (node (lf 102816283967642) (lf 8634040091381441675308) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 1026940568519524416) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 891813891356016662) (lf 3522871) (lf 3522871))) (node (node (lf 101715631349909) (lf 1026906483658768412) (lf 101715631349909) (lf 101715631349909)) (node (lf 14430052551) (lf 1053952271081603124) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404901) (lf 8486457149184428113996) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408241) (lf 1044936279626416164) (lf 3408241) (lf 3408241))) (node (node (lf 11208532131) (lf 963872580610506792) (lf 11208532131) (lf 11208532131)) (node (lf 62127843418185) (lf 1008908577555300406) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 8634112177562782056544) (lf 974931) (lf 974931)) (node (lf 109955995140103) (lf 999910180299456586) (lf 109955995140103) (lf 109955995140103))) (node (node (lf 3288703013) (lf 1144046255204073512) (lf 3288703013) (lf 3288703013)) (node (lf 8120885273) (lf 1116994970222854202) (lf 8120885273) (lf 8120885273)) (node (lf 3350935) (lf 7674701293364533772296) (lf 3350935) (lf 3350935)) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 90117) (lf 8486276976612030644248) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 900814488306352172) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704851481) (lf 9371846811632964010042) (lf 5704851481) (lf 5704851481)) (node (lf 3211529) (lf 8560226073697495678984) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 8855401009271242670104) (lf 1543675923) (lf 1543675923)) (node (lf 532533) (lf 9371927868729675431980) (lf 532533) (lf 532533)) (node (lf 15772442819) (lf 1144034160575987776) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278484) (lf 918820090991345692) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15503909063) (lf 963882476215304244) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915977) (lf 9150593979034708475980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359091) (lf 8560226089090658467876) (lf 3359091) (lf 3359091))) (node (node (lf 12013854883) (lf 1080966172666970152) (lf 12013854883) (lf 12013854883)) (node (lf 12396716465226405969936) (lf 1116994970222805046) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1666396739890462770) (lf 9371999954911015813216) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119852807749639) (lf 1071971072872398928) (lf 119852807749639) (lf 119852807749639)))) (node (node (node (lf 2483101701) (lf 1053925882802372632) (lf 2483101701) (lf 2483101701)) (node (lf 62125695688745) (lf 1008900880973873196) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224209946) (lf 9371972912422530613306) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 46732801155093) (lf 9150638986443679940632) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564858) (lf 112155286749236) (lf 1564858) (lf 1564858)) (node (lf 57731273252903) (lf 1080992560946430016) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260753) (lf 7674701303260138422298) (lf 3260753) (lf 3260753))) (node (node (lf 1286173) (lf 8855464061865049227292) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 1144030862041055284) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411765419) (lf 8486511196778003169364) (lf 131407411765419) (lf 131407411765419)) (node (lf 3441023) (lf 7305766428382346068006) (lf 3441023) (lf 3441023))) (node (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 1035937872303685686) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 7453115184498247565320) (lf 7986798679) (lf 7986798679)) (node (lf 1080976068271767563) (lf 8560289158177139441734) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 1638537) (lf 963853888912883736) (lf 1638537) (lf 1638537)) (node (lf 1466419) (lf 1008900880973955116) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 963882476215304256) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089))) (node (node (lf 84022336846697872777953286) (lf 6862963500321660567580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 981886979388424244) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 9371900862525073948744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 891813892027105312) (lf 3277151) (lf 3277151))) (node (node (lf 2214846491) (lf 102258474123304) (lf 2214846491) (lf 2214846491)) (node (lf 129207314784459) (lf 1026943867054456884) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 9372026969911710318676) (lf 16175194347) (lf 16175194347)) (node (lf 1026915279751708683) (lf 8560289142783976652842) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 57727112241161) (lf 1026938369496236072) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376054807) (lf 1144031961552699446) (lf 6376054807) (lf 6376054807)) (node (lf 136905708339384) (lf 828752500516749320) (lf 136905708339384) (lf 136905708339384)) (lf 1144037459110920203))) (node (node (node (lf 13691617421) (lf 9150485864056349065240) (lf 13691617421) (lf 13691617421)) (node (lf 2031801) (lf 8855355984270085161004) (lf 2031801) (lf 2031801)) (node (lf 15101321425) (lf 1117009263874179136) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 7010456384819777716246) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 1026906483658752028) (lf 18143619751945) (lf 18143619751945)) (node (lf 125358554284226) (lf 128649974513716) (lf 125358554284226) (lf 125358554284226)) (node (lf 57731273269289) (lf 9371972920119112007752) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457383) (lf 8560036937906308562980) (lf 3457383) (lf 3457383))) (node (node (lf 87046200935750735069642768) (lf 116553870131240) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1827025) (lf 1117021358502264884) (lf 1827025) (lf 1827025)) (node (lf 1657386792259289136) (lf 8855446081551400173658) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 123151745204235) (lf 909831590682116158) (lf 123151745204235) (lf 123151745204235))) (node (node (lf 102266125508770) (lf 1080989262411497512) (lf 102266125508770) (lf 102266125508770)) (node (lf 1108007568553853078) (lf 1144050653250650166) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089209) (lf 7674638242969750470664) (lf 2089209) (lf 2089209)) (lf 83567179005976)))) (node (node (node (node (lf 155659) (lf 9371720692151699734552) (lf 155659) (lf 155659)) (node (lf 96768634421388) (lf 981879282806980652) (lf 96768634421388) (lf 96768634421388)) (node (lf 8120967193) (lf 8265096210403906191418) (lf 8120967193) (lf 8120967193)) (node (lf 3326217) (lf 7453160222693544607756) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 9150566928849641881624) (lf 10403094675) (lf 10403094675)) (node (lf 434205) (lf 9150593961442522431532) (lf 434205) (lf 434205)) (node (lf 195720049893474) (lf 1080987063388209216) (lf 195720049893474) (lf 195720049893474)) (node (lf 3260743) (lf 828750302701420570) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 1008892084880932892) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 1053954470104891444) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 9372026965513663807564) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 116553870213160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206733) (lf 117653516058678) (lf 15101206733) (lf 15101206733)) (node (lf 1859795) (lf 8855473108646722584676) (lf 1859795) (lf 1859795)) (node (lf 126450682822667) (lf 7674737351848366751806) (lf 126450682822667) (lf 126450682822667)))) (node (node (node (lf 188423) (lf 837753097467379736) (lf 188423) (lf 188423)) (node (lf 62125695672361) (lf 1144008871808253996) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245001371) (lf 918844280247222336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 83418980732527781374738436) (lf 85765396955164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17047216314) (lf 123151745204276) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563847118798886) (lf 1144046255204073536) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 8560226083593100328986) (lf 3424597) (lf 3424597))) (node (node (lf 18143888187405) (lf 900814488306286632) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012041) (lf 1035945568885194804) (lf 15638012041) (lf 15638012041)) (node (lf 130857655943338) (lf 9371954912317672259668) (lf 130857655943338) (lf 130857655943338)) (node (lf 85765396856843) (lf 7674737338654227218470) (lf 85765396856843) (lf 85765396856843))) (node (node (lf 88858040197222780681601030) (lf 1117002666804314152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 1144024264971190326) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 5903633718300100444168) (lf 16712130791) (lf 16712130791)) (node (lf 1008923970718318603) (lf 8781695128555888640080) (lf 1008923970718318603) (lf 1008923970718318603)))) (node (node (node (lf 221195) (lf 1035911484024553496) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 1080958476085624876) (lf 12550824099) (lf 12550824099)) (node (lf 15101321435) (lf 1035940071326974016) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 828753600833699860) (lf 3309861) (lf 3309861))) (node (node (lf 10201784466) (lf 7895981168451274506268) (lf 10201784466) (lf 10201784466)) (node (lf 13758963907) (lf 1053944574500094004) (lf 13758963907) (lf 13758963907)) (node (lf 9076870068535266164902) (lf 8855401035659521736776) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408225) (lf 1044936279357980704) (lf 3408225) (lf 3408225))) (node (node (lf 2080595991) (lf 116553870114856) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173263995074) (lf 1117015860944044084) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 17114718443) (lf 8412724221582542372950) (lf 17114718443) (lf 17114718443)) (node (lf 4295393291) (lf 936849889374634032) (lf 4295393291) (lf 4295393291))) (node (node (lf 57727649128457) (lf 1144031961552699432) (lf 57727649128457) (lf 57727649128457)) (node (lf 52232641372183) (lf 1035951066443415606) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884563640382) (lf 8560027915313891016712) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144042956669141003))) (node (node (node (lf 385035) (lf 8486421091800106762264) (lf 385035) (lf 385035)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 1026938369496236096) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 6125057705276382412822) (lf 3391797) (lf 3391797))) (node (node (lf 88520954929301) (lf 1116978477548339228) (lf 88520954929301) (lf 88520954929301)) (node (lf 56630687899719) (lf 918844280247222324) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 9371981927318366765128) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 7674638258362913259556) (lf 3457387) (lf 3457387))) (node (node (lf 15033704604) (lf 125351036895272) (lf 15033704604) (lf 15033704604)) (node (lf 1958091) (lf 1144050653250650164) (lf 1958091) (lf 1958091)) (node (lf 16175194289) (lf 9150639022727563657306) (lf 16175194289) (lf 16175194289)) (node (lf 102258876825611) (lf 1071961177267748926) (lf 102258876825611) (lf 102258876825611))) (node (node (lf 128655344099490) (lf 1080990361923141672) (lf 128655344099490) (lf 128655344099490)) (node (lf 8120885333) (lf 963872580610555962) (lf 8120885333) (lf 8120885333)) (node (lf 2040033) (lf 891813890416492552) (lf 2040033) (lf 2040033)) (lf 1026904284635398168)))) (node (node (node (node (lf 548883) (lf 900803493190074392) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 1053936877918650412) (lf 3154468903) (lf 3154468903)) (node (lf 12691900401952093700120) (lf 9371909862027747311674) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 8634085116382599184408) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 8855473077860397006892) (lf 69823350956091) (lf 69823350956091)) (node (lf 195720049893412) (lf 1053967664244621376) (lf 195720049893412) (lf 195720049893412)) (node (lf 3375437) (lf 828759098794573850) (lf 3375437) (lf 3375437))) (node (node (lf 102814874558611) (lf 1080949679992602652) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729259986953) (lf 963886874261880884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 8486466160781729382484) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473785) (lf 8560081975002093977638) (lf 3473785) (lf 3473785))) (node (node (lf 55528894308389) (lf 125351036977192) (lf 55528894308389) (lf 55528894308389)) (node (lf 132505178579145) (lf 126450682822710) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023543) (lf 9372026978707803340900) (lf 2023543) (lf 2023543)) (node (lf 139646432968715) (lf 7674755366246876266558) (lf 139646432968715) (lf 139646432968715)))) (node (node (node (lf 40134926082057) (lf 837753097870065688) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695639569) (lf 8486340038001930223660) (lf 62125695639569) (lf 62125695639569)) (node (lf 122060489179290) (lf 1008916274136809536) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293463) (lf 7453340366678639755276) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670547) (lf 954848888546983964) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477601) (lf 131948911968308) (lf 4362477601) (lf 4362477601)) (node (lf 128108608643239) (lf 9150503904843137646664) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277145) (lf 8560027928508030550048) (lf 3277145) (lf 3277145))) (node (node (lf 88521223397517) (lf 1008900880973791272) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829979623499) (lf 1144031961552699444) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 8634112170965712289876) (lf 69826572574827) (lf 69826572574827)) (node (lf 3624206347) (lf 8560289140584953397286) (lf 3624206347) (lf 3624206347))) (node (node (lf 15436406946) (lf 963886874261880872) (lf 15436406946) (lf 15436406946)) (node (lf 8043744303020015894674) (lf 963886874261880886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 828744803935240200) (lf 16577781975) (lf 16577781975)) (lf 1144031961552699403))) (node (node (node (lf 80999653353768227677749252) (lf 1143997876692058136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 7822320301741961707564) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 17114587355) (lf 1144026463994478656) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 936849887495585812) (lf 3309863) (lf 3309863))) (node (node (lf 14362534034) (lf 837755296490618908) (lf 14362534034) (lf 14362534034)) (node (lf 15369609411) (lf 109955995140148) (lf 15369609411) (lf 15369609411)) (node (lf 66527500755045) (lf 8412724213885960978504) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 8191291205416773091360) (lf 3391845) (lf 3391845))) (node (node (lf 6375596055) (lf 125351036878888) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 1080989262411497524) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 9150593984532266614870) (lf 62129856913489) (lf 62129856913489)) (node (lf 119852807651339) (lf 7453340386469849055280) (lf 119852807651339) (lf 119852807651339))) (node (node (lf 10920940892388331913224) (lf 1117012562409111592) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 135804653068487) (lf 1117018059967332406) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783935) (lf 7305658325498614562824) (lf 17114783935) (lf 17114783935)) (lf 702645108243398680))) (node (node (node (lf 3288473613) (lf 8486457120597125791768) (lf 3288473613) (lf 3288473613)) (node (lf 104466155454634) (lf 8265105209906579554348) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181492323) (lf 1117010363385823296) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 6494001593950499291158) (lf 3359031) (lf 3359031))) (node (node (lf 101715631349911) (lf 954848888547098652) (lf 101715631349911) (lf 101715631349911)) (node (lf 12027736550504384708614) (lf 1008916274136809524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 9150666034429723279432) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309935) (lf 891813892295540772) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 102258876825640) (lf 2617548835) (lf 2617548835)) (node (lf 1071978771065159878) (lf 954865381221548086) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16174948529) (lf 8486529217773582450784) (lf 16174948529) (lf 16174948529)) (node (lf 1026922976333217803) (lf 1044943977549987910) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 26941055131661) (lf 1117021358502264872) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510272537) (lf 1035930175722225722) (lf 6510272537) (lf 6510272537)) (node (lf 3252619) (lf 1044936277747367944) (lf 3252619) (lf 3252619)) (lf 774702702281457688)))) (node (node (node (node (lf 1597603) (lf 981868287690702872) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 837764092583657516) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905995) (lf 8855446063959214129210) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 828750301761896460) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 8486529178191163850776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 9372026947921477763116) (lf 34638576148527) (lf 34638576148527)) (node (lf 127558718603428) (lf 1053968763756265536) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490125) (lf 891813891624452122) (lf 3490125) (lf 3490125))) (node (node (lf 102265051635858) (lf 8855392004271011168284) (lf 102265051635858) (lf 102265051635858)) (node (lf 7047028745) (lf 1035944469373550644) (lf 7047028745) (lf 7047028745)) (node (lf 1630363545429098538) (lf 9371909876321398472788) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 136347495432232) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 139646432968758) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 9372063008604333998182) (lf 8121147447) (lf 8121147447)) (node (lf 1144024264971190283) (lf 8560289153779092930622) (lf 1144024264971190283) (lf 1144024264971190283)))) (node (node (node (lf 79791760605869319544422404) (lf 9371783742546483036184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16107577516) (lf 918828887084367916) (lf 16107577516) (lf 16107577516)) (node (lf 69825498701915) (lf 1080973869248479296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 8191264172823892541452) (lf 3244315) (lf 3244315))) (node (node (lf 116558434312338) (lf 1080949679992406044) (lf 116558434312338) (lf 116558434312338)) (node (lf 1630403) (lf 900822184887795764) (lf 1630403) (lf 1630403)) (node (lf 135805324288199) (lf 8486457146985404858440) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 828759099197227040) (lf 3440987) (lf 3440987))) (node (node (lf 87971467575444) (lf 1080958476085461032) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758980291) (lf 1053962166686400564) (lf 13758980291) (lf 13758980291)) (node (lf 69826438324327) (lf 8855491114249139077204) (lf 69826438324327) (lf 69826438324327)) (node (lf 94561490010123) (lf 855785095679164458) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 22542605918217) (lf 1080980466318344232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295908500) (lf 1144030862041055286) (lf 14295908500) (lf 14295908500)) (node (lf 16712130793) (lf 7674566185375712411656) (lf 16712130793) (lf 16712130793)) (lf 1080983764853276683))) (node (node (node (lf 81000834017453136196747268) (lf 8265042148516679974936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11437512784544503578646) (lf 8486403088396713525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 1026937269984591936) (lf 6510338081) (lf 6510338081)) (node (lf 3522857) (lf 8191264177221939052564) (lf 3522857) (lf 3522857))) (node (node (lf 1677910037) (lf 954848888547082268) (lf 1677910037) (lf 1677910037)) (node (lf 15369674953) (lf 119852807749684) (lf 15369674953) (lf 15369674953)) (node (lf 62129454243913) (lf 9150593976835685220424) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539301) (lf 828753601907441700) (lf 3539301) (lf 3539301))) (node (node (lf 53328528777241) (lf 136347495333928) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027432077) (lf 1080990361923141684) (lf 14027432077) (lf 14027432077)) (node (lf 1657386792662138960) (lf 9150666042126304673878) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 136347495333899) (lf 8191291214212866113584) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 102815948431523) (lf 1117015860944044072) (lf 102815948431523) (lf 102815948431523)) (node (lf 1108007568553951430) (lf 1117021358502264886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310388959) (lf 828755799051681800) (lf 140204310388959) (lf 140204310388959)) (lf 8486204919017992585240))) (node (node (node (lf 5435957257) (lf 8043744270026546003992) (lf 5435957257) (lf 5435957257)) (node (lf 532539) (lf 8855401020266358947884) (lf 532539) (lf 532539)) (node (lf 15369789603) (lf 1035947767908483136) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 909828289865531414) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 1116978477548355612) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503794375) (lf 1080973869248479284) (lf 15503794375) (lf 15503794375)) (node (lf 136904835916005) (lf 8855392030659290234956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 1071957877390688292) (lf 3441009) (lf 3441009))) (node (node (lf 11476967587) (lf 981886979388424232) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192781) (lf 1026922976333217846) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 8855473106447699329120) (lf 974899) (lf 974899)) (node (lf 109955995140107) (lf 1044946176573243466) (lf 109955995140107) (lf 109955995140107))) (node (node (lf 26941055082509) (lf 1144050653250650152) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510256201) (lf 1144016568389730362) (lf 6510256201) (lf 6510256201)) (node (lf 3449251) (lf 8560145008904202862600) (lf 3449251) (lf 3449251)) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 155653) (lf 8633850929201975492632) (lf 155653) (lf 155653)) (node (lf 96768634470564) (lf 918828887084269612) (lf 96768634470564) (lf 96768634470564)) (node (lf 8120868889) (lf 7822338323837052616762) (lf 8120868889) (lf 8120868889)) (node (lf 3227913) (lf 8560289124092278980616) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 532525) (lf 8412724198492798189612) (lf 532525) (lf 532525)) (node (lf 15772442787) (lf 1026943867054456896) (lf 15772442787) (lf 15772442787)) (node (lf 3162439) (lf 7305766419586253045782) (lf 3162439) (lf 3162439))) (node (node (lf 828746454143238280) (lf 954848888547180572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1035945575462789314) (lf 1008918473160097844) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905372803301) (lf 9371954907919625748556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391859) (lf 8560289139485441769508) (lf 3391859) (lf 3391859))) (node (node (lf 15235080355) (lf 1144016568389681192) (lf 15235080355) (lf 15235080355)) (node (lf 12396716473473078755344) (lf 109955995140150) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023651) (lf 9150666047623862812768) (lf 2023651) (lf 2023651)) (node (lf 119852807749643) (lf 1044957171689521246) (lf 119852807749643) (lf 119852807749643)))) (node (node (node (lf 1409392645) (lf 1080947480969248792) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 1026915279751790636) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558295504352788506) (lf 9371981919621785370682) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 828755799320117260) (lf 3195157) (lf 3195157))) (node (node (lf 46731190509573) (lf 9150666008041444212760) (lf 46731190509573) (lf 46731190509573)) (node (lf 17047216314) (lf 116553870131252) (lf 17047216314) (lf 17047216314)) (node (lf 65428391780423) (lf 1117021358502264896) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342673) (lf 8191210137324945391642) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236565) (lf 94561490010152) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912455614601) (lf 981902372551442484) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207851638955) (lf 8634085149367948017748) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473791) (lf 7674701309857208188966) (lf 3473791) (lf 3473791))) (node (node (lf 15302230181) (lf 1026930672914726952) (lf 15302230181) (lf 15302230181)) (node (lf 14295916739) (lf 1053952271081603126) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647)) (node (lf 1144026463994478603) (lf 8781650087062056714310) (lf 1144026463994478603) (lf 1144026463994478603)))) (node (node (node (lf 13423018121) (lf 981868287690801176) (lf 13423018121) (lf 13423018121)) (node (lf 3691421747) (lf 1026915279751872556) (lf 3691421747) (lf 3691421747)) (node (lf 12913288357932669026390) (lf 981896874993221696) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3326241) (lf 828747003763834900) (lf 3326241) (lf 3326241))) (node (node (lf 84023517438318590189256710) (lf 774704902110019612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1008908577555300404) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8265105225299742343240) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 909828290536620064) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 4295393320) (lf 2214846487) (lf 2214846487)) (node (lf 14698504387) (lf 1035951066443415604) (lf 14698504387) (lf 14698504387)) (node (lf 16175194343) (lf 9372062998708729348180) (lf 16175194343) (lf 16175194343)) (node (lf 1080958476085461003) (lf 855785096081817648) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 26940786647049) (lf 1035945568885194792) (lf 26940786647049) (lf 26940786647049)) (node (lf 7986667591) (lf 1035947767908483126) (lf 7986667591) (lf 7986667591)) (node (lf 2089087) (lf 7305649318299359805448) (lf 2089087) (lf 2089087)) (lf 1053967664244621323))) (node (node (node (lf 139275) (lf 9371846792941266337816) (lf 139275) (lf 139275)) (node (lf 16644513944) (lf 9150503889449974857772) (lf 16644513944) (lf 16644513944)) (node (lf 123710025113761) (lf 1144030862041055296) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326251) (lf 8191048005539336503318) (lf 3326251) (lf 3326251))) (node (node (lf 2214797333) (lf 1035913683047710748) (lf 2214797333) (lf 2214797333)) (node (lf 125358554316994) (lf 131948912050228) (lf 125358554316994) (lf 125358554316994)) (node (lf 66528037642341) (lf 8634112164368642523208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 828755800930730020) (lf 3359083) (lf 3359083))) (node (node (lf 87046201075363972919787536) (lf 117653515976744) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1958097) (lf 1144042956669141044) (lf 1958097) (lf 1958097)) (node (lf 16175194345) (lf 9150593986731289870426) (lf 16175194345) (lf 16175194345)) (node (lf 128649974431755) (lf 936853188446388286) (lf 128649974431755) (lf 128649974431755))) (node (node (lf 128654404575394) (lf 1117018059967332392) (lf 128654404575394) (lf 128654404575394)) (node (lf 9076798001593970114710) (lf 900822184887844922) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089201) (lf 8191147077034557440008) (lf 2089201) (lf 2089201)) (lf 954846689523728408)))) (node (node (node (node (lf 286731) (lf 83566508015640) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 1008900880973856812) (lf 3288719403) (lf 3288719403)) (node (lf 8120770585) (lf 8855392020763685584954) (lf 8120770585) (lf 8120770585)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 9371927857734559154200) (lf 12013707411) (lf 12013707411)) (node (lf 368669) (lf 9371954890327439704108) (lf 368669) (lf 368669)) (node (lf 1603338648727339044) (lf 1117015860944044096) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342663) (lf 7010483408616565243930) (lf 3342663) (lf 3342663))) (node (node (lf 85231410240267290920763402) (lf 1026906483658850332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453641) (lf 1080976068271767604) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465828) (lf 9372062994310682837068) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408249) (lf 7010555472807673069606) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 117653516058664) (lf 1351717) (lf 1351717)) (node (lf 16174948557) (lf 119852807749686) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 9150621013826612281444) (lf 1859763) (lf 1859763)) (node (lf 128649974513675) (lf 8191246185913173721150) (lf 128649974513675) (lf 128649974513675)))) (node (node (node (lf 319495) (lf 83567179120664) (lf 319495) (lf 319495)) (node (lf 62126769446957) (lf 837764092986343468) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 954873077803057216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 891813890684928012) (lf 3211543) (lf 3211543))) (node (node (lf 83418980840616371656237074) (lf 85765531172892) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362592305) (lf 125351036895284) (lf 4362592305) (lf 4362592305)) (node (lf 108203214755541699262988326) (lf 1144050653250650176) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 8781587012478017601562) (lf 3490133) (lf 3490133))) (node (node (lf 2214830101) (lf 954857684640038952) (lf 2214830101) (lf 2214830101)) (node (lf 128107132035209) (lf 1053959967663112244) (lf 128107132035209) (lf 128107132035209)) (node (lf 129207784521898) (lf 8486529211176512684116) (lf 129207784521898) (lf 129207784521898)) (node (lf 85766202163211) (lf 8191246172719034187814) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 88859811084653856798556166) (lf 1008918473160097832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 954875276826345526) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 6051207670890045292552) (lf 16712130775) (lf 16712130775)) (node (lf 1026938369496236043) (lf 8781695136252470034526) (lf 1026938369496236043) (lf 1026938369496236043)))) (node (node (node (lf 352267) (lf 1053925882802470936) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 1116987273641459756) (lf 12550824083) (lf 12550824083)) (node (lf 15101321431) (lf 1053954470104891456) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 828759098391920660) (lf 3162407) (lf 3162407))) (node (node (lf 117657945956498) (lf 8412490002516081475612) (lf 117657945956498) (lf 117657945956498)) (node (lf 14295834819) (lf 1080966172666970164) (lf 14295834819) (lf 14295834819)) (node (lf 9076870067985174806694) (lf 9150548940839411433544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 7674701306558673305632) (lf 3490145) (lf 3490145))) (node (node (lf 4228112411) (lf 117653515960360) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 1144037459110920244) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 8486511197877514797142) (lf 17114718439) (lf 17114718439)) (node (lf 112155286732811) (lf 999900284157935664) (lf 112155286732811) (lf 112155286732811))) (node (node (lf 10920940892388331929636) (lf 1026940568519524392) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 122609976631495) (lf 1117015860944044086) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 6494001586253917896712) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144046255204073483))) (node (node (node (lf 9961448981879765155846) (lf 9150503878454858579992) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 34638576050203) (lf 8855392013067104190508) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1035945568885194816) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 6493992586751244533782) (lf 3473717) (lf 3473717))) (node (node (lf 84122774184073) (lf 1144000075715215388) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027664485213765386246) (lf 954873077803057204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500738601) (lf 8855491107652069310536) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 8191147092427720228900) (lf 3506539) (lf 3506539))) (node (node (lf 15033704600) (lf 126450682740776) (lf 15033704600) (lf 15033704600)) (node (lf 1827015) (lf 102258876825654) (lf 1827015) (lf 1827015)) (node (lf 16175145169) (lf 9150666044325327929434) (lf 16175145169) (lf 16175145169)) (node (lf 918836583665713163) (lf 909835988728627270) (lf 918836583665713163) (lf 918836583665713163))) (node (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 5839167513) (lf 981886979388473402) (lf 5839167513) (lf 5839167513)) (node (lf 1974497) (lf 909828288926007304) (lf 1974497) (lf 1974497)) (lf 1035911484024356888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817891967991832) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 1080958476085526572) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449786056728) (lf 8265123232001670463546) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 9150620983040286703660) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241507) (lf 1080989262411497536) (lf 15638241507) (lf 15638241507)) (node (lf 3391821) (lf 7010555466210603302938) (lf 3391821) (lf 3391821))) (node (node (lf 120407060603027) (lf 1116978477548437532) (lf 120407060603027) (lf 120407060603027)) (node (lf 7047094345) (lf 981901273039798324) (lf 7047094345) (lf 7047094345)) (node (lf 1925227) (lf 8634040113371674230868) (lf 1925227) (lf 1925227)) (node (lf 3539321) (lf 855785095410728998) (lf 3539321) (lf 3539321))) (node (node (lf 55528894341157) (lf 126450682822696) (lf 55528894341157) (lf 55528894341157)) (node (lf 132506252353737) (lf 128649974513718) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523817079) (lf 9150639029324633423974) (lf 8523817079) (lf 8523817079)) (node (lf 918844280247222283) (lf 8191291221909447508030) (lf 918844280247222283) (lf 918844280247222283)))) (node (node (node (lf 79790579942186610048679940) (lf 7822257240352062128152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91880723694654925561987088) (lf 9150422824656682041388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410617757850) (lf 1026930672914726976) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326231) (lf 7674701295563557027852) (lf 3326231) (lf 3326231))) (node (node (lf 117108525703317) (lf 963856087935942684) (lf 117108525703317) (lf 117108525703317)) (node (lf 1441187619047604256) (lf 136347495350324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 7896161336625625464904) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342681) (lf 828753601639006240) (lf 3342681) (lf 3342681))) (node (node (lf 86322065875085) (lf 1026915279751708712) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175256454401242972170) (lf 1008926169741606964) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 69826572574823) (lf 8855473099850629562452) (lf 69826572574823) (lf 69826572574823)) (node (lf 4295294983) (lf 8781650069469870669862) (lf 4295294983) (lf 4295294983))) (node (node (lf 1884327) (lf 1008922871206674472) (lf 1884327) (lf 1884327)) (node (lf 1744981) (lf 1008922871206674486) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723990) (lf 6051252706886319079432) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 1008926169741606923))) (node (node (node (lf 81000833945388945089052676) (lf 7527172385566955733016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 7896107278036934131756) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479638) (lf 963886874261880896) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326247) (lf 1044936278552674324) (lf 3326247) (lf 3326247))) (node (node (lf 1253401) (lf 85766202359836) (lf 1253401) (lf 1253401)) (node (lf 15369674947) (lf 112155286831156) (lf 15369674947) (lf 15369674947)) (node (lf 57731273498697) (lf 8486511190180933402696) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 8560226086891635212320) (lf 3424613) (lf 3424613))) (node (node (lf 6375858207) (lf 126450682724392) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199564) (lf 1117018059967332404) (lf 182524098199564) (lf 182524098199564)) (node (lf 62129856913457) (lf 9371954913417183887446) (lf 62129856913457) (lf 62129856913457)) (node (lf 125351036878859) (lf 7674701315354766327856) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 122609976533143) (lf 1144039658134208566) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718431) (lf 7674593206973476683784) (lf 17114718431) (lf 17114718431)) (lf 702645109048705048))) (node (node (node (lf 5435957261) (lf 8855392002071987912728) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454618) (lf 8412679162496524402732) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 1144031961552699456) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 828753600967917590) (lf 3408183) (lf 3408183))) (node (node (lf 101715094462601) (lf 963856087936057372) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490512067) (lf 1026930672914726964) (lf 13490512067) (lf 13490512067)) (node (lf 62129453998121) (lf 9372026963314640552008) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342703) (lf 936849888569327652) (lf 3342703) (lf 3342703))) (node (node (lf 2885984291) (lf 918836583665713192) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 963872580610506806) (lf 1712209) (lf 1712209)) (node (lf 1085498367650955440) (lf 8855464099248444571744) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 1053944574500093963) (lf 1071965575314260038) (lf 1053944574500093963) (lf 1053944574500093963))) (node (node (lf 3020251173) (lf 1144042956669141032) (lf 3020251173) (lf 3020251173)) (node (lf 8120885321) (lf 1053944574500143162) (lf 8120885321) (lf 8120885321)) (node (lf 3260675) (lf 1071957875511640072) (lf 3260675) (lf 3260675)) (lf 6862963498122637312024)))) (node (node (node (node (lf 13020446866) (lf 1008889885857579032) (lf 13020446866) (lf 13020446866)) (node (lf 7449600047) (lf 94562295398444) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 9371954898024021098554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 8855464059666025971736) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 102258474139700) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1080990361923141696) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 936849887898239002) (lf 3178833) (lf 3178833))) (node (node (lf 119857237680274) (lf 8855419025868775440412) (lf 119857237680274) (lf 119857237680274)) (node (lf 14027399367) (lf 1053958868151468084) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545428901930) (lf 8265123246295321624660) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359103) (lf 999900283486847014) (lf 3359103) (lf 3359103))) (node (node (lf 11544076450) (lf 139646432968744) (lf 11544076450) (lf 11544076450)) (node (lf 6107603027) (lf 954873077803057206) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 9150666053121420951658) (lf 8523800679) (lf 8523800679)) (node (lf 981896874993221643) (lf 8781695118660283990078) (lf 981896874993221643) (lf 981896874993221643)))) (node (node (node (lf 79791760605869320014209030) (lf 900803493190172696) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16107577516) (lf 954857684640202796) (lf 16107577516) (lf 16107577516)) (node (lf 69825498701911) (lf 1117002666804314176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 8781559983183671934988) (lf 3178785) (lf 3178785))) (node (node (lf 116558702747794) (lf 1116978477548240924) (lf 116558702747794) (lf 116558702747794)) (node (lf 1663171) (lf 918836583665713204) (lf 1663171) (lf 1663171)) (node (lf 135805324288167) (lf 8634031099575349706824) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 7674638256163890004000) (lf 3473755) (lf 3473755))) (node (node (lf 87971467575436) (lf 1116987273641295912) (lf 87971467575436) (lf 87971467575436)) (node (lf 14698520779) (lf 1080983764853276724) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291503) (lf 9150639019429028773972) (lf 69826438291503) (lf 69826438291503)) (node (lf 94561624227851) (lf 936849888971980842) (lf 94561624227851) (lf 94561624227851))) (node (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 1761367) (lf 1008923970718318646) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 8560009900915381501960) (lf 16712130745) (lf 16712130745)) (lf 1144034160575987723))) (node (node (node (lf 112711552966797) (lf 8412616101106624823320) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 9371846803936382615596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 1035944469373550656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 8191291198819703324692) (lf 3162411) (lf 3162411))) (node (node (lf 18143619768329) (lf 963856087936040988) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369674957) (lf 123151745286196) (lf 15369674957) (lf 15369674957)) (node (lf 62129454243881) (lf 9371954905720602493000) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293661) (lf 139646432870440) (lf 53330676293661) (lf 53330676293661)) (node (lf 114362968260748) (lf 1117019159478976564) (lf 114362968260748) (lf 114362968260748)) (node (lf 1657386792662138928) (lf 9372026971011221946454) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 139646432870411) (lf 8560226095687728234544) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 129204227498147) (lf 1144037459110920232) (lf 129204227498147) (lf 129204227498147)) (node (lf 999917328870719638) (lf 1144042956669141046) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310388927) (lf 828759097586614280) (lf 140204310388927) (lf 140204310388927)) (lf 8855139800492854706200))) (node (node (node (lf 5436088337) (lf 8265105198911463276568) (lf 5436088337) (lf 5436088337)) (node (lf 483381) (lf 9371909854331165917228) (lf 483381) (lf 483381)) (node (lf 15772475619) (lf 1053962166686400576) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 936849887629803542) (lf 3408193) (lf 3408193))) (node (node (lf 101715631349897) (lf 837755296893321244) (lf 101715631349897) (lf 101715631349897)) (node (lf 127008023060679) (lf 1117002666804314164) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 9371900864724097204300) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457393) (lf 7674701308757696561188) (lf 3457393) (lf 3457393))) (node (node (lf 12013838499) (lf 1008908577555300392) (lf 12013838499) (lf 12013838499)) (node (lf 62127843418129) (lf 1035930175722176566) (lf 62127843418129) (lf 62127843418129)) (node (lf 811091) (lf 9150621011627589025888) (lf 811091) (lf 811091)) (node (lf 112155286831115) (lf 1071967774337515594) (lf 112155286831115) (lf 112155286831115))) (node (node (lf 97318390292645) (lf 94561624293420) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967253) (lf 7822320309438543102010) (lf 8120967253) (lf 8120967253)) (node (lf 3482023) (lf 7674737322161552801800) (lf 3482023) (lf 3482023)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 286725) (lf 8855211858086892765208) (lf 286725) (lf 286725)) (node (lf 96768634470540) (lf 954857684640104492) (lf 96768634470540) (lf 96768634470540)) (node (lf 8120967241) (lf 8265060181606887161914) (lf 8120967241) (lf 8120967241)) (node (lf 3260681) (lf 828743704692031500) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 9371909843336049639448) (lf 1812127763) (lf 1812127763)) (node (lf 532509) (lf 8486511174787770613804) (lf 532509) (lf 532509)) (node (lf 8634112179769926238370) (lf 1035951066443415616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211591) (lf 7674701301061115166742) (lf 3211591) (lf 3211591))) (node (node (lf 828750302635278472) (lf 963856087936139292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1646665) (lf 1026932871938015284) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 8855473095452583051340) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424627) (lf 8781695104366632828964) (lf 3424627) (lf 3424627))) (node (node (lf 12013887651) (lf 109955995140136) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078722576) (lf 112155286831158) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023635) (lf 9372026976508780085344) (lf 2023635) (lf 2023635)) (node (lf 123151745286155) (lf 1071978769453793374) (lf 123151745286155) (lf 123151745286155)))) (node (node (node (lf 2483134469) (lf 1116976278525083672) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605737) (lf 1053936877918666796) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287405265141786) (lf 9150666026733141884986) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227925) (lf 7453250294686092181516) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 9372062965723380514840) (lf 46732801187861) (lf 46732801187861)) (node (lf 17047216314) (lf 117653515976756) (lf 17047216314) (lf 17047216314)) (node (lf 61029808136231) (lf 1144042956669141056) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 7674755346455666966554) (lf 3375445) (lf 3375445))) (node (node (lf 18143888236557) (lf 94561624227880) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638077641) (lf 1008923970718318644) (lf 15638077641) (lf 15638077641)) (node (lf 130857656139978) (lf 8855446078252865290324) (lf 130857656139978) (lf 130857656139978)) (node (lf 3506559) (lf 8560145025396877279270) (lf 3506559) (lf 3506559))) (node (node (lf 1368103) (lf 1035937872303685672) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 1080973869248479286) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 5903624711100845686792) (lf 7986667575) (lf 7986667575)) (node (lf 1080980466318344203) (lf 8191291228506517274698) (lf 1080980466318344203) (lf 1080980466318344203)))) (node (node (node (lf 13423018121) (lf 1008889885857677336) (lf 13423018121) (lf 13423018121)) (node (lf 3959857203) (lf 1035922479140831276) (lf 3959857203) (lf 3959857203)) (node (lf 12913153249393756520478) (lf 1008918473160097856) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195173) (lf 828750302298767380) (lf 3195173) (lf 3195173))) (node (node (lf 84023517546408279781031942) (lf 7379472334386467536924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235342531) (lf 1026922976333217844) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 8412679177889687191624) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342687) (lf 936849888300892192) (lf 3342687) (lf 3342687))) (node (node (lf 4228128799) (lf 109955995041832) (lf 4228128799) (lf 4228128799)) (node (lf 15772377291) (lf 1053965465221333044) (lf 15772377291) (lf 15772377291)) (node (lf 140203773485287) (lf 8855419057754612645974) (lf 140203773485287) (lf 140203773485287)) (node (lf 3624304651) (lf 891813893100847152) (lf 3624304651) (lf 3624304651))) (node (node (lf 57727649128485) (lf 1080981565829988392) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839052823) (lf 1117012562409111606) (lf 5839052823) (lf 5839052823)) (node (lf 69826438225983) (lf 7674584199774221926408) (lf 69826438225983) (lf 69826438225983)) (lf 1144039658134208523))) (node (node (node (lf 253969) (lf 7896125281440327368728) (lf 253969) (lf 253969)) (node (lf 16644513944) (lf 7896161321232462676012) (lf 16644513944) (lf 16644513944)) (node (lf 15101321377) (lf 981902372551442496) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 828750302432985110) (lf 3178801) (lf 3178801))) (node (node (lf 1677893641) (lf 1053928081825628188) (lf 1677893641) (lf 1677893641)) (node (lf 125358554317000) (lf 136347495432244) (lf 125358554317000) (lf 125358554317000)) (node (lf 62129454227529) (lf 8855473093253559795784) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 828759099465662500) (lf 3391851) (lf 3391851))) (node (node (lf 123705863938201) (lf 119852807667752) (lf 123705863938201) (lf 123705863938201)) (node (lf 1663175) (lf 1117024657037197364) (lf 1663175) (lf 1663175)) (node (lf 132507192074417) (lf 9371954915616207143002) (lf 132507192074417) (lf 132507192074417)) (node (lf 131948911968267) (lf 999903583229689918) (lf 131948911968267) (lf 131948911968267))) (node (node (lf 128655344107691) (lf 1144039658134208552) (lf 128655344107691) (lf 128655344107691)) (node (lf 6510272597) (lf 918836583665762362) (lf 6510272597) (lf 6510272597)) (node (lf 2089185) (lf 8560081958509419560968) (lf 2089185) (lf 2089185)) (lf 963853888912687128)))) (node (node (node (node (lf 548875) (lf 837753097467363352) (lf 548875) (lf 548875)) (node (lf 3288719399) (lf 1026915279751774252) (lf 3288719399) (lf 3288719399)) (node (lf 12691900407449786155080) (lf 9371900854828492554298) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339044) (lf 1144037459110920256) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162443) (lf 828753601236353050) (lf 3162443) (lf 3162443))) (node (node (lf 85232590831888008332066826) (lf 1035913683047809052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047028807) (lf 1117004865827602484) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 8265105231896812109908) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424633) (lf 7305703377987562766374) (lf 3424633) (lf 3424633))) (node (node (lf 29140078370853) (lf 119852807749672) (lf 29140078370853) (lf 29140078370853)) (node (lf 16174948553) (lf 123151745286198) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 9150639028225121796196) (lf 1728691) (lf 1728691)) (node (lf 131948912050187) (lf 8560181067388035842110) (lf 131948912050187) (lf 131948912050187)))) (node (node (node (lf 581639) (lf 1008889885857595416) (lf 581639) (lf 581639)) (node (lf 62125695672337) (lf 7822257251347178405932) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244874) (lf 963880277192015936) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227927) (lf 936849886958714892) (lf 3227927) (lf 3227927))) (node (node (lf 86321931657363) (lf 837755296490520604) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362592289) (lf 126450682740788) (lf 4362592289) (lf 4362592289)) (node (lf 108203214782563847118569510) (lf 7896125307828606435400) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178841) (lf 6125057710773940551712) (lf 3178841) (lf 3178841))) (node (node (lf 1946329101) (lf 963864884028997672) (lf 1946329101) (lf 1946329101)) (node (lf 1044949476249747592) (lf 1080981565829988404) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 8855464092651374805076) (lf 1957999) (lf 1957999)) (node (lf 918820090991050763) (lf 8560226090190170095654) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 1368226) (lf 1026932871938015272) (lf 1368226) (lf 1368226)) (node (lf 14698569923) (lf 1008918473160097846) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 6124994647185017716744) (lf 17114783975) (lf 17114783975)) (lf 1053959967663112203))) (node (node (node (lf 614411) (lf 1080947480969347096) (lf 614411) (lf 614411)) (node (lf 102266595197074) (lf 1144008871808335916) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070935) (lf 1080976068271767616) (lf 14967070935) (lf 14967070935)) (node (lf 3211559) (lf 855785094202769428) (lf 3211559) (lf 3211559))) (node (node (lf 117657945956498) (lf 8486276978811053899804) (lf 117657945956498) (lf 117657945956498)) (node (lf 15369576643) (lf 1116994970222805044) (lf 15369576643) (lf 15369576643)) (node (lf 1908841) (lf 9371909869724328706120) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 119852807651368) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 1035953265466703924) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788374758) (lf 8634085150467459645526) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 116553870114827) (lf 1044936280431722544) (lf 116553870114827) (lf 116553870114827))) (node (node (lf 10920940888539839889416) (lf 1035947767908483112) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 122609976631447) (lf 1144037459110920246) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720444884026638398) (lf 828753600028393480) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 702645107438092312))) (node (node (node (lf 1140957193) (lf 7896161310237346398232) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 9150539918246993887276) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 1053959967663112256) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 828752501456273430) (lf 3506485) (lf 3506485))) (node (node (lf 101715094462613) (lf 85766202376220) (lf 101715094462613) (lf 101715094462613)) (node (lf 12027736542807803314182) (lf 963880277192015924) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139051561) (lf 9150639012831959007304) (lf 57731139051561) (lf 57731139051561)) (node (lf 3244399) (lf 8560081973902582349860) (lf 3244399) (lf 3244399))) (node (node (lf 123156108116120) (lf 136347495350312) (lf 123156108116120) (lf 123156108116120)) (node (lf 1958087) (lf 900822184887795766) (lf 1958087) (lf 1958087)) (node (lf 16175145137) (lf 9372026973210245202010) (lf 16175145137) (lf 16175145137)) (node (lf 981886979388424203) (lf 936857586492899398) (lf 981886979388424203) (lf 981886979388424203))) (node (node (lf 26941055131685) (lf 1144040757645852712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510272585) (lf 1008908577555349562) (lf 6510272585) (lf 6510272585)) (node (lf 139654621692128) (lf 936849886690279432) (lf 139654621692128) (lf 139654621692128)) (lf 1053925882802274328)))) (node (node (node (node (lf 1335443) (lf 954846689523826712) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1116987273641361452) (lf 7449468971) (lf 7449468971)) (node (lf 12691900407449651839000) (lf 8486484160886587736122) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3162383) (lf 8191048000041778364428) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 8855491092258906521644) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789605) (lf 1117018059967332416) (lf 15369789605) (lf 15369789605)) (node (lf 3440973) (lf 7674638252865355120666) (lf 3440973) (lf 3440973))) (node (node (lf 120409073885339) (lf 1144000075715313692) (lf 120409073885339) (lf 120409073885339)) (node (lf 5436416009) (lf 1008922871206674484) (lf 5436416009) (lf 5436416009)) (node (lf 61030076604459) (lf 8855401042256591503444) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 128649974513704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1080987069898653896) (lf 131948912050230) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8121147495) (lf 9150666050922397696102) (lf 8121147495) (lf 8121147495)) (node (lf 1008916274136809483) (lf 8560226103384309628990) (lf 1008916274136809483) (lf 1008916274136809483)))) (node (node (node (lf 79791760533807327459983364) (lf 7896044216647034552344) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91882494582086001678942224) (lf 9371783753541599313964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1826911) (lf 1035937872303685696) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395))) (node (node (lf 85772108734610) (lf 1008892084880736284) (lf 85772108734610) (lf 85772108734610)) (node (lf 5033746499) (lf 139646432886836) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 8265096218100487585864) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 7674593220167616217120) (lf 3359067) (lf 3359067))) (node (node (lf 88521223348365) (lf 1035922479140667432) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328511995280900106) (lf 1026940568519524404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 62129856897071) (lf 9150621005030519259220) (lf 62129856897071) (lf 62129856897071)) (node (lf 125351036780555) (lf 8781695105466144456742) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 15436406946) (lf 1026937269984591912) (lf 15436406946) (lf 15436406946)) (node (lf 186922681647124) (lf 1035944469373550646) (lf 186922681647124) (lf 186922681647124)) (node (lf 2039929) (lf 6125039683181291503624) (lf 2039929) (lf 2039929)) (lf 1026940568519524363))) (node (node (node (lf 81000834017446539126980612) (lf 7822320290746845429784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437260579116744491030) (lf 8043681230626878980140) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 981901273039798336) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 1071957876316946452) (lf 3408169) (lf 3408169))) (node (node (lf 18143619768341) (lf 900805692213329948) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295867593) (lf 116553870213172) (lf 14295867593) (lf 14295867593)) (node (lf 57731273498665) (lf 8634085142770878251080) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 8781587015776552484896) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 128649974415400) (lf 1318945) (lf 1318945)) (node (lf 14027432139) (lf 1144039658134208564) (lf 14027432139) (lf 14027432139)) (node (lf 62129856716849) (lf 8486529212276024311894) (lf 62129856716849) (lf 62129856716849)) (node (lf 126450682724363) (lf 8191210149419573297200) (lf 126450682724363) (lf 126450682724363))) (node (node (lf 90067113590792198824411146) (lf 1035951066443415592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135804653068439) (lf 1080990361923141686) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114718399) (lf 8191102041038283653128) (lf 17114718399) (lf 17114718399)) (lf 7895909108658213191704))) (node (node (node (lf 2214731785) (lf 9150539907251877609496) (lf 2214731785) (lf 2214731785)) (node (lf 104466155389082) (lf 8486466138791496826924) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 1008926169741606976) (lf 15772459235) (lf 15772459235)) (node (lf 3424567) (lf 855785094336987158) (lf 3424567) (lf 3424567))) (node (node (lf 88520954912905) (lf 1008892084880850972) (lf 88520954912905) (lf 88520954912905)) (node (lf 118210990497987) (lf 1035937872303685684) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500509225) (lf 9372062992111659581512) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375473) (lf 999900283352629284) (lf 3375473) (lf 3375473))) (node (node (lf 2886000675) (lf 954865381221548072) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395977) (lf 981886979388424246) (lf 53331750395977) (lf 53331750395977)) (node (lf 974947) (lf 9150612004428334268512) (lf 974947) (lf 974947)) (node (lf 1080966172666970123) (lf 936859785516154954) (lf 1080966172666970123) (lf 1080966172666970123))) (node (node (lf 24741897609229) (lf 1117024657037197352) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839069209) (lf 1080966172667019322) (lf 5839069209) (lf 5839069209)) (node (lf 3318163) (lf 7305766411889671651336) (lf 3318163) (lf 3318163)) (lf 774702703086764056)))) (node (node (node (node (lf 872488965) (lf 1026904284635496472) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 900814488306368556) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275530) (lf 8486529196882861523002) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 828752500785184780) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 9150611964845915668504) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216672815) (lf 4295409716) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029942616135) (lf 1117019159478976576) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 999900282681540634) (lf 3211601) (lf 3211601))) (node (node (lf 119859250954395) (lf 8486511165991677591580) (lf 119859250954395) (lf 119859250954395)) (node (lf 15638012103) (lf 1080980466318344244) (lf 15638012103) (lf 15638012103)) (node (lf 1630361895557480490) (lf 9150566961834990714964) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 125355869642914) (lf 954873077803057192) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107619411) (lf 1008916274136809526) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 9372063010803357253738) (lf 8523800663) (lf 8523800663)) (node (lf 1008918473160097803) (lf 8560226107782356140102) (lf 1008918473160097803) (lf 1008918473160097803)))) (node (node (node (lf 1245321) (lf 918817891968090136) (lf 1245321) (lf 1245321)) (node (lf 1966257) (lf 963864884029161516) (lf 1966257) (lf 1966257)) (node (lf 69825498701855) (lf 1144024264971190336) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 8560289126291302236172) (lf 3211553) (lf 3211553))) (node (node (lf 116558702772373) (lf 1144000075715117084) (lf 116558702772373) (lf 116558702772373)) (node (lf 1728707) (lf 954865381221548084) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 8855392028460266979400) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 8560081971703559094304) (lf 3490139) (lf 3490139))) (node (node (lf 86321998758028) (lf 1144008871808172072) (lf 86321998758028) (lf 86321998758028)) (node (lf 15772262603) (lf 1117012562409111604) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995246) (lf 9371999948313946046548) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 94562295316491) (lf 999900283755282474) (lf 94562295316491) (lf 94562295316491))) (node (node (lf 26940786663433) (lf 1144030862041055272) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839151175) (lf 1053959967663112246) (lf 5839151175) (lf 5839151175)) (node (lf 136905775456441) (lf 6125057697579801018376) (lf 136905775456441) (lf 136905775456441)) (lf 1053965465221333003))) (node (node (node (lf 11544002701) (lf 8633977029991542095896) (lf 11544002701) (lf 11544002701)) (node (lf 11437512784544503480342) (lf 7896125292435443646508) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510223393) (lf 1053958868151468096) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 8781695095570539806740) (lf 3195179) (lf 3195179))) (node (node (lf 2214797335) (lf 981870486713958428) (lf 2214797335) (lf 2214797335)) (node (lf 116561924391106) (lf 125351036977204) (lf 116561924391106) (lf 116561924391106)) (node (lf 66527500755017) (lf 8486529204579442917448) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408231) (lf 7674593222366639472676) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293657) (lf 102258474139688) (lf 53330676293657) (lf 53330676293657)) (node (lf 1712331) (lf 1144040757645852724) (lf 1712331) (lf 1712331)) (node (lf 1657386792661942320) (lf 9372062999808240975958) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 4295409675) (lf 8560289146082511536176) (lf 4295409675) (lf 4295409675))) (node (node (lf 129205167038635) (lf 1035953265466703912) (lf 129205167038635) (lf 129205167038635)) (node (lf 1108007568553951382) (lf 1117024657037197366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310257855) (lf 7010555456314998652936) (lf 140204310257855) (lf 140204310257855)) (lf 774702701744554008))) (node (node (node (lf 5436219409) (lf 8412679151501408124952) (lf 5436219409) (lf 5436219409)) (node (lf 483373) (lf 8412697176895033917484) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 1080983764853276736) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 999900282413105174) (lf 3473729) (lf 3473729))) (node (node (lf 6789122479188201341064) (lf 9150422815860589019164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14430036163) (lf 1144024264971190324) (lf 14430036163) (lf 14430036163)) (node (lf 136905372803303) (lf 9150548943038434689100) (lf 136905372803303) (lf 136905372803303)) (node (lf 3482023) (lf 8560145024297365651492) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 1026922976333217832) (lf 15235063971) (lf 15235063971)) (node (lf 62128917192777) (lf 1053944574500094006) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 9371981940512506298464) (lf 811059) (lf 811059)) (node (lf 116553870213131) (lf 999913478834339920) (lf 116553870213131) (lf 116553870213131))) (node (node (lf 97318390292621) (lf 837764092583641132) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510256153) (lf 8265042167208377647162) (lf 6510256153) (lf 6510256153)) (node (lf 3547567) (lf 8560181037701221892104) (lf 3547567) (lf 3547567)) (lf 8264916047727113371672))))))
set_option maxRecDepth 524288 in
private def p33031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117c1c050918112034a847c60f0c7d423602980a92117189c3085089862e117c01e902b02c5184e00f806f0c254216313860f2109421e07d8260a10b02a41448052a107006c0d0508188be058a83fcfdd034100560628631002941f615d82dea0f7006c1705079841e12842aa8fe39fc606b280ec617203941de7f6819ca0bf01e418b905ea08b035401f501988de3f1a192c32500853ebe15d831f05c537fe35b841e9bfb12640d0495f85760b8238fc35b00c51c6e15d82e28c27014c30981d88e330b0415f85908e2f053c30b47118b82098a384c5d705511c1e07b803e8c37012430d4703805a257a2f8c20f0be1075e02681d68dff012482246f5899e37f2379cfb11f5d1bc60a29018835705140d5464f8426193a375c3171bfd00e60148038806b00a401a403b805200ea01bc029006d00f6014803c821b012c08640578092015a02dc04900b5076602681d8821f012c087411180960442177c02f05dd014e0248052866f013c19b42ed805e0bb2179c02f05e50bc601782f0835b00b40d640c78056031a062c02b01890cd602783348673013c19c40558092015202cc04900b11b861bd83508dab1c4438346cf8e221b8233bc7110ced1ac638886d48d2b1c6c34a468f8e121ac2324c7090c91189e38486268c2f1c5c30b46838e2e1a3a340c6830d0119c634186708cb71a0c32d46cd8d9e1b3235fc6cf0d7d1ab636786ac8d371b3c34d46e58dfe1baa371c6ff0dc51a6637f86988daf1bfc36b45838e3e160a36ec71f0dc91b1e38f86dc8cf719ec37a46c58cf61b1a35ac67b0d691a9633d86a48d871b14379464b8d8a192a359c6f10d85191e37886b28c871bc432145f58e32191a2c1c7030b0500562fa8014a01f00b48075021810e00ac810507581e6032a839c0eb203541c60748162a0df120c00e506d81aa098273dcf1904aa39ea538c43d14e118de38b8636a0d7064c7e3506980360b92833c2fd07c141961b684cca0c709fc47e461d89b63fca036c61d00d9186e30d8056a0c303b401f505f8aae0e0a82ec6850c01416e8148120a0b30d9c266500f8426403a82bc6870d231c64348502780da409c06249f193d627c429d89f8a0ab40ac0b2400784aa001a829c6050cc117c603c84a30be117de2fb806ca03300a406e80c4a023181435045f183960c4c01485f08c2f185c036495fa02206b2382c71b0e0a160a329c29312bd15c62b8823e8c670d6c03041ab81ba01dc0df820f000d030e22e83868023154411f40078052030c3628653035600440039018818700a4304863301854146317863aa09f0684826c17b040d1a3633d868c8c37186c036504b840241260bd819c8c3318640365045805201bc8225047855e0582822c053006e09b6302861083af09b40eb5043873e10e42105041809a075a81fc1cd0cb21c4a81ecacb04f62b8a81dc27d05062fd2331c6a50cf61852309c6630d8a184a81cc203047140de101805e8bf317e435246598dfe196281ac5950b7140ce39086b98e361ae2387c7110e1d187e30f806c8d531c6c35450318b3e10f42e6500989a63f1a38ec71f0e3a402280fc0f1007d197e0ec806d203e197a32ec7170cb919463848650a0571904302c7090c09183e38c860ea04b3ef43685015891a1a262c190150da1193e026802d02ee40ac0ec864f0c431c6432f461b8c2e1c5c30645f980da17e431045f38c3601b22f8c06d0c2e186c2f885f30c021a248128038a05f01b4177861b205b1c24344502b82ee06b2814c01703d5030e01a8005018518be384862ea04f18bc384861aa04b0024177462b8e2e18aa806c03500da403430050238d0a18f2810c14b0185193638b864c8c731c6431c46858e2e1a1280fc7190c31407631e81628bef17dc30f501b8112032a80cc0c3006a18ac38b8600a02f18fc312c7190c49405638f87028bef06ac2fb8652a0271c84373c71b0dcd4046329806d0bee187a807c1770355199e0488120846b08d40368667201b1c5c30b500b82f206ba37ec7250aba17f62fe86fc9f7f006c0ce46798b2a3efa2ffc5ff0cf1060e0c181850b2140262ca85cc8cd71c6c33550079fba0072802c231151d067e0bd819ea00716842e646738e3e19ca800c0b502753ffe1d08ffd816a0eea7fdc283141d3fe612281a904b11c1e38385828d571c443554ff78132025c2c846b78e3e1ada2fdc6b70e3e1c2a12dc5fb0cee096a7fac27504ee092c0f24ff38b92156c7f8c71d0e3e1bda7f7c01905bd3fb60be817b04f13fae13c8fe982f607926fecdff1c060c3c6fe4fe7802e06827f2c5ed0a253f8e11b864d0e2e199a6ffc315061237fa020c0f700810006004800500020c241e382ed018a1a2c318c6f10c613f8625884bb0b213f7e1eb80d29fbb05f40bf859087bb0d9c1ee4fdb8b56170a7ecc01901793f5e21d84609fab03f401f46c18e2e1b027e9c0eb011202e27e8c32b00850f8e1f1858707b93f3e1b083dc9f9b0ca40214fcb865201027e4c3330a393f1e2dc848d1f8b1c34369c71b0da53f0e19984249f83023c04c813a9f7f16e42e5870b1f7b1c7c38e4fbb813204727dcc58b0b0e06bc2644fb79f6e349c1f58d509f6f0fc41fe8d169f6b0e941d3801c836f06040db4fb388720e7c20f4fb19f620fc41fa8c329f6330bc2038c689f5f31cc64683ef1879340e1bc837f1a05) (ReplayFast.packedGroup 6 0x477e27391de99d73394675853119e1339629a853319c946968d284d909e6269a8d2c9ab09ba33a237ad1a50de9380e13c81fd1fd51bae8d286eb1c05469618891a4a3bf13d427889e484db007c13651dd892645642ae4429813210a24fdc1dd041100ce453803313f5476e1d18430a3b3164438c91d7890200728eac18103c909b6037826d006946de04c842d02413b7676e81bf236d474e04880caa3a3120c1a08526a12f425c0b651cf898616cc06951cd83be08128e5c5350b961c8c33b86cf04b215fc255510188de440c29a9100a39307fc02f51c78656011a8bfc59708de45fc2dc51a3a34616e232ac4a70ca919263088649033147160998060a387150426351c1885604728dfc1ff047546f604183c7018946ee7c38f790a2e3cfa8dcc1530796031211bc285046d05861418160a36f06ec77451b5825601c402a41ab84aa06aa8d9c1fb00ad1b1622386c50c6917e62fc8384895314d425451b18a6a0a5c89851af8b1e16241f251ad86220c5c7b7471d8e3a40d28d5cdeb061237ba8d4c0df028a05928d3c1bb1de9469618b831b1f3d468e2c1870aa3431a2c81686310be6002c062519588ea126a6ecc58b0b0a0f82265d1951bb1001e10c8006898f132c2c284c6a33f10bc08e519d8b2a17228cdc3430a4d0cd615b8334a26b052c89a508ba11602aa85cc2971ecd3e96237848a9e1f42e402a4e6b878e39aa76ecedd038a3c3a79ac0df1b65038e79a80dd01c6390a79ace4701b2399a796cfa51e663cb424f8f349f4b46647d184a11f49466625184a71f59465e7b884a71f0d46560dc8de6a327045c09d4edf83fa08e276ac1c31da9371e76f81c31b8d46460df81bb1dcd463e0dd8e02a31b11d4264518b837e3d1a8c4c6070d160c341768009006d1c0e2c5858f031519960b98655843606b2327c54908fa130a214c4290241060e0c181ae8c3f0af400e461981d603321e8c09507a2034a117c13521e908a601784a7009e145c0bb82290e0606b43278655045e19ec29f42298452076433286210cf61864119853e845308ac114861f0a7d461e1418acca30b0a0c5595183827a05040458120a3031b9435e517f8e1a45f6369848aa2f70e9417051798afe094a8bbc471091545d6275848a8af310ec8b8857d0af245ce28c90130b9145c621d910f22c945be2be8490a2db1a6c36c516b867e0d728b4c53322cf11c48778518a2cb10ec20f51638a6211cc28c516180ba081a8afc2cf0039457610f855ca2b73c2478c85171e41456635886faa2af06a478f4e2583f638928aac3790ab5454e1278590a2a33ef42e5514f86663eca722c52f0b95381e7238e45024e381a7e3c4ed1f8d419e36b866c8d8716cc833461f8d86187a8a6c29d0cf1452e238848ca29313cc2dc5147866614628a2c4e90919450e199841ea2830ccc28f513f874610d289ec01f0069096e12d87228bff17fc38a513b8876108289cc6d50e45061e0c381890b2144de0bc81b0a26b021c813513383fe018a898c59d0b95078e0fe817b03c544be71880251ca91c7638e870aa25b0e74210512b89ca124c7e2cfc50b7144a61d490d0a24f11c424851258aba448e2fe8712a2430adc18890b1a1620bb285bd033084115ee2f5816c84bf0c3485b82f084af095c2bd825ea23f007c1a78054a23b19ec332410d8296021c086426d84da014a88dc0970241409e0159026a0a3052c08690510189446624f82eea22f0244069511584de0a8a889c51b22230a3c0ea8272a21f1afc39386bd0dca14cc28c85770b91442e02e8140a2134424885895b09d22d52885c4f309ca254a884cb6712b213b45a95107a216442413e827b220d4426884910b04f609f42d68ad90b0e0eec1f38ad6a21b0184103510ba21216b42c3910b05062b042f58ac507760f9c55f510ba21244342d68beb0b0e0eec1f38be8a21316b4884910b05160a0c47e8beb016a2fa41f3910d8bd62fba885d1090b5a2b0455c828711a602d455f83e70bd62b12884c27d050209ec2d688d515b202d456b83e7220f17ac56e510583523c52881c46f0919440625590ff8d8e1b4287ec6d3091940562379014a1f71b3439350f985062fca87bc3a9086143d6045811aa1e714cc2e550f1899e43be24590ed8d621ba2875c5fd0ac543a61ac90e7857a0b7a872c3a30775109e2208426a1c714bc2e450d3a1a61472870c4370b91437e372851ea1bb0afc16f50db87420eea86cc1df04f11476299851ca1af11dc29350d5868610ba869c6dd0d25434608b8430a19f11ec00e50cd8876108a865c47b08f20072864c3a3085d1e2e0ef85288eaf1e2c1418756a18f11dc24d50c583be09ca861c6990d794306027804906a542fe027804d21790d4e1bd8352a17b11c428f50bb873a1092752c5b10bc13996732814b217539967328e6302a63a92732c151029a055473250bb829e053474450b98c1e1a1a85bd05d007142d6315860ca16711f429350b1a0ba00da71bce3d094e38da857c44f215b0ea4217508f80a6423c0b150ab81de032a854c3a9089210ba853c1090195429604581310235047e08d811f013210ba2fbc04b005a08640a685f6a14712148374487890e1642162c2c7058a164273dce7b1ec542862b9823ea13f1b5435d841ea13b0e7420f509b84da015284cc08901de02da84bc5ed047d4256232816aa127)) (q (ReplayFast.packedGroup 6 0x1bb436a86bf048642ec08592ff855209d297ec3fd1699437e5aa8b6b21be2d2a97dc5e9167e0ff459a52e7a5ce2c7297cc40115f54bde16c840115f14bd6976892325794bce02e85ed25e30b4c00e8113027e04f4057816ca5df179c976d28316394bae940843b25d31afc39385c8a5cf17a42f6928286770cec90052e586ea156a971c5b307b5468e2398597234548f6239859d24791b661db86ad0db14b868c08424a5bf16bc26652dd83d624760c4817b09350cee48e833b25ba4892954cb1525522c7296ed2d925ba0a2c141840105b2240296ed2d905b2100491752db91ca0a1c57052d9a5864ae291fd23f0e454b5e064801c99b30ff42008cd8a557162c2c283daa48f167429d852125561b941479246a5570e74239859d0a421ba437686d50d7e090c95590baa5ab0e7494086bb0d560eda969c09102394b3e14b8ab0a5930ff456e529d8b5e49ae0d784cca41f03041f1433b923a0cec19e81d50662483c950929b24d64b0c1458283252e4a7448652c385160a0c48a526ba44a490428e85330dd21b9437387250df24ae42ca85cb051e49ac14382ad11c64afe272855ca4d72b7c56d926b08e20e7408592c8a57323ac1438ae6a5374a6c92652b78e1a16e2954d2b716454a76272851d0b2a47be8f786e8a5232cdc2bc8b56a4a32cfc2bc8b6aa1bf437c940520f8bce494491a922519a3334414383fd15cd33461fe88ea923b0cec19e836703aa0cc42f1836b0bd6247449182d9241e4b449489225124648dc94e8cd125021af4372852107f6339a668c3fb19a14a4695c92c3259e4a4495492bea5a34a5c920520f86ce248c2f585e30662483c95e52ab821609d2491c4fb08ea4a8a48ec5eb0bc6075419892a1255648dc9129297253a24741458922a59f2bcc5a284db16914b361418c5ea597042c14792c98daa090c13a52c78dce4b1637c855aa5874a2c5788af3168a2d2423985210dd21b9c36786f909520c242ad4af1a5164afc28e85790dce2bc437c92c186fe156a95fcb3d25662d6a95ecb4716c22d9458e8b3b16b210ec94090332577167429a85c8a5732c5495bcb1f0af22c5a95ac47122894ace94091810a412476238851f05161bb4943891c9a7747f42ae81b9095534ce6998d3aa55f133c957821f04164ac60c68492a55f133c2b1855d06fe14d457c850316b14ab62d683daa53f4a7c955d2352482493494892a98af24a9e1438adaa54b0f9c59652a38b56130a950d20f24414a7e91b929725364a762bc929985164a6294dc28b0506244a72bce570aae394a699c5351a654a661418908a52f0a2c1418916a52b25642bc894ea52714cc29d8ce6a523237c2bc88e8a51f14cc29d8d7aa51b14cc29d8d34a42b0ffc90a528b8a6614ec5ad528987e2101c65a52878d7e4a061ce9164a4df2b6c56b8add15ce2ba41ce91650b2a49ba921c01d049a48ae1d6859086770dac19d838d0bca17b491581fd0bd20d9c37a9243241e4a1c16c856f0936162c2c2828305524a02943c283051649f448a8917116211c42ca906aa48717a4921528587d62c9a921c2a9244a093413a809107c6490a941cb4707fa2d8a37ac1db00391bae37a86eaa457076c9155281849a09d404883e50de549fe2038aeca4570d6491581a1041549f6145890ca4f70a2c47752799f7a47ea922d245246e0a0c145891524ef0fc44835275850e2382939c47120d713b48355271a17649be2fd85b8a4db1adc85d526b95b62b7c85d90df88e2437c35e526985062fe28f3d1e7020d499e1318106a4c7498c932c27d05062fa2931cabf24c309ec56b525f95d2497613d8ad0a47b48f4290525b8a6234e2290c4730a76148292cc599166533966728ceca4af3ef491d52558a061312929c3fb07ce3322928d225249f0a2c141891507fa242a926c8e9050e2b92925c51d0a66492637292478e4a172a922d2252487490c143920b11c1490e56e83e715b14906476828715d148fe3879034a47b1b54374523b8a6a44c291cd235246f0a2c141890aa46b23841438adc8fb3028c05387d8a1db43b4246523387f60ff467052318b2a44aa917c8d7050e2b4a916c56f093548ae10584990ae948a627891a4a40323f4900522795be0a1c4715225a4460a2c1418904a447236c1438ad6a443239c1438ae29a2b0fbc68a521f87f60f9c577521d87ba1bca90dc18103d5486604580bca42f0fec1fe83e7199948561fd83e710b1484e2ce81a9239548465ad853b16d123f6141828b04fa23f2907c28305162442906c5950b362ada900d2092401482e1fe83e716614826143827b11a5481e13d8942a40b13b44a2520387f60ff457e520191aa0a0455c51ff95a609ec55d4229841a08a2847c071211d422603d9088a2031344880517f89a645fa254c59d0951462603d9188a2af13848ab507180ee41c212fc07b04bd41e60e09078a367009c8d945798a6615e2828c08720a1109e1cf842683af08540eb40c380fa030a37fc01f0dfd46d601291b4a3fb134488151fb852e400a8fcc117086547de08b91f58862163c13c51f3850647c613e876a8e7f0a0c144873e8f5f013c3d78fb30f7147be38785b8a3db045c8ed51eb85121d128a2c19322891c0634d8700a3d3180401b51e781a2424408451e58b620ea422883daa3c7114487b51e184fa09ec40840e381c636cc07180df1b71) (ReplayFast.packedGroup 6 0x17ee2fd84249aeb0d5c2354c278776022c30f4c1b8dd62bc657891fe98031ba4358917695e30a0c44ec27d17c90cee19e83670676017444e8d752052048409f813d0176059c07583e315e2499419892a9162e2c4c2f183f116412bc602e9029024204fc09e80bb02ce2bc481e903b180216dc2f74c0180ba40a4090813f013a0dac1b381d506624a5496e92e7250e0e748b8839d1802091c91e92d51b0a248c6bd4c01984e306c28483fb18014a56995839d25ce49a48b8d17125f549a6141925f84fa2fda81ec5e7260a178c7d9c27d24d12bc60ea833115e2179c94a903d1f664c04984925f0a3a4c3294acaf10bd64aca928c5eb16c52bc657892c907fa09ec562521b84f62b22578c36b06ce0754198921b25ba133c98892f524a2248c284929515e24c6294acb69169a2d7c57f895d0a62458c9819322a4370dac90d836703aa0cc498892bd26121bb435f925f252a4a0498ccac525db09ec56e52bd96762d949768b4716a24af494085ab098e1aec26684cf0d6211b424553118bc64ace567827b15cd35d644e9263067a0cec44e85ed1aea4acc982c3fd25f70a0c978c27d17dd4b9e1418bfaa56735d414185e9253b09f45fc4bfb84fa2fea943c28321bf09f45f64d758bda35d42f281d50662437c7d992c924be0ff49438b4325ba141c2008af2a1bf17b46ba85e503aa0cc47d990df24be4a1c94e92dd0bd213e45a592b316b94a1e85e827b0dda4a1c562529d8bd22d5286fc5e915cd3ece561827b15b535d66ba931f1f65416e1fe8c889f670a0c2f48ca49aeb01742f492ed16c6416c97d4bd3802e048244ec33b067a075419890df17a63ecc978889d253a4b9c6ba828318ca1474374870f206a13c416c8c2ca5df126410552e79aea0a0c62d930518c94a7644e92f11f66437c0ea83310bce4b9c6ba828318b64bbc5c44d758506318244ed2f11f66437c0ea8331253a227497393191aea4c04988851d080a0a0c4295311880a0b6420088609aeb0a0c2028844913b0cc49889301217a227428e932e913b0cc485e8d75080a4c6444e5311a62a0a0c641930518f14a769788fb321be076c1b381d506620dac2f392e726224c0485e8d7522c6147c23683fd253a35ca98bc28318f14c561418c7e9aeb0ff46ba52f19f66437c19892f1262a0a0c6308c6318ae31942f5857918b14c5697890df0bc64c52978cfb321be0754198931725ce4bc42f392f726024c4c28e9324a62f3ecc86f81d506624ca49959301262e147414190bd19294cbe1418c98a65b0a0c655532b850631fc63c8c8308e2147437486b1228a263a994c1d50662178c97b93010a3e11c4993c283192d4c961418ca8a6470dfc27a855aa64309141294fb3a1be4b3486f8fb307fa4c7420293190506213298fc3fd26394c660b3835f08d54b9e0ed92e6a5e3076c9784fb3a1be3ecc94892cd06d60d9c1989319263a17ac5ed531d8506322298cd24708764a0435f87270506328c65292bb193616ac1fd83e7187231bc28192ad2617162c26152478506329a7d9c5e317b70a0c6524bd3867a0cec86f81db06ce075419892f30bca2f6c9858bd32632491c7d9931b8506316a7d9c05d03aa11c428f82830dda1b9435f87251f6617b462c4fb3887645948668fb3233a0e640858c550a7604fc09e8c5d0b6641cc1f2524786d60d9c1989301248e0ff485e91cf8bda35cc1f584011a96334c2d983db07c614042c583ad239d4c6698c828318c94c661989301262f0a0c28f847119312f4e2f4931317a64c561418c6297a70cc498090bd0bd20cc45e985ed1aed2f4e64b843b25021afc39391fb17a54c4e1418caca6174c2c989828318ad4c4e2f6931185060ff463b530b8bd24bde1418c8097b70cf419d85e503b6437c97b92cd06ce17b45ed5307821642ea5edcbdb07fa0fac2028d4f11260f8c15e92d697b70e742f483311b02367c21d91650d7e329439391fb17b54bde86f9291850631f286fc1db03aa0cc486f92f325224bc497b930726162c7c591851d0a661b9456b8725255e2a92985c33126024c2c986851d05b24c3e2008afea61b0b6497c530b96ce14745b5525196ce49445a55307967a2d0428e85330dca1c9456d92af15514bde58e92f716c54bc62f592e780ba4bc2948c1db21be01742f392f0a4e30ff45a250df83aa0cc486f92e724e24a44983930926022c6458f8b23260a2c82984c51f08e22d5c28e8b52a60f2cdc59f8b3d16824c162729168a6071b7437b5291866217ac95492952602147c2388b4325222d4a980c39d00ba0cc49805295966e2cf45a08b3522d213a494a52af8b420a5c2e5527180ba0cc45a88b3b163a2d845b292af16c64bb42ca84e525f6042c93852fb827a059c2028822a55f2cec58e839d16ca2d841988ae30bd62d1c21d91650d761af435885fd255e255c2748231047e3d7a973d0df03aa0cc42f192e725f6179c9818b19163e2c849778aa4a6074c0c98283fd16854c16238851f0dd21c3c1fe8b49155613942cd85b8a6070e7402e8b5508e2147c980c6e90dda1aac35f90bb021604fc04e83b6a5f72cdc59f8b3d15524bbe23884e50b3647bc28f52e78bc64bba86fc1d50662179497390df16322c5459184710a3e2b5c372872525f617b458b52fb887647ec55250df8bda17a419892fb073a437c97e859507fa2d0c238851f0dd2))) (q (q (ReplayFast.packedGroup 6 0x35d40c4833b1182473c42e939309124d7a9c9c2dd244d23060c48d7511814d769ae8a0e83cb079413c48c1a39e23029c0c193126d473e2f285ed0676473c1a5801b051606249c98d7527014e4e19d91cf0696006c14581891aea4e4a9cecf1b037e37ba9c9c36b06ce0cc4141890b121a245c484933d08764dbc48751cf8bca4e4c244818905164e048e7805d10ba08249c881a0a39f0a0c8e782d708e241ac7e2939b89d6261a8e7c595239d4e662039397851228e29cac289148d4e0623882832702245a9c9c5ed03120a0c16e8c8505ae101c61a539184964e3e1548272a6bf0d641048fe726bd4e362c68272a7170fd46a5524183222572476c2bd05c10cee0c491ed25b249040c491ed067623b446a9281031247b49808331271617944878917266e1ba438782db206a137c48048ed850606248f688c1031247b498083312716179447288ed20260a5c468433b851606241d191ed260210c42f6836724820cc41438add11821794574938b15c24dbc809843d051e2b641ed8589067609ca9c5d3050336187a9c4c5b30b214e160c789d4a48349040c491ed250249040c491ed11814e062ca9380a48306248f69241258649040c491ed0506179494b859524fa11c41459381a0d622c29bac35f26970dac2ba5241831247b495c818923da17949208367074610c4198934b15be4dd419d82a904e616242c6824b06d649aa9bad1ef15c14d2e1b385e50662489c238828723de23444729375055209cc2c4858d04964d2c935537587460cee0ed8c2683130cec0c492cda59a2c72809c53b266e404c89841898bd2179419d8189270217b49ba8c5718ca316421d836706620dac99e936f18b94dd61419374a3df165426991ef266d4e0619d937527020a0c6328c630b2a4e129c3c40718594e1619d9383931613b47e2530ba6160f6a7e2cfc522ed4e0619d931b26eb17b42f2833b162e062419d8b15164610ec5918ad7154a0aa414b82631ecd4dbe99b901324dd0cee2f2833aa63f06a472552e7a502230294ac195032624a2941c2c907b5230698f88c0a5030a0c14592e6919b0a2c4664d61850629025edcae1050a284219dc5e90bda0cec941931d25060ff45ed433b8bd217b419d452185064e0219dc1891ac20cec1b3836b267a4dac19892810a424bdc94a93708a430cc494083fd26de0a242ca8a870a421c3481a84e112651486239839d0d721b9c38290bb26c61482940d37325e64a0421d83fd0d7e2d74393926ea5e74dd456e5295a50210ec35f872724de0a0c64f526f8a7616742e4433b9ac206249b4929525e60cec02e819b041135866b0818924dd4e061448a4ca6ff0a24521526f866249bc141828926fb290c1fe8a4ca6f70a0c9bcc289148149be9bc8adf24de48145735379a6ea0ff49bbc285142d4dd61428a0ca6e72b6c9b6c28514154dae7e392fd8506473e1448a4e9f8f28641428ae89ac3062497e936b26d235849b8818906624a5419d805d0412063499392f726da4a026b0c3fd0b2a06241b3929506760174104818d06d6358423882831f8e26426b0cd61239e27541ce853b09c219e48d1828f048609ca9b8c28319194dbe1418c76a6d74bf40c4833126d24a5419d936b00ba2d5459f8b4b04124a040c6936d8d761ac4893536b8b2a4a5419d805d041206341fe8b4312a211c47e35369857a0d2a97ed2fd26260ff49b3c283191d4bf697e8b6aa6c707549b153658b5a16429b1c10b26c3090c13c535f823a0aa413b535d850a2b7a9adc193127d4d661428ad4a6af10f42e45355851a238a9a9c35f26a308e42ba500988de165c804534f848a16942c1534d8b2e2aba9a5c52f0a32404c9574189867a06229a4ca4d268f0a2457353458506238a998c28326614d0e1448a44a683284c1428ae2a65316cc17e83daa5cf0a24462516d86aa45b424846f58b2e4b9a0c4c6f5031247dc99488c105120a0c462533f8a5e4aba460c8c1050a235299ec4f9260a4cee80584c6a6730fac1fe8d4aa66f11cc29d8518a63f0a1c98f5335822e0aa47fa533385064c461448a3c83131bd49888189068a0b92466c28911994cc61448a48a657059c05d53298dea4c96143828b263f0a345005311802e07920c4c2bd003a06240bd930d8936141c16f48e185062382927c28b15b933462cc8c748deb17a466886f52449334666885ed0dea493a984c283121d4c1623a84f909354c0e46c828715a9334637a85ed19a14c061d8811908614bd6028820aa5cf134c2dc52d58b66130a967d2cf16c94b2627688aaa57b2d442768956a3eb163c13a46f5822e10c48fa83b105921bd294ac33b252a09e4954c24b049a187a94fc1a104094a5619d833d023a0934139923d8bca0aa2668ccd1246948be973875ca43b41cc1f151ff8b6216428b8c4f709be277a81ec5b30999306e0218c1a90bb076c42e8d759f6a0eec15e80b30039217616e81db1aea21726bdc441083d21760ed885d1f6a0b5c1dd82bd003a02246bd8283243935ee96c9235080e48ba6bbc4e509d62bea42ec1db067a3ed442e92a10662178c94f4d759f6a0eec6ba82bd003a02c40b4485d83b607542f492a106ce0cc416b83bb06ae0af400e80b1008e217485e86e90d6245dc89384cf0dd648bc44fc2830326261a42ec89f10ba334c206888e90bb101c205885c913f35dc6708409113d) (ReplayFast.packedGroup 6 0xa0c9b9542ba6222b5a7fdc2851ff54d661419358a8371adc36853bf94fe0a1463c533586f20d4265ad3bf196a0fcc42b51ef8796097a662d41b198a0fb442d4923a3de248c2f1933499831024660467f8bfa19faa0bc33122c5248ea0b8922a853100c5795427845a08ac4c55323875647fa491c92326464d02491c92326464dcaa12c22d0456263a9d6c55d0df24eb437b492392464c8c979492392460b648f793231f8e508e2f493b4a84308ac2ae541f8a663d0aa0ec4f31e854c1e1989306a75b1b9c7de92bc92474c8c49193aca8370fa4201887ca77f0fbc204886ea75b4bcc9d683fb277d50661428a02a82f178c8f75323a3de178c9914931846224c2991d3351ad647bc144828325fa4cc4520932314760ccc2bc94158bd2292a991ca41087617a4525853305a60b649cf8a3922264c8c494541386f6157aa08c533255d503e7df82dea81b0da421a540b8666458a9ecc01727b1502636386f6a80f14c46bf5405a7fe290c1188932a7ff08b49ff540382f213229ffc22b1321444e37c86f70dce3ef42e485cf0aee444a999c5330b4217228f7d33327fe47baa00c47527f54ffe999892325e60ff49d64fc79f8e3e8c9ac53f98b664fe29fec2fd065d4fee17e92d4a6c307549b053f985fa13229fbd0c306a14cce9998520a7eb0e747e153f386f64fc6299855aa7b7006c16f5333a7b64cca89dc39d22754cce4919332a7df114489453e3a7c621da9f6c3fd0802101442d53eb8a4247ba9f4d33327594f9e2cd8597176d4f961b383daa7c70ffc2018cdaa7c334ac2038cc2a7bf092c13951cb8b42472a9eecbcd07f62ea29edc3fd1ad54e1e9c38c58a7b302ec9ae53cb8b2e2d7a9d6ca07274b0a1456b527f85063282901d20315fa2d2c1fd8b20a4074e94901927ea74b2bcc2008b16a2af2e3c4c89157190d4a265da8401173d21de44b886307f621da90bd3ad242e4a249d253b9a73e09ca9d6d3cb27724eb29e5cd0f1a520fd465b53b987d6100466253ad99b60fa46a953a59a320fbc6604a518b2a166c2cb8bd892474f2c16a8923074216b49d24923a796178c16e82db279617a41cb92b914a211549dc892327762bac7d380b5279e0eec0858399275a1b2c230815727af018c0a053d587ea2bca9e9c40710252bae1bd837f15d54f2e52882db27963ffc97993bf080e102441353d1881a2bca9e7c0b5279b018c09f53cb94a20b6c97993c9a792101c1f78b30a7932bf49e3c3f115dd4f168b18aaea7870a144fe5359a6b228129e0c59b0b322a9a9dfca03050a2b4a9deca09050a2b62867c4f109b62d727d3cfa710260fcc5774fa788120fbc40c4923a776433c7d3836712453e9e5868b3d16c22bec1998fa6a7774eec5a084391665433e5978b0d167a2d845b48b5b0872433a9ddc43d08762c929dccb35164e2c145a38b4d169236061998d80a76f25141428924a76b28541428ae4a767102c1f88818a7634ec427884f3128d4ec64ac84f715f54ebe27984e116b54eb635c93ad050a2b8c56a8fc315b54eb65098a051f86282a528ca510bc60b5452893ad074216c49d2d24727494eb614182db0de54eae9cf8274a753102c1f8840710b14e9e1d091fea74b4e7c00e93a3822607929d0d3a107f2103466253a190b60fd443e4ecfa7423e5422f8ecea743116c22c8ecca73f092c126801ca73311ec0c55393972e2e548b18b92a6bf0d9c42e535d82da04ea98ec96f17be08c45cc52c38b32166c5de50178156405c0b14a5194a24ae61d18117086a0da48f65247849611ec2c84fa3866615e2528ca5125f929961f8840b080e21947ff8cce94a335ac95c9331248e4dec16d82dd05060a245258579066629945288fa307de297a676c37b06ee33b295cc2db257235aa95ec4730a76444c89852b985064e6242fc40b080e4ae47ff885ea52313ec2e152478bd214827d3c3771f4d466621e8c66a19f0ccc9b74fa385aa0e8486d80b3219e16b400e824b0b213d0e89290349c7f14d426c855a9b1f13241b784c49b030e7c220910f083d35ee22085c89ad70a241418a4292470dac4914cef873e35ea4f9c5af23b1184e17584a886770e8495641898bda184c9af834b00360cec0c48d752541217606583e48c274d7c19d8189272627cc59d8ae3168e0a14509885d0bca2d9421d92a103120cec50985e916c6048c02e9161041215ac2b782d71aea4af4021817102f238fc7998f431c0a3eb410d861293e717949ae833b248e4e7c02e818926be4e4c19d85e906ce4a446b58d811b1e10ec42e8209040e15ac2b782d71aea27cc677817909de131c7998fa323323652948d39f03124d7c19d83310b2a35d412581db04f209cc085828f263a4a4421d92c2a73f0cec998539385ba06229afc18923da4d7619d92a0a5730fc42038cc8867717a419d51cf852e40c2460c195032624ca19dc5ed06764da42f288c10676473c59f8b4b03120d9c1988b6b08764d7442e92b900ba4584104856b0ade35d40bc936f098e2d729aec8c1239e47be9bb8ae6a39f17948e791ef031235d40ed9390a587173481990cca3df230429051d5978e320414b8d70a39f230496150f1888210ec6a948c186764da42f288c1049643c40ed938ea1e323041b58189239e0d9c19891d51f8e47bc8788bdaa3ab0b749ae50f1a72211c40ea91d5217a43c426348c18312)) (q (ReplayFast.packedGroup 6 0x51ee29984e51e8651e61568678a8ef0db4197547587f221d2a39cc5507f22102a38cd41114a0fb46ad546f98e60fb442853b589ca0a5c33c41f1a5824dac0f88289276951b640b840d15d92956276893a8ff3295420084050ff12956529840d0ff51ff6a368a55081a1ff2a36c3f507f21fe2a35d46b07d610143fe546b94ce0fe43fd546985122062a33cc2d07ea3152a32c5b30989347e68f8d4907da222aa31c0cb07c1518601f832ea72f0a0c9cb545f8b2a16646ae545b8b2a166c5f0545989a613945ad5457822e10d2a2ac1fb04d917e62ab85f8a89b0aec182544796ce139c57e4eb188e21462737cdc31cde3b6c7738ef103563ac2a1ec4eb09da13944d4543585062ac2a19c5ed03c950b62cd8fc4a80f517ca2353bd89da26629d1cc6505062c8a9afc44922514b1636992c4a6b74cc49f553478b3e16845e053418c1e0162998c5eb03c942de2cf8441073e42dc2e452f3873a0e7c68c52c18bce07928c0d1811f85475e14b92409a230fc468841e5a87a28ec0f2933103ca4d02402c36926bd07968eb81e5100a4b049798289280e11c42cd906b050624a2979c24d04963ffc203840b10260b3400e51d987fa281a8ebc1e523ae4e940f251d785120a0c1f88a3ea22714648c0842294f314cc1bf84e71fe529ae23f91d694bf0fac6aa49f3822e09d2496c4050fd1201651d81e527460fc420583fd125a0a2453c88051ffe29aa496c1e507fa102c9d1935b08e227cc2ca906b0512297c8898fff1259444e88987fb074245fc4018e5b8b66476252fc43b0b8a102c20383f108324dec22a8a550ffa02d416b93cf059a297c1a5810b06664d1c1288e5a93e7079420583f12746444c9798289277a0e847ff880b13e645fc40154238d4a1912a0ac283051224a2a03c28314394ef61418a3e83e314cc0f84a27944e410a9d1c1e507e2102c1fe93a31412281c7ff87f2a747079420593a3274a3ffc1428810a74b0fc49de53a383ca0ff49d2537b87e20ff45335379822e4bfa9add35b25e64ae49bd5377822e4fbc97f535ba5e64ae49b952f7a5ee2cfa9a3d12706661b4435b8422a06701441aa4a19848a168436a4a178a662862306c43b227640cc801452185062ab20f8c4e503e107960f28521050a07949a345218a42285a0fac6830c1907c60f886f90da61b9c8a581f528a530066009452a693134c27689d6a5e728ec960d3e907fa4b040f2852126ed4b069f483fd03ca4d22687c8711a1e0fdc65b4dff9bfe1b428a8d1510ded4a3e14792408d6701b43598446a483167c1cf8441216e1732889c017274535ae1418b48947735ac97941e583ca35ac51d50eda51e501c6c34fc78506316251dc1e525e5289e085813a94330644274914b22b207c2491c53309d21724812914a83f307e4144924083f34d6c50c41e583ca289c0f29423051250520f2c1e50bc651344918a3b050a07e41418fc69477178ca2681e5285a248ea2b9379124643b41448fc6924728ec7d18a4883cb248c7fd85e903ca511c513c5e928bd079651381e503f34cc450941e5944e5154960843b03ca11c4299828303f20e7488994330d721b9c89d851b0216075413c89fd0486168438254338df21c842ae82ad0b9d07e62998283140e0b5c0fc9432a5830794a269435144f0a140f24a0b8462289a0f2d455141651340f28fff26f24b045248a01147a0e74a2c8471252a28748a585a1048a1a22a2cc4e912514b06876843b0a660a2488981f10dee3ef49998a9ea22713a49db41e5a8aa51340f287f71482292421d911307fe28f2889c53305ae28e40fcc2d125824e7c88941e5a1da5134a2a9459087607e423881e505122a7a0f2c39d076a10ec2d093330e421ae4382913b0486042c0f241f983f243b61448ae283f314cca1582d705a24e7c88992c105122b4a0f8c4710aba07c40fc90ed28a54b0627392c0944f13a42ae4a0b9416042c2f4944d28aa516c513945f85064ed2a2ec2851501289e1428a71286a289c1418a08a8b7516ca23d44715c9516e8cc945d147e2904a2d8a48a8bb4664a2c8289277a4d04a2dc59f208614cc974545985122b6aa2bd2fd15d1289e2cf90430d7e1c9c8fd85c90a66289a6a3c43b087a351a505ca0b28793fd61418b569417178ca269455141617a47fa828f04ea090c14191990512287451f8a4b148229242d094569feb178ca269455141617a41418ff494e310ec5384ff5a88e4cc48cc84710a66173c39087230dce514c0ea827904860a2450e8a3f148216841cf86d49417282c1478ff4a8af11c4999839f2271282e9dd85e92682515c1428a0aa6c3167c2d08aa6941711c450589fd142a28242d0936123f5515e2388adb153e2b9456c85a120064d86299839f0e421b9c382936128a521ee21d843d10f5466621d9198a8ab178c9b55249a492514e238851aa8a30a0c64e544da89a248ca2783a3075e0b92a27c117281a4342a26c5e3022e51342c792fea89b045c19e8434a89706443f0544985063252a23c289149551168ac85628cff157433f82b4a88711cc2d2853127b306a425541e5a7b20792a20d0bb287f460428c43b380360ecaa1ec9231ff550ee57a8283186944fe08b913ea87350cca1b534386660d427fdcffb26862b7aa1bd39715a550d61418a0aa6f34de456d543385065062a18d37b26e550be9989340a85b) (q (ReplayFast.packedGroup 6 0x34145328cf70812229a682cbcf1a0a39ea12fcf1d1ee2097c7c34cc1887a352243bd3e310ee33046944d839b06081491680b50ade126c2c583baa63f00741b98455022a10d2916cd83040a017416f847924594c76644853b190d360e73f805d242a07ac00d891d05be17b405a8fff0ada359e182837321ca1152682cd831a0a0ccc6b3526f972a14ec5c94b7fa06a1c743858293052e3ef45bf926f16f9487e7c185c71ec9097e253825e9cff485423b90d70a52077490f41ab9cfe3c747a68df11ece06ac76440079e423bec6fa8e831ea23dac0dc8079000d4a7660e827d169949660e281b91b9d487e6ba90e8a42b485490f856b0409487e0f585651239485623b8565093501662a18058a17351cca374e9f9be63d3c0df8f1e9d27487c58983ef15d935b616a8d1d9f6a3a7c00e4d199a3209ec14189429a33525c4a24d0fa6562672662c5ed178d330e090813e996b256c291c28313350ac629182b127c12f1e2b8828324052dd61418b1093a701741ae45bf85260a5c5ba45718ae230f463183fb191915c69c3840107fa30ca291ccf71a8a0fec6c442b188020ff466e41e382ce11aa02cd4a10a460774a45847700b2126c2b881e30a120dc41b7823f054e082ca51801d05620afc21742b18a12010c2f5801d057e0b5415881370b8216ec1ed9091020e16fc446ccc51a1d16fe08385f685630b5428485bf02da032c158483b852220ea158c24f04c21c642d68cc3056217dc6628d1c8b7f07d42df85ad10f7034c082485190f62224220887c8bef485465a4593911a10e444344b59e1646446ee41e3a942148c0f18d6d096907d6127871883c75284291805908ee126c2b884b5294613f418f837103c6022409c83e30b69078ea50847700b2126c2918571096a528c27e823f06e20cac16d831f03ba06bc267852f2916496415282631a32078c2c885930b6a0f8c04881f5178e274c42885f71d264c7414b949f1ec53a4e7a4841d1d2517de85c85f690a3098c64f8b9915ce266c631885101464c7a0fac5b90e163ef40fa8679253a4abc1498b73080a20aa94ed499080a20b48a6883283eb16e494e932b050607d4892948ca65709ec4c2529d90a6101463241e384c60a9404c8095075a078a68cc263054a163c2c48093012e0f7c0f1d32b03c62f1c4e98d191cf64a7414b8f67293f107474c525988ee126c27e92590192024c04a949ea9473fbc1d38e9f81660eea6b6c115076210d268fcd1f050609ec5674d1fa53a2b9a68cc26903c6347ca388bc70bee11045988d19110a35b40518e4c8bef37c47b38f1d1d3e3d3477b8079232217da0f1c1e3050651ca2fbc1730bed4966195810102ce17ba2b8c05d041615c41ae4fb397d20a745c444b5a91652840ee847700b2126c7d984b524b12e0e14b82931705097e77b8df11e3a3dc47bf80232322097aa4ccb89229a2fa2a48ccf506ee342a5fdcbfb15d14f769ee8bb8a68f19dc3915259849e48a638c801c9f67457c2884139811a023c2c84059a942016409c82011f66022c05785eb240f05b409e4fb3a94204e410092071f65433e04985909f675284a4580590272080423b85eb028204fc0b68097220e16426b4c595268d016602c948b1f65016609c8059294235a410084770b7a098405790cf240f026409f50cf84c202bc86785909ad3098c02c41e383c64964a4641e39ad2481ca464059a9420804a4581e30a4614540f6836506de048c24c8f7b00b20adc7b941f583ea35a4a468231153e453455c5183811e04fa867c097027d2166a488f0b0386377209cc549027107d64ae8ae904622da202ccf7b1e9e38c47c08073069e0cdc0fa805882735284100948b0a46077423b81b106ca0dc400e836f09320b3c15f82d5085e093c2c88043024607b4090918302720354883826329462164141929d22ae48a4a4c485990b2433c8d254a39ee637cc7c08e31061a1bfa09cc0bb02da04e2995c26326562f1c5678d6915ce0a4c7a2532ba91a481c92c51838242460c995813ea94311dc989549f8b6a1642a4ec4dd1941526e04983e0a93330ec1fd8c60a8fb0a4c91d485996922bec1fd8b1e8563041ca3e885908823d347b382b11d914f2e4ed81a91af94b961d88430a4b344942dc903524b1481e9728231129a253c903895ca5cb2ba491f8adb08822b62959c5b9206a4f2a934c16725ca11aa903c441247d3ece90392691f6613cca4c5207a9364acc27992071289526e566827b15c95266141949784fa25caa4ac28312c1524e1418998a92307040e58dcea91f2a7c14e8ab8a91b2b345b4914d1565522e23b948983be521e294931386d614b2909c283189d4756586837715f521be14b860c90b3038c42c887d07f621ba6b6cc73046227226b4cae716ce08c44ad4bc7a6262daa4e9d1d51ad2274c5e38d6d242635c2a42cad9052e2a9aa41c39f084948fe91f919ca9031c2413945dd8bba1642a3fcc8305062d02a3dcb3315fe0fdc4144cc3998651ec20183e9110d330e68d887907ee330aa3ed47f28fa100c1f48842a8ff315461683f7108151bea378c62a8e751cc1f59473080a210aa3ec83d07da30baa3dcccf07da21929adc5331fe507c60f285ed03e14b0659783f515f507c6a1792c108e24d6c0f8947b142a2a6c2ca906b127551ee960847128fa51ec9b5547d949e28042ca906b1251) (ReplayFast.packedGroup 6 0x170a89cd40d08612a2e89c85cc94df163c2c483de8ff752c43ff83fd0ff520265378a8b07fe2022a58c40b080a29a2a57c533258a452a8acc55b22b2122aa56c6e30e4952ae1a4842ea953055414f8234a94f0eb41f054a5a47640948fe423580fe08d2986c4710dae1b94986848ca58f4b1c28c53e586d24f92a51c451215952869d580910039527e25384a11ee5526636986a90926525e12883b684b7168412d9002a91b054c1e192dca8f70adc1765473810a050c087546f88b60524838546788ee14a2a1ac47d0f15503e2cf825b206147d608b91f4a7bb3dac2538f60a6570cc4293531f84920962891d1230b714c766e784a71bd54c36a29818d03aa081269dc46f0e421c8c39286d30d9e17f469d52098f16077c9c651018b3a4402858c0d7216146ce141920880e701cc8d94619811218628d0c02b234142c60a292dc8de303748c4830d0c621bc400980052161425e36984929acb50d45ca4cc5867a10ba5cec43b20052dfe1f0836d07bd2a0e9cf801d015e044c1d68a8290570e741db4299852620aa019cb9d27b9001e66282dd0066001c982819b1ada331202cc3a3074e0482003c5ed198a2dfc01980071aca481c84b820703d60a6402c92ef86be15d284bc03305aa001c6b29207003a02cc09f8097022a05047da85730ad6425c7ff85b5060a4c7c2c884770695481e23d819b09352dfe0198cc5000e0b545bf9207040d2dfea4592070412066c5bf520783b6455e1548a949acb15bc9774cc1a1e233046b24c29985232b287bc283164141e678a81bb1bd1380e1418aa897a709ec14b8a9c96ff4e7c00e81131c052a5600e811327552a0e064809a94cb0a0c55249ff83d6082214cc05921ad00ce0198cc5260a11d427c800725e241249959353261a17b414c81e527d651bc73780b5198500ce2f680328acb09ec4ff4373a8ce0fac2008c2e84bf112487b403395064dac9f5837317a615945e383a321ca0b5405a8e6f20f2432421a8437026200cc87280b504d2097c24d819d02f2299454a8b7e94cb455c203840b1079097e267856d247e1c74147825f14ca4c7283cc3a306d241e4218437397a60d1c1b9507986d2474c1ee4e7f808604025e9c565000e2f1c90382d517a634722b2ca8303ca41e40f28477281e126c2b28e7f21ad51be1d08e5aa79f02d48724299a19208e414c53538a8214a2986c36b26a52a561428a94a457171c7785207a79e481a83cc2d5253a078468e4ee58b6648aa712cf391c4a3b9273fc2bd26192a5654a8e7f20f14f8e14b829314354f861b18432a78709f45f553a985222ada9d0c367098d4e1e2b9835ca5cb0454972537585064f0a995c17d03394bc600b819c97ff1adc8664bfd97fa2ffc2008c0a97fb0ff45fe4ed788b6171c22c8ed6a5bb020c062529d88ee150c294528990720ff441a52598a2e07625fdcbfb050649726bec4771af92e769448407173948b661e921f85062bf290ac83d0506204a8c8c133026a042289ac3cb226930a6614829117c544161b0836f0ae942261d88115281a33de21881150039001e66282dd000e018a1b9ccf721ad001e66282d5000e066c68e4007800e331416a8372800f001c66282d5093215bc10281db1a392e765ce8b9f07fa2ea283cca95125539fe2708a5a99ef159454640078bda001c73f8bc6800f001c982819b0406151427c857506c206bc2634b83970633da5b7c29316dd3cfe4c38283128d3c4601080369d432bfc1418c3e800f17b40034dfb92e22614148899c800f001c0f68dfb1cff0b7403146538be2194c4b04dfb9bf6001a114c2291b86464476d4e6fa7524e82732cad704fa2fa26fdc2850ae12ff62038bfc9b0702bc0824a95952a13dc6c1430b86160c646f54d8389be24da54aca9509c624f2546c4770a5a412424d4a35949a09ec51a40078bda001c541c2dd178d001e0038062896b12d45388a3a896b2a34541843914f908a692c84b4800f001c24c820326ea08a26bed4a10a51359e15d83da8453001c0cd8d6d0451306e7ac8dfb037e3c9a4b9c2831665215e42b8f110396375a42bc1c1038637922f8c297053a25ca114c0070932080c2f682010336017486e822885630ac442b840b196d0ac620283fd10b50a661b883630ae908a616f82bb1fde010c60d836506c606c4153842f0242098c2b882b104520a642e38f691e8a3c546f48f3b02ee01e483c42999ea23df47508f891e423dd46fa804f029e17c2114cf1d1ef23cfc7c38f4d1ee23d9c14c822898370b7c15d8c1a9a930a0c57f485fa6ce2d32003c05d1cfe001c87482bd06960da41d18431026a0eea003c5ed000e331416a856f06e7126c019c47b1a39001e73f820525ba39fc66282d51b064854267856d040a07ac01980071ace0ee42da8186800f07ac0db804302460e841528267030e436c09a813710be0dcc1ec81ab1cca39bc90f8d490b8e001c6fa80e11d0535267a28f151d8237a40dc8d2981d2422242fc43704be217c682d2f115b9217e5bf8a65179a35f488289da84bf097c532885f19ef2fe414e8b9890bf48fc42f84070a7630da532cb7f1705097e7b2845f1d8100ce0f580330de60a0ca3d4033802e06dc02e804307420a941338187077604d409b84351a52097c1ec81ab0066341212fc267077a097c94e803394ca116c67b80331b7134a61d084351fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc6da8dc908ba371a6e4cee1038637226dbcdb7039206f46eb845d1ba936f66de8eb31e0a11747814dbda31e36f40dd8eb908ba3cca6decdbd08ba38128c7d18f1e5d40fe2799149046240fa919c5412869444e2f3859528fd3d7e17e918c9237246c05080a311d1246e48d809f163d34de69b91129adf154c2ab8f5e9abb10e46ae4d639ac6351c6b74e43a466390c0738db2a467038406d8da885d70bac25751598666443c2114f3589a211bc8ac4c2986664fdca6942c1a1ae0b0429348899e6a30a241cc5e5000d1ffe2c3953524661ffc1fc8ffd29b91ffe91985872a6a20e41fc8ffd0ffd20e691985870b1216cc41c944f2a6a549c1fc95371ffa0b344448d1d03b609e4139810b251d20e62d988392a623042a9bcffd1cdd20e6a9b953907f220e2a9cd5350b0e3ff2a9bd5350b0e0fe413e8ffd103954d691983eb1f8f3f1c58b52338b6648caa99c1e122bd54c613e8b26a60f16142c481df2a4a4c1c13c552f8662274aa96c4ed138154aea7382050a5e45725bccb7904fa2aaa5dacbbd07d62ed2a94c18d224d549e2d78b4d0b5e4d9aa92c1df0a59548e1a1852c90670d649b44299853220c414b829d1065548603e8616a6274c4c2a7551f867e42caa8ec3f107fa3152a8dc5c50551192ea5c900b0411159e2b3823e8c1306ec0b98023007206643258608897b051406f8309078e12f40078e9e897b037c1848145078e4682259c4bd0965176e2ed8590aa3309d40f5551780ee03a401b5259842e49628d0d1a105d900d603c8034a45305e4914403980f600e2a8ac07f0ab20e1a88ec21703b2447429f55138642010a9f6c30700854f8e1ea9116a1eb09ac8204e0781e2011a43bc2030e3d21c61dd8ffd21e90ac643b82b127da10342038870984b32141fe8c5a97e7544413f8285157119263248e0697ab2d0c1fe8b1896fb2fcc612829117b12dee5ea8c990522308a51bca3717220a745f84a37852e0a4c5bd4a2b97e60a5c1498b7c907720ec50e8a2d053a293a41dd3e314560a4451b4831853220ec4294299853220c2614cdb901c2399a5c1cb8318514df65c7829d17dd390607080e701d23902404d37d14791fee3fd8808a87f0e7ca1f551185060a2413e8a2ca3c347844198283101d543e22f8309070d543609b80bcaa17264c808c28312a522e64c98287117126064aa827d13013b664cf83fd1345356603d8317070e404401b49c59ab213b44e24eaf8cc60e0a74fd0272342373600982ec9b87370c77c8f1f037637ca6e1cdcd038606f46e14dcd9db607246e747e990b23a7a14cc29910591f3e3f487ce9b6b3abc0e18db49b6f07240de8db69b7f06348e64c1385260a5c5bc47e98fd2057c0ad88b08fd326440ac88b68f9f1fa43f1815d0f9d08361068dcd1db236fc1068dcd1db237025b7c29716dd303e5dd8c0f052231925e1cc1317860a4463a5509928a4a544c94dcd841a071c0e481bd1b9936fe0e08dbeaa0f30dc1418af6918f0a1414388c683470b8c00d81a2aa0b006c171538987424e22a1fc333287e107aa81c5890b1a130aa80cec101ba39da76cc1c30396072476c54ff824e058aa7ec36706c20d72a7dc01b0032093a266c4750999177e2ef82a8a9f30d741989168a9ef53cca7ac1db277153ce00e8119275553c60ef94ef80c20822a76c2f907c153ae1ac8060941b25445a1819114194e1684182e2950b23049c28a84a9d31a14357505da0ba51ea344c68909153c3e03a947b069e3c3aa32c15125b948ce593828318d132e6669923319714b8665c84e5197d444e691840b10e534de1fe8405112134d61fe8405112934c66988d4109a234da696c4d909ca34b2428cd2f09a634d22c9c8510b2622627e4d11306663f242be92e0a2270ccc889503da8ca40f417e8512a9cf11f429453d98b4a4f62a72c47d0a8e14a2986c21f26191336a5c84cca9c70a243ff54e183b609e2a6fc84705062072a6ec28910395116a228492a63f0d0c8fc4dcb853a166c27084cb0bfe40d2265c1a9263d083610684cb1b95083610681bf03763bba106cee3038a3c4a036c02900f20834036519d8876467280bc083028a405aa6dc5951f8937fe1ce847109160ccc6ff54d3873e450a9a9c59b2291383e23e93528c93534c3248e0ea9b31344a6bc5350b3a3fcaa6ac5412165534e0958e0ea9a33d842518f1497e732845f9829d17253a2e7458ef91e9e06e478f4e8b9d16071c0de8f0a9d173b9c0e08eda9c1f386c0928e0e8c9304a474540738c9201cc4f289f709a227b26c8d1230ac519263248d9113c613644ef4a25a9a22ab40c78a24a9a3064c0c889fc9b23134c27289ea8c93138427684f31b1501ce0398d9109ba3632039c4d709d2365a013c02703f619240394035804600d2a67c023006d3cd60748f34810f021c06254cd827202daa65c087021d5326183947aa98f12e40d854c588320472160c2c105c112ce25985909cc7051c7314035838a00d2a61c3c70821530600f8036812b025406954bf809a012c706491f80320b820fac01b003207d23edc91f0fb6057c48754bd903a206421e8828a10301f484054bb88ea13ec24d54b9830206baa5bcd731a5a0ff46c654b58a6a48ec26e82310df91f5e21e94b502be05743eb54b59086056c48350938612424aa59c343086940662cb9018a0d341a40d154b18b5a) (ReplayFast.packedGroup 6 0x5367308143029a39a2730ce631cc1553e0ef8206aa9b1424a58547587d651d238bc04b0e2d55261e18086891f11bc0c9848eaa1f2d342208b26a9ff120c2428b5896673e24a4f8f1e8fbb2ccc1f58b22814f246c3ee80a71049530615294bfa73e4bfa846c3c71e2d04a604281292119366e1208f4a90c70ef47378cdb07e6218a4b7c96912de0ff44b14d959b2a366a82bc33520ae51eaa46c507254951ce0ef9466999b39bc4428ccd0812354a742c3c107863a12a14c3432165123e26b848e95db431c16c851087ff2bb41ff9429162d2bb6409881d07f6205a1ffc40907fe2bb2a29c0f302dd511e1bd856298072dbc60153a98b2e13842dc539b89fa465230dc0750c354d5e1af85268207098c0814da581be369296acfd902014b3e4a58b1f296a2c6a61ad2cf09da13dc61a52cfa736264a952d20722bd4a0e45884f312253ebe24c8faea27b01bc89e461b869e186a7e7c3a11f9d48869d48ad08137026c5354d779aee511a8cfcfbd226145c67b28f450aae3daa603cc0507fa301a875cc5d0a76317a844c28b120540c60648dd8983f307c13d8c909fe3393c76080d71ced367644a884f02ba1f726b8c58907c12dee64a828316a528de51b8b7a97e735a42d38be296cb0a0c2b04b63985e0a0c5774b61998235c25acc0b10039208e0a18822897b01f425e4b5180fa543a5a3c59f26ad01b6026806c8633005c8444039863200e259dc201033d2cb60f68bf2963b01bca604b0b81e205b257cc0db29192b8e0929472959704dc0304ab182623ae2513c049297d0b0e1619282942713ac8b846c58d8a4b724abc36f0a4d239e1d08fff233d208e03894fe810f052c0434729857a0d6417040398046072401c46cd8a8a0bec99e46c9a9d2082a2b0c56116c636745a386c907fa2c72364c6c9165a1b34aa988228d9b15847f846c98ac2554233fc67704b115862f48b610ac2178c33f45618d92208c5b08d9d168e1ca459d86cd165a16b457185e30b862d9421d856116a255245ac850315f20fec91046c996c2178c6ce8b4708122be43668b2d07fe2c7416b8b0b06f60e84571815f0e522cec5b2843b1fae1b247de92bb16b2284c99447298d9a2cb447385e916c2178c2d68ae30cfe170c6cb850916b22d44aa484370e51239e3668b2d1b3a2d1c57c840907f64884411467f8cfe2b8a366cd9d168e0f9c58e86cd07e6553c41146cd9b3a2d1c1f9882307ce2c7459d89571616178c2f48b651b3a2d1c5718b6106f640c439087270d721b348218fd70216055c0ae900111cd255e6ce8b4707ce2c741f782d715f119fe33f8b651b3a2d1c21b843d08762cb459d8729a54209ec8948aca8cff255c5588b6523f61ca43408d9d168e0a1c4738721259e08c4a5a826104c60ad45ac81570cfe2be41bf84f521d519fe35c8d9d168e19fc58e8fff2a9e02d45968a27167519fe6ce8b47254a140c57189570462178c5b28ab10b424b3c2a88d9d168e0bf4aac8b5109d219fc297954d25aa10dc2c592ac8cff5514a29845d0cfd55662d5918d20164652a07c29d0492503aaa8cb631b3a0fc45a3503196ca36745a392cf2061553e9e792a0a4432c747ff92209427553c5094ff19b3a3fc45a3554f9b3a2d1c2f48ff188162d8a509cb2d2a9e2d445098b631b3a2d1c20383fd15f20b6c58e4a1396c22d942d68ae30ac2255c9678285296a284c13d8b59240e2b2c23a95510602490a2b0cd9d168e133c28484fb12ae2be45ac823106fe4aec29a8ff10ac1555e2d6955584c2170aaa8c47509f60dc4951554f96c2553c2748956aa9f2cb45b0954916b2255caa78b1d2aa22be46ce8b472aa6102441155539ffe4a82aa8c2fd0b660e841f092a11ffe406c1dd554f86e255366ce8b4716c22d941fd8af92a9a0dd417e8d9d168e0ffc1fe882316c6365c28192a327fa03d46ec554d95c643ac558554996ca45f626892bb08de45f439050eba3f608c487587249a7714d469d92baa4a3059c09d4d9da4a236742f38b64a24b44942dc4d9d8bda2d846ce9549086e1c742e292cf15c5552e2d9930b85fa4c2aaa4cab115c617b45b08957046217ac5b184f30bce2d942ca91490e2617f42b183750e2a1a0414b82b52a8f055c23555458b963fc42af4da186be43226cfc46f27b1367627989569b2f140c7ed4d959b2a365c29d8d9c9b2b14cc29a8d949b37366c6d085311b3d5406a808de8aa8703f40235541831e06445a9553f8a8e42caa9ec2d9000d54ee68d8405110d4b1629992c522ed45468a8855a911b14d479a45f78bee223232fc04d0cbd54e61d190db089242a41af83dd20e611aaa9bc3e10112518aa21c4dd288554d60f0818aa4af495c368518184623d3a28cc33323021462855c3a121b60b8400c82bb21560f82a98c3a921a9549e17483e09c8b11b42bb8e450a5153a682781a4a9bb428c29654538dfa173a831c27d130523160a28162897312e40da48c3a0c6231413d88c2a0c70a14831405180a207cc712544f8a66514a9fbc507218d463e283849aa2f3116c1e082ed29d21042799c291053a30fa782d46f2056545a781c029037e083c8064ee1889a11ac1b083e29d73022c08e4e058b7e2e2a6ebccc11b1137566ea84d109b626926eac9a709ce277a6e4c4e50cf1371e1ea90ac9b7b077c1044db786f6156a246c6d30cd645e42464db59b7a)) (q (ReplayFast.packedGroup 6 0x347266fca1307e2337a60fc995050625525d4d4b71752138460f54b789a613b44c0489b9136134c276934908161fb244dc89b0816284a4e2d34907e227126abc3fd1aae52da750c4d309da4d24516c3fd1371230e4618ea105020a345164d73836e44dc1024d5789c226da509ca1313a9226e3f584e11135337e4e184e11aad27162db84d31389284e2708d72934f284c4d38a1319be269299cc043020d46ce6f481c91de1405e2a0847d0f164b9a690d1b3202d344699c947909da3444690547993660fc44da545faa224edaa0ccb2d14d14ce699c83eb07fa54b281dd03b0ac128c61428a30a5c30504973501791fa405a8fbc95d05062672868c99d09da326280bc94509da2b7a7d4cfb507760b445ac447f8902162c23f8ed996b20eea750c28711852bd614382832af613dc4554947928e13b457a4cb98b6e3a8465c84ed1db13a8627b84eb080226da74fc4050802204a667c40d199d396e72d881707f22c4a72dc3eb080a206243cd53b07d60fe443c4d778a8a0bec2634ccb89ca332a6b7c5e728bd332e6658348912b35bc6a883f9112935be20583f1110533a61668b5899970a0c8844ba992fe09ec4c94ba78506264a57bc28705162b7a550cc9321e6326252bcb85143f0a0c550477b8756396a3bcc43b23da295a213c08b0171108e6b78fa8854355eca1d8ba9174e50ec5d18a1f0b362bc481a8ce90e1a1ae457b8c3b0ef61de46188ad3051228e46bb828f05420a7c21384231871109e14490350e2617f438686d30a664ad4ab0950e8847077c9c6827704e60cc4085858f0846109c7fe8437185e474c5374ba7a8762e8c50f8af1174e33a497084e519b20fac9af8cca99d3045c2cd90350e1a1b9c6748c3b15a60a2451c8d77051e47d413b833103aa077c85e8c389aef40d43858fbd0cf248ec879852f186e50d461c4ce98e163ef438686e7022e47ec21b90d123ee47e40ea8331217a33a45b24ba7974e2ea66bb82832ae52e9e81a870d15ee30c46168ad3073a526257bce9f206a1c2c7de92af0a5e0a5c2cd91b121e60a0c57b941881af035c80b4af795ee2e96a1a856097471bcc75048f1850e23c250fcba117522e9c3798af1175616545c28285143e2e8ca3c9124974714bc29a8533174650d45d2530d80ba04f2799d4b927412f96299930c96df2dbc5c28b6f1e662f92ac4c5492167193c601c36721652dbe601829116de2eaa90fd059216547be1cf909e99bf138466f4c3d9f6a0eea379c6f32af21bcc46b4bc79cee37a47b38f651c9e3d8401091ee95fb43941dd83a7198524ae49589468de7178c37948ed91da44fa379cbc7187a179c7ff86f3178e30f42f38fff243e0a0cac24aef95fa204c1fc8aee987b562461e883d0bce102c619558985065622657c3f9195d56262f38afd1026102c579558783ea0b82495c195125556169e38af2ab0707742965581847e0812abfc6e70dbd2f1e2f18bc6aafb0a0c579532389064c8a5e3c5e7178d2406851878a8baf175c3c548c7918e24041468a38aaf7235cabcc90105162b4a46bc283050e235aabbc57d091518ee31d8627015155d602e8208a61b17f4986855c97532e9c2728ba8aae730ec2728c3caae317ac1ff49a789da134c4d351678666459a1d9c017076552cea598119068609bca6e538d83be4e34a9251f5a3ea515aab7c58f28ad52ae80c94ab003955b68518590999b151ca1a486390c633328c1c1db00ba0afc54a801d04de460aab5d1f721a2076c80c556983be0d94295556780ba082409f838d13a60cfc1b4833d2aca06244ff5565802e076c090556381120332ab0c2350ab53e460d484dd239539ce0dd8e7293e70a3c4f94f8d89b23e32794cf9d1e52128c7c84f8d8b2e3e32aafc5310ac13e3629891249d133e34744555d86ea2232aadc05d0415019e0338036aaa705240b155518a5e4542a87c4e50b3644929dec5310ab54d562a392de9b1b11bc268848a99d3163c80c8ce183c209e24f6c1df21b209dc2c687090f1523364669355141d27964f289ed1b1a13bc67449ed89c6135c67049e59356279426a89eca7771264289537b8b1a16242c781830991491ea2194090ab92a16923924294e704e41dc90068bff11ec0bc849a89970a4426585ff275129a69bd8a7307d629a2506ca8514194d0628b8f48a6074eeca878b34945f09f451751a19b0a33646934e1f851623220f7c1ef1c3d227644e8ad2a30330ec74fc28315f5003e74f800f23413856024804f1c2944d6279918095372a6c1138caa9533089c1188a988cc70d3c1c0866300ad422602591349f1b0f0c1e38f8c93eb14c44fa502f805e40ba73cc3c11cf140661d883af003904a601281288137162c04d4e8da6821a7a734cc6105062c7a4fbc3eb07fa270249ec9f7127a08b44cd4349992a4ef4654411d823a39a423e8e8d0bca493208ec8d523664b9c80c952503be0aa41398277049a092c08e834929e5406697388d52366077c2c6938e9d1b239497388d52366077c7468e6908ee238c84492d9260614bc2959019031a0cfca785303a5b24b9c8d98597224a40646dfc21f1b7d422646a88e51d1a39a423688ab046242242ae86fb0d9e4f6446850898a6a178c9684e8d89ba22aa734c8d5236652249734e63a6060a0c84441d982ee084c0ec4e61890a0774294414d829a052c0a281511d19) (q (ReplayFast.packedGroup 6 0x8be2b588e48073133c1c985e501c6053450982a50b6e098c16d88af1de23d9424e8f6b045e131c78a81bd0cca19343008321007237a2117c4df099e0e4c2f280e3029a15a450982a50b6e098c16d88af1ed6236c24e81ed0aa252e40d7864b2aea3cec00b801b02e2120488e82fb0a2e034c2618f630b0e0d2c1b48ffd086200fc11791b3178d284e26785e51aee26d6a5c9391035d23967b281ed0aa23d1452f88e500fe3c540b8820f1369275e26782fb267515a60a680e305ae133c26f8a2b01c50e4e26f84cf0ae615a452f8392936b07047f1496f80c253a2496c06104150e4e1b084c682ef33a41dd414d82ee038c0a684df07260b644e9805d069a0e3c2f282a5115e048c0f68551060e16dc1318f65142638aa1c7c369031105de0a6812309be07b42a880e3060e16dc267838f04c605dc4da948d240e006418c834b0bca0aa454a85ed13ae24b481c896f1eca3d8c715834f142701d47468382925b133c24d858b0b0a24b469180c929d9275e26f84cf071e05dc4da814d01c6523400c85e5055217b49038a95036616dc1318575150a0dbc4eb8a1329a12a1615284e1141e3c540e08f44936b05dc4da46cd852e25020bbc0e30d9a05da52fd4b9035e286e0bc820482ef038c2f6817692df286c5fd4947a7be4a7a1c7c38f01c523960f5929e8f9f486c570465f84fa43e210dcd1b07fa297a0bbc4cf1a2216cc17e87ce829b053407181770bda0b644724177829a133c07185e505520b642a282fb1aee540ca5c82731a41053626f84cf01c617941c78a2b150a523490385ed0b6e098c0da82a903da038c0b5892d1a4625bc4a382f9075a03241f083e3020616241b48371243239ec97f9519029a286c7608f151eca3cec7b5807d005a086c0bb85170cbd2a1626f84cf01c626d4515cd7700c2192a50dca0f09c2194a509ca0f09c2194c4a34a0f94562df24dac5ed11c92666269887e9253166c9a644df8bda137ca19892892df16dc32484e112dd26161ce914289bf17b426f497198ba101442547ed880a1fb2454d271163519265e583fd176d137e26f84e1292622a414488aa89bf137c3244947936a0ff4ac948e59d4216dc6ab88e49253137ca2f84e10c9123969a48a1289bf17b426f48db9ffe22da465c27f17dd22de2d982fd074254dc86d44df89be079446580e305b622da42ec3a925ca2172465c5ed1195233ea358285217123365e783fd1775232e26f81e501c6133c45b9305033a17fc4189418917f22fc142827b143522fe5b6827f14391596a888b2d0aca280245bd511165a517c2768a0e916b10dcaa548af946e22d427690d1115e0a444b848b58ca613b451b48af930a13b461148ada8063ee2264c5b305fa376426444df81c6133c26f82db260a06740bc8831115a22bc50383eb141122be70f828b07d6232a456c289051a23741f588da906316cc7af44df89be2334276892911511f3e9bd871905c9137e14488cd051a4b22071c0e309be2bd42db883901c6269a324c8cf11c9038e65c86490f9e038c26792071ad9038e0718c350506251a3e7c0e32af519260719438862711d42d983a105aa2a12185cab304fa2e0208fc5e728b5038e4cc85ed276232e42678d2f240e0b54071939f202239bc2f285b704c62d6497f91172ae503fe15493b881c74ec469784f701c60dbc2db82630ad2010c18540e3997217942db8007099e481c7da82d5003a098c0719305267a047c73784cf16b203fa08fc2032b1903fe3258043098e0db40b5811f01fe192406088b7116a22bc456940f117d038e15282d5260a11d42d98a730b22024cab980450f9e05bc76080e30ca620c2185c30b1bde0c4c7b7559b96b2436a697c4eb1a5d4ec6acd85e50b6e4ec299ec36726795676a4a8940ab3713ac7fd55998b2a172a65cccb91331565e14b90f2ab2b10dc1ba81e2997332e42db85e5000e2bd657a84f72af52bd657a89452ac30a2c458501188ea16cc8085493851a24a61438928a8a3194c2e553b1800e4b9a48cd5611231404638c92429a5f13dc8088c34997316dc9d88cb9054213c42008d2ea76316dc27582a1197317b465c53af94d613128d0c16908d5418e2a594669a6b25142798ae493334ec4141899899cf339c69a4ed988ea363a4ccc99909e2468269ad3af20c5349e45584f311d1339e1418ce709e6138464e4999a34213dc4cc4a33a03210ba472ca1104fe0a3456481e511c9233e144827d051628cc0f288ce937734d4693840b10e926e67da8ed8936726e426c89ba8fcf1f9c4d983f90fc91f9e1f584050fcd4696a498958a0c7255426c895899cf266426c8994945b418c4ac49d7945a275a4d4d45116b5137e26f85b7234a26a42708ce689bf13dc27884df13d51f9e44184f30fcd51e67db84f313ef27dca3c51a1930e13cc61d4d37880e46824eec991050625424dacd7f09c22772496cd3709c224b44da840b0fc924b61fe892c9a47348caca83f11369348e1fe83eb1a9a13844e049b59a4613844da55959a2613844d955939a7213844df559198120fc460553c3a7862b62695c3212016463268dcd2b07e2346aa8ed51d18d20fac62c558f8fb605640ae8890ab1b18cc2ba558b887235faab9c043020955861458af290e7558468983f910e5558620283eb110154ee13d8283158d54b61418bdaaa1f33a487254b7859a) (ReplayFast.packedGroup 6 0x50da682c28915b12bbe07180390b3616e438686d322ee3fea430cad9051228fa42acaa110c1210642083fd108d1f5643383f510a9038e57780e30fa92bbe0718405244a10340718aef186e0b6cabd4c378b3630be01c8c098b721c3436991771f712bbe20680e315de0b6cabc4aef81c6261e01c88e18b363f1470f483f850e238241ed24f1215038e2cd803901c616e43858fbd107a20fc4c38aef1cb6205c2f38e9f10520a5c8fd92af21e610dc297853b104a20842d9850126152bbe14180e2930f0a0c4b8c81707fa207241fc59b007216e43858fbd0b6e20fc1418849103e424c2f388252b2e20a2424c0391f8920fe2cd85b90e1a1b4c141881d080e204c16d9177103d20f601c80e3107a20fc202859b0b721c2c7de82830bce2c8c14b90f30bda2c7a41fc40b080a0a0c58b483d881a166c01c80e30b721c2c7de883d107e0b6c578483f907e179c20685ed05b62124189828315fe214e94592ae909310342db828315dd20fe205840d05b655f241ec40d07f2166c01c80e30b721c34369883d10922bc42f6883f0bce22dc141917716ae4a2c8a68ac6909300e4071883d081a0fe42cd85b90e163ef438686e70da617b4150883f0bce22dc166828322ee4e7c5ab92bd169d20fe2cd803905063f14594483d8816166c2dc870d0da60a0c8bb8b4281c7038c8f080e3102209142cd80390b6e20f44208c0921720ff4423935f0bce2114429839d206a468c386884b0e0a11c44578848907b038c2cd8039130e17b442785b90e2617f44b882dd0bce20fc429853322aa0b6c41e4987908e101c41e82db12e33f1442440e3880a25c47328971081610342cd803901c6486c2f385ed0b72166c3858fbd05b630ec5b790f3187d038e4b8859b0072261c2f685b91f8a1c2c7de8c950bce038a4c3c971081634124b8c40b080a166c01c85b7130e30bc56b8c09217231642dc87130dc649cc62d88af0bda25c4a218c60985f261c205840d07f2166c01c8f630b721c4c371921b0bda0b6c61d8c2f28860c4c61b521b85b630ca7b1c59b0072486c2cd8add24e632124c3c4051316102c20683f90b3600e44c3899105b63d8a90dc5ed05423d8e2dc8fc518d6179c7b18c98909b2d94426482d905a0a0c4064d27a6ea349c54f5211a4f62a7a8d9c2d910711f563e987d482b3056449051a1850a0a0c3f951878fee0a24408515d844e29ea8a1c22b147d447611f955a915f13f445750f98bce4b423e9c2830fa5434614388aa8fab1f541458810a1270b6c41c501183522b8275dc1bf1d7540360df8f449fc7187c4e94fb98506489a3e9c2870fa53d8e3858fbd0e1a1b9c46d82cd19223d7e9cf92bc9e774a54a84819114013c0e8ae82049d430a1c14188d094c349bc5cd491b86fe298243acc410666315a053c0a7123621d2746c91305162b9273dc37f277938ae32f8ae09c3f49f456f48c9850e0a144644bf395b20a2c48349e59f6a076c38149219226057c49042a18b6e0a824d3c9a713c9132e2cb84ca8b3316645f94d378b3a34da70ac07d21251bc603b86f09b4313f4a00483189fa20c218cc0190631338e3798ce29aef012c70a4d6b805240326abc0791e0534ee27d95589a6f13a469d4051843e014269ac1492a4121c602c8870858716b41614d2f84f6203a693c28914391fd6142827b0fe9339e3fc828518133024202840110793026420840d185920de2068ce6851b28f41468904906b20d41f58405106d20d641a83f91811348e2d982fd0742518a690c2971ed1339e1fa884296fb16dc69b4aa18802103443a43499f764bfa0a6c3eb18bd038e51b8aa080730d2401c80e3099e16dc0a68d2105b62df467388af254a02bca3c87e782ce2f1a0a6c3490072038c2678d2119ce0b6c45787e71cd20fac0a647e78fce0d22690c039280e13cc610d415276d28be5178a0704fe2afa517c289145d2f6ea96939517b5233e2db88ce9307260c2768c208a4314845c84d1b96520a0c6354d11a6362c62674cd6b1915337e16b93cf160e453c59b4349807216dc8848283069216dc01c910909e613945d34cb9986a497c5724c3584f6461a611cc8505062d0a52fd53b17e209f456f49b398d60fac62d47ed8a662d1a3f3c4f309b200e407184cf0fce297c3f689b2978f040c5dbd1170275097e08a825e976b48442b04a5f85fa297ca304bb38406018a5d4c4491b4246825becb7d0072349c1438d3496fb0a2c141803925052cb61d4844926512bdea3a8d17080a220a57acbb507fa0fc45d94a8595560ff45524a5f86ca5002515c3fd2509284e59783f91049275e2db9108829b053463849c5969225be1fe8b1e91f30a1c47c492da5b60a2c98448e5a97209ca457d207113706bc4184665821202240834569848a2e0226fce7701c237a2240c4e5253508be57b9345121905361418b2e80731794071814d045e0b6c01c84df17520b3468e80ff83b603fa117c14d01c60b5c2f2814d01c60b6c690803909be053407185ed090208bc44d8569034207f49c8456980c20e8410481db02ed120626f896f12590e4e1418994845f271466f403989be0e4c0a680e305b6179424e85b704c6120401c88af054a08ba01cc481029a137c07182db007215ac38494e9034208049ef44818072275c0714039829a137c1c985b704c6038c16d85e5093a284c45782a50072)))) (q (q (ReplayFast.packedGroup 6 0x20f247ac28b1211226e2f688f50072038c189889b107b20f41fe922491eb00e407183130836226c16b85ed107a101cabd489b8b363ffc2f68aba90071b4c8bb442189fa226a20dc41b25ce038c401841b0842179c2cd803926d6501c45485b890a711cc29d93d88837166c20d80390b721c2c7de88030842214c141924d282243e2429c0e30626200c20d84211ffe214c2f38a310b3600e42dc870b1f7a0a0c530935f11ea166c01c85b90e163ef438686e715de4abca088bb5115e4be2577cb6916820ccc8b1840116be22bc57f4a6197f6504465c4a318b3600e42dc870b1f7a0a0c517ce6928222c8a429c0391006106c21085e70506214a47acb1128222c32429c59b0b721c2c7de870d0da645dc429941116a523ce2cd8c0890a7166c2dc870d0da645dc7fa44218bda200a20dc41b10a60c4c4018039244a23d470f8421118f1004abd4421915e17b42cd85b90e261b8c210441b9006214c189859b01c600e42db88c7083620e42dc85e7007223cc4548c651367100461f48f398c2235e2008c3a91531c2c7de87130bfa22a23eed0a908920ea446b836725c5106e2f3859b0bda22bc2dc870d0e161f743738fbd15aa314c6278c4b11ae458c9998245188a106c8d147dd8bda179c38687130e161b9c2fe8fbd11ae1f7447989b3115314cc454933293672b9463f8a61193923ce6418cab2816328246bd35f215232e4a0b8e2a918f200c07180390bce166c2f68fc5193232542dc85330e2648fc2fe88a9886e49a2429c8030626179c0718fff0b3600e473192d1285a387c16d957b0bda3a3489188f29007214c97388530626038c0f28fff145e0ff4401827b1461214e429803911520a1c141883f080e0ff446b9225285a0b6c47148a990a620f420383fd2af6489447a82db1c3d214e2cd80e306263ffc01c89b30b721c3437386b90b6e0a0c13d920316322bbc46388af115211cc42983fd158a2cd41ce833327ea1c149b1851e90a72c541999163266e214c4e24b1996020ff45824aef8b3616e438686d315de0ff48bb8c2295df166c7e28d109367038c1898fff0b6e15c42cd803915de16e446388af0e161f741fe8add1366321a3eec70d0dce3ffc43a8c5d22c61f72577c59b15773f146124a6188e60e749a74a2b8ade44324d9c473269e0e7463b48c786325234463498784fa2f9a47cd0df15b5231e2f794a306ce4792416d48d10711f7699b8c610bca3192189c8c7105a0c4c07189871366261c2cd80390b721c2c7de88f907d617b43ee8b2e9367202c16d82872af60fd446e498791ee261c16d9584930f101c1fa8b268a2f37b46fa85171bb5244e03d8036905b0c4c01c882d050650b459483eb163123e647b85ed163e1f76a0885e70fb923de5158b1307e22c5a429c5e5164520b618980e3105a214c61b48f5807250b2429c5b70fcd20b6416859b007216e43858fbd0e1a1ae47e288530506346c66f8c228fcf02d43f348cb816a20045ac48c785060c4a429c8531a96101c663485387ea334c8e78ce2905b0a0c143883f07e22372189c313105a48941f58bf28843214c145842115c920b646588c7105a0c4c01c82db2af60b742cd85b90e2617f473185e725a23a34479c53322a923c61cf8c30919717b441648c78626261a429c8b11226510c487482d862620b41459277246d21361458904905b2b741f88ad89003092c0ed866b9d7209e2210c94528862b821b9c167221645ec7fe43138626038c2cd80390b721c34385866b0dce3ef4210880b10020dcc0b385b7178e02741f58ad904fa4c845f5818d0bce4e6c1678c751ebe31b2400c80b0b3616e438986e30b6e0dcc4058167178e02bc40093e89017059c05a82db0276445c73f44218626038c01c859b0b721c3436986b90842166c2dc870d0da645dc4d9442182ce3ff405a90e50732050409d810b22ee31e47e18421189210dc1ad81e286270c4ca8e48039196290a400d48d254a31844c584fd28863172189c59b01c600e47d88313256d1f461d1940d23b50c4e9e786d30d7245dc16b82db18923214635914f18f1038e071884d01c610149668313081a038c2b0828301c630e445b82db193645fc649431387f2038c5b28c6e81c70c4c071882c8627038c20283130fa22e2414388f28fa30c4c20680e30fa2200416d88f090030b6c5c247d18626102c20683f901c600e43e888011006179c4058ba129b62eaa405c5e7116e29447e288f890070a1c47b480187f20a1c47a47d197162e145c78b910bce0b5c45b8b8714c22ea48b38b8c8627102c202840d07f2038c01c83130fa2038c53247d181c610343e882db14ad1f4601c80e307f21034202840b06261f442f387f585061484a6d8ab68fa32f245de8b9f116e45fc5e5431397162e145c48b8f0bce236c52882db1f8a2e42071c0e310a60c4c3e888c68627214c18980e30b3600e446385b90e163ef455d8aef0fea0a143fc85e710164abc297853b1b42200a3fac0e310a6231c142880103e21fd2577c1e504f64a2255dc31301c6233a463c85301c6461a429c4050626038c9f443138626038c8d091868fa30a1c14287d08627038c2cd80390b6e10342058aef1ec609ec2dc870b1f7a3ee490d82db0506231c16d85e7000e2aec57f831310a5486e07183f91ec60a0c1428a089f730b6c1428a589ec72bbc20680e305b6) (ReplayFast.packedGroup 6 0x2c646ae948b0bce358e439832b047e08a2439c2a51fa221cc66f4d5d8b6e353e13190c71632338c12080430451351e2db84771a36350e2f28cf096032c7c5808b17229221e638985fd0e1a1a5443c4d3f8212199405e426584ca01141144d3386f22bac5794d039a06101c9e34d25847e082a68dc0e325ce11dca4492008bb70d0c8cd952303ba007480c843521aa025c2ed4d1581c64b9ca78920099eb0eb467a4d03a7aa2c9a67ac5b1293647fa60bc477182d33ae2d99242997f3bc478a81b91e89303e1258cea90f31b846db833110f12a860ee8d7c946b12dc1b390d690f314bc86b46099bd23c547b28ef114c21822439cc0f16dd20d62db883510e628d485c947d10f1215642a8aa1080a32fa678d18f000d33ae8638b192a69339626790c70071338e86393f7065609041144cdfa0f23bc266dc03f1b851b160a986c4949b0774a43493d949a24f266cc707065d334e2a394669117222c199886c95333b746e981b91bc1293654c8ca915322932664c4770b5e151c90f4cc798a232941998c80890f3f74243485d8b62528c228885c998314c465ec333258d305e2d78547182e4164a9f4cb393220ff44c54ca18a620ccc1bd92c693930ccc4e44a4d8456293260bc54717f352e4a7349f78352305a04dc58d013527268b1957f288524565dc8bc107ce2f3247fc9f713b627241f389bc914b23fc48a828117f1228645088a49933120c170485d86ce2172642c1dd29dd304e2c285d10a4d23fe143827b11fd3046ac883eb07fa3042324c5970b361922148c29118264df2641c54108fa4fea57bcfe9271d108e2118fac946b2bdca38495786ce255a13fc27f1469229e0318cc29143228429a88a684ff09fc1428bf898b30eac9b24bc398b24a34699467f8942127c7914291983a323c1488bce853b0a745e145bf8b42172c33f8722853b381414e85bf17d531666a1925b1a7d30ee6a085331a8921464288d40981f2e0c2008ba1981e3ecc149829716e523266818ba0851b23241464c378a862a9a617c30506da29ba425d58f10950d061a0852c96c333046eb8b610872357a528ca510b710b1616283e0984b14cc6004c09873a160a28bc51722b52f561b6901b07bd0c06180937a9793474c09e4805900a00641a5477b9dca1dec00e4bc786ce2ed61b790d6975311f49c449d980320b8a4d8c9d906ee0dfc4d849d993b20de44d64ba199e632cc1bd8cda97171504a6a8f331c1d2c66a5c84b928cd28be299954490c72c646e743f787ee218a43fca2f10fd0fde73783f696fb038473a4b41968212842518f7496833c5c24f8f2096333c5c1868f1a95df4c4c2944abb954e41bc9894aa7a14614a20d1c4990345145e55381bf0a2d2a9e79c93411ea12a8e00c80b8945f33ac5174a8580ee0592456c58b0b0e22b2532c53322a10fde1fb840907de22121fbc89707ee354a530d1ad235528c616e839692130f2c7ba48f391e62422517d29319e926ce1bb8d08921335446c384411ac523ce6a38d5d1ac523867ba8f2109463e2246bc8d7199232f41f38cd691af235c92983e91a9d235e68a8d2490ff3394678484199b22df465f47e7881a0fd443f4373816a0dca3eec2bd08691486aad916113a605ec15e861f152a40a20a6c8410816101462c40e3829a038c6b243138a6614ec5eb40e3829a349c0a688d70a42038c0a6831305b21f9a189c14d0a420c4c47085e701c61f7445787e794ae10043f347dd829a242418988e1007229442dc870d0dce1f74479828315662a8c557940b155123ce47993928fbb42a49af87dd066232e414193c4921317b418948f3970e0ccc5c648e181c605344708283154e0fac55248e197120fac5c5480b9ffe202a290c039029a148418947f585062ada290c5210bce1fd4a6d8b9a8fcf29945c440e381c6053418988d70b6e3ffc3f348d79d424842189c14d06263a84189814d11ae0a0c54248d78626038c7ff814d0d530a0c55383f115550c4e0a680e3153e49ec5c783fd17123ffc1f88b8a829b0534189942e8ae31b4c354848b083715f41db414d829a0c4c950414d829a0c4c5b2414d862615c40a680e30bce329c7ff8c5f0836328c2cd803911ae16e4389870b0bfa3ef42008c39115e326c71f95952575235e18980e3029a3ffc62f8c930626166c01c85610b72226e386883d8da655dca4c45718626038c2b8814d862631bc1f88c8901c616dc3f3814c883717b418980e3083615c67ff905b18bd106e1898c6f0bda0c4c1f88c88862715c420d831305ba20f444d48c7957e0ff4562489b8b3600e42dc82830e163ef444d85e705b228bc97c9411261d226e14185b705b2480a189c3130b3630bc2b84313862620f42b8803901c6166c2dc82831f8a3ffc3858fbd16a62f54a0885e716ad20f62db841b107a46cc44d85709153010c6e7489b915217b444d48a985ba489241ec03901c60c4c2b8883d11e5226e1fe883e907b166c1418fc50bda3ffc5ea45718836226c16e857105b2231c912457181c6106c44d883d007215c42f382dd0b3616e4470859b0b72235c45482d91365235e16c88d691c331844548c648ae3106c44d85b705ba0b642b8489b8072238441e80e30072226c2f3859b0b723f1464a88a91931226e07183130072166c44d8fc507fa321244dcfff2706316a41ec5ed1136106c16e85b72366)) (q (ReplayFast.packedGroup 6 0x509c7a747cf919a118c3e78ce6919f44241448a2c919b00cc23588cd08c700cc4678391287a12242db85130902090413181a51e9e3be40b38ecb07220354091846300863e146f9946f205600d2467c0330902038c0f188cf06e24742467c48101c600cc2f385650ffb0aa45e7444d891200cc1c882a107ea1034240846908c61ff47e7871f17910f7624482a1081a0fd401984810ffa436c1d0844d20e604dc23383dd06b91136226846a8ffb51a43fe47cf81c600cc24085e7059615949cf87cf25fd2336019844d119d231e1148c2091830774aba47fb83c24e3a3e7c391026645aa1fbc11304f1053623581410e52016e1b88526806716dc2448ccb090216dc244803300b644747f3908307ee0b5c0a6828312e10fde15883f7074217bc2d890068c93197c3e7405b80b600cc240848905ae0a84206840729c6099202dc7fb006712041a681230b6e122406a82630c9207b402e8033076a02d47ff82d7027e445c2898e811c62395489780832116016a019c0e3006616e438686d30902192402e88c7256236f2324c5b704c6120424481a5182a3ffc16b82a10a26340c20388c11df100ce2db85950b36192457a803318222332463cd2b07fa4bec97688c69a57499493088c6982b28ec1fe93e8962f2c5c2c58c149a1f044c057813a998b114c6624ce3a106401a667d1612ab605ec0d04cafa3a214a40f0801c962f0d0ca2b47fb8b6e1fec144897192e210142058b16982b466c1b8931e979f305454a4baba3a6032c1268274919b2f3c466840705ae2eaa47acf8f094e3c9a240c8f509024804071901711ea134c49648f581c622ec47a92e7240230660ef854b067e14aa47ac8bb01c623d490092d125ce4a6c0ef8341190637241478c1899074b9c2978535286a24b260bc28b050623ba51aca9f050e234247ac5e525ce17b460b8a3505064b9c2f68c17117628d4900923701c6307414792d10e3a10ec47a4c1d83be0d0460cd39f218928d690685b90e163ef490092d101c6306408e80e315b628d454f4c1981c6047456e4c1781c622ec9738c0b240130560f093b8982311f42a394e505fa52e496f4c0f8a5e50d2405d19d10164592605c3432a4a4e342c594b2980f077c9c74917a206467c36848bb91760a0c45d80e3023b0a1c08e48bb91760a2c90288bb0516038c60588bb1a2a06345749009264a48046668ae08ad3091c2b448bb917634540c680e3122e402448792e7199a480245dcd15031a22ec01c8c06917734540c690091816139427688bb121e4b9c9199200981734540c68c07a06a425c3864bfd83522d3a4bfc4f312fd2f9e220943e978b1bcc61f4bbb8a6a2de2260c4c1065d2ebe5a683fd164512a695d83c10951184e2378612973b3a7ca364b7989ae367a2ccc5011905120e1de85988683120c1a04b01865634aa550c193212d29562cd8bba946b2e748ce828f0a5e4822519c53522a928b651684e514a928b649a84f3151d28a60c98a148bf308442fc49bb8322064c8ec497d868e062245fc16727ad221e7ff92e690f3187c519466380ea198a439c27b15a921968aa9335101714bc99547d58faa0fe41fa88648fab333c443477182d21134235836526ad18265e1840110fd17c6a8e828514d1132e195849a86171f542068cae84cb340c7ff93d31039097e0718d1b0616097c23b82d504ca22fc5268d1c8617038c12f8d1b19ca16dc8638477099617c4a458a4d10160c2c019877115e90c2e18588cd206a182443c8b788c132eb41fe8bae8be3097c45f85b71a36202c2f890c70b6e098c58c860919c63082304cb190c12144241ac2cf1529182623b8a3526a917c612f84cb119a339481a870b1f7a097c26585f10b6e346c405860908ee303c41a939b059e2a54147923b0e3a2f2c21d8bc4906b16dc019460995660a2451445f18996431c12f8d1b0b6e202c2f785b7006620d457a44cb84be16dc2f684cb10e65672265c56504be522c693425f81c6346c265948b0be2097c2cd8ce50b6e16e4405897d145a09f4304497d92b2252443c89508c1325f443c89748be3038c26585e704be166c67285b7291616e43858fbd054a11dc86381ed0912098c58c8d0f0be25144297852706ce0d7c7e8860890834b94a5544cb84be3082132c2d51a3a11dc607425f81c6097c5808d1b0b6e431c58c8265218e16dc16d851108ee28d49aa85ee84bf097c07144439e0e06e479b425f84be350c68d8b01099616dc86384772916293443982631082110c60b8aa10a2209ec8af831f19ea5472420c9bb10823edc8af832b0192360a550cbfd18221dc68af831f19e9110e13e859b22921c2c3398fbd0e2617f41228ce5180e2ff460888792736457c1de8c150ee2302c60e8c19010210140d492bb239638fc12e8443053e0df48134873a916431c58c85e704c6358a12fc0e31602350c672859b0b721c2c7de825f099616dc863948b0bde21cc13e828317ce21e45f7487390823edc41ac31f23c9097e68d85b70bce038c1318aa1218e2c64a4588732736457c195825f25ca20d423391e69a87038c2db8d4f1603346c2db80e3101711dc6a144cb81c6346c2db90c71a8e132c16d851104ca305c2f74265a18e0b6c58c880b047e0992265cd470b6e098c8638b190b3633946ae8b0107fa480c56e939b19c62d14a4584cb158935762db8263218e) (q (ReplayFast.packedGroup 6 0xfc6e78b7d01ce3692331c1ed0cc536b603a8eaf00a936ae06a80e9007e373a6d3c34f07011bc61e386f09b4b41cc7254d9d88be03a482a95169af73ae47474cf786d23c62661c0092a2d000e01486a10d3a181469a8003006d067e0cf8f0898270dbc78b4c038246049c747808b238127562ff81ae93870174a7c8375258923061b4836313a522ce08b89ec90972c5c0f247e5a40e14249ed45db834a09047774469847e083204fc8b31296027c3f2415982b236720adc15b10950cfe19f910b261a022c2348cf72ab511a6169842c867f0cfc60185db015e11a40b645db85a610b4460801c867f0b4c02e813f180611a44e18477291627542f785db1986446c04c8591067e304a234cc0300ba11a48b549d580ba04fc60182dd138611dc2f582d913aa024404c8097008616442d685bd020a17da601c05d05a6300c09f8cf1085a044c814916119ef270c11f4cf1aace4472601cc0305a602bc6a38cf10a0a46ca678cc0305a602bc4ea4caf88d23f8a601c16d08d205b42f389c3047e0aa429049d5885a44724e1c5e9236526de0ed81e103e12696a46800687130e247f148b9a18a077c2c68aee8ff7168421d935a8d5b0e244e9441b89221ab420d47eb917217144ea89c307e60f9c3f589b7134a4f3c3e787fa934b27544e18c0307de2692601c2d707ce26da5f1c59f0a6635ea484cf8712123a0a5eac5a50b3a2f8a57ec81f1052223441243ed87da0f9c40e4a81883211523bdd04919e1091e123824912810c06180877a84cb16dc132920293ff16ac94849e3a972519a4f0c39f0882427a4e6c5a104b24d1c801457b874216b41dd8bd52a6d130e23a84fb0b56402c6c744b58072507a1a4c34915fa48021a4c57b0b1e178c1a484b5271e076c7d489ff0b16161c17d8503098526be6a8823113811fee4f389af13c2278c4ea8fa3139912d625a85eb03ca05aa25ac3490bc6162c3c587fb096a162c3e8c50318064a8a25ac5eb0bd21f44021839728720e841d184b5034a090422a8caf15023082657cf5b062e3792540cd6315020ddc70081c51e012a06115822707de322a3fdc3a70b1632ba1a4c5eb0bc60e941d1858f1f6a1fec384834925fe4ee4ab281e493ff0e943e882e093a32a0411389d08fa3161c2c584fb1b1e0e9c2c792292975046e1af82bd02360d2c863836b253a3b7c2ba411b86be4d2c4ff8369057a046c9728239085b066c00e411b857a046ca7b9200823727fc3e8842d25e2046a216c42d06d24c040c490e72a6615ac553442d93fe10b40cd8238885b1f442168c2693ff126c15e847b0fa210b41b490c719ee53cc03089ff04711f461b487d10862439c1d892a5047116d62f485b49aeb01dc01e4c1b9836072e6ba81cb03863c326bacddf03823742522c02f009e17ca4f5cefd1243402c79248bf8aaa12840e089ea8fb722fca848adf031e29120adc0d50fb6563c0ad8c8682b324840ad81591915280e6ba80e2914f43941dd83a7114d24ae501892a9b3f0dac82c4d75a9aa12246cf8501006641ec6ba4d9f8a8253547078d7503024e82159c50117150abe15782b3055a3b42157cebf055e3d6225ad303051212d26c3d0d90b1a54922eec4e925890d06605847728e6077c1a093b9273e43646038fbb0bb9359605a816702810f5e26b846f09590f4e1e783d71fb90f361e983cd1fb92a667fe85870b85213e05f8e46900f18ac34283cb1b9a46e21d9c3b31fb91fde42788070fed29b66b28a6d1b0e06e454c83c71b5d361e6e283c71b5929b676e81c5037e39aa06dce4114da036c0728daa94db39046d28da6900f08c4113880691332264118822b14792266536822718c120be44c882f052e211a427c22b044e213a6b2cd65078e39b47398db09b073a1474446538ca637ea4e3cd63125e263411689c69ac7358c8a18c709acb2a647744d6384624572531ce571c99246e0b6814086ef246c1bb83791511246e48d8a629abb0b7412f493586e241923f8c7f1044e40123f8c935045a278a3efc7f10fbe08b43f14d4f83b64e626a3d20700392bd67ee8af493730b544dc4d4386ce4322695c4db1465340e23b8aee871b0e341ae461d8a6a18721c8c2d70721280e0c98191140526861f383fb134128a69c08a10942b08c41138a14927315840c989389277340c514893a9a0706440ca8958912743b444949398ac2065449c4a2d945a1f7c0c987f2846b134437e9130843313448818535294a440436886d304323ef437c92bb0ab6157421f823499e7495c6c64ce785a23472668d0251b19327e9b88b4a96bb327c1418b5c999743dc6314bc999520a0c5b349b39696482c59048c9919236144d98cf295eb061ca774a2d832a512a132c26508164f42466c59519a122fe2448f3a90ab4a2c2b045778aee43f23fcc1db27bd1f3e7fe85738b1629347da44a98a92539a231c6df0e4212a2226cfb502ed0e4605a88be829b301c2c6878a806712041c88033091205342b98cce829b0e44240814d01c50f7611c88c68723120407180330bca15941548bcf0a864742019c481091200cc11f8cce829b0cfc4e94033806612042db8463029a0e4422680b51ffe3ff41d3804304c621ea0a6c48908c61204019814d05ae0f720a6c0e302ce02d416b8ffd0b160532231c241006616dc244846304ce1f3c1c882a10a261fe4a1e88550802) (ReplayFast.packedGroup 6 0x3f4c73a83c3077e08846e7832101ee0f8c43e422187860c1c5be822104723c5c1e2c31f1e3d0efe1e1815316fa18ac3609549088e3a3c20c8ab0847301ec22c86010d3a1abc01e838709e61052110c07b02a6000440391e880073c6c22c8437004e0c1c1608b7d00fa000c73a83c3044221f421383e31d1e0c7c19082392a91088673a83c302ae116421b830716fa041c190832b1e2e0f8c78f880713821abc20a869d09e6030a001c1491e3601f422c8027060e2df48308dcf0052000c06183810aa20d340308e210092007c58e8d9d0c02023c69a4003829201f45be86a10d46000c3028643163a00f4a678a851c42088476d90371e1507a66e78b7d0c0a07a21dbc07d08ba201c31e88c48473373c5be86310c0e07a658e803d1c421fa40b0d0391b85023e1128035847e3c2a013c0271e2e023c0b08f1d078200d20b0c2c1011e485c2f185f7004e3c5c04e843706c63c6c1848b6310d20f1c1e283bf1b9e39d403d80eb1d6a117c1b48371196e1e5c66e8f191e420edc2f482b70d4e46047de85350a7217340a3902e811f0ef404780271e2e0b045be80431b9e0c440b0834d03d218c411c8f1b097601ec75a86090d1a182c58e950d1c4118261a680271e2e0b045be947b05da3c6400490e9006e388430183350c1e3a3c02a808702463f4c73a44bb86223854350902d0c0a330c176423996fa0d6c1ab8e211b9a3c620b0c0271e2e0c441608b7d05be0af478c8dcd28f638843458acb00c204d43218eb502463a3ca3781431e3a42041b18f1a8223408ca3d408f804e3c5c1608b7d011e02240458fef1cea3a3c1a6814b02220ef404386350c5e18c4352864107c216b490181e91b9e010475a8e151e360d6c710812700e205820f4c60716fa0c448c48b1d1e360d6c7104111811239d40138f17078e00d65b183111151009e160871b05760b7c1a6885b1d1e009c05e8017010202340448e75006a11d477281390b56485a01ac14b05762df41b3830506da0dbc5e38f19077a3c74043841d0c5a18e43488111067209ac0f5915a804f0b0438d82bb05be0cfc01392f1015e011c00b82c10e360aec16f833f16fa00d424a84771b8607940f4836706de456c3f74035811e023438d82bb05be04e424d84bb06de0c144ab8f2123fe16b4a9e86091b29009e160871b05760b7c00e8043067e22441b78f2102e2122411c8dcf1db60d345be8f0b045200d4013860b1c421a941ad905f1e3522467d78f1f0086373c18d82390fd2267c4d183fd134252c44d5485b8582022c05e82c105760b7c09a94fc889f022c99c80ba866b022c09880bc85832df41608f1b066a21b4227885b016a2462447c3c31105113e2278f1705823c6c442c45911070db478e486d862e22a2227c2c11e36220c227886d07420ef41608f1b06120ba419a8e7507c60f8421b85b10de2373c0208eb508be12f45798cdd173e0a7c12289cc8de32df48c486f10c623ad40438ab11d1d113e43682e9110a113c1f1488585823c6c441c88308be3ad4075816c910721b41de82c11e360c2419a83b516fa216c20880ed0c8e46246e7486d85823c6c184833516c60f1c8488e7490d30f1c43580ed1ce90cd64348335060e0b0478d83b516fa0b5c1dc832b063e373c78b88671c422b2c0308eb51ffa117c435887c90cf2df458e860b0d4a219c1e083c71e3a39d430c8eb51c2a0d3c67b486796fa219a434c335060e0b0478d83b516fa0ef41d0831f1e2e21a47fe80b3238e373c8c486310c8e104422f8eb502623a3c04380cb1ce921a61608335063e3c5c16b83bd060e3c6c1da8b7d00c238841958dcf10cf46246e686471e321044209c459079b0da478e4335860e0b0478d83b516fa0cd405a886705ae0184710886905ee2d641e686470c0e2c741908dce879b0ef45be84110826116468a83cd1e3921a678d80b505ae0184710807529620e8478f8307076a2df478b832f05b603dc0768eb51cea1b0c22f807329861544347886890cf0cd405a8f1f060e0b0478d83b516fa219c78b832f05ae0b6c03080f701da388475a8e7500ea117c1e394c31a96270434784e910d31a841c34867866a02d4190816b23cd0cd678f82c11e362df416b82db10d2219c190833510da220c22f816d1d69220e447889709ca22ec501889490db3c7c5be947713323c74ab183c31ce90cd62f1833528ee350a433cf1f05823c6c5be8f1710d6219c43e837b110617a44428999238600e2435c3c72ac639d20b4c1691d6921a6a5882c105ae0b6c78f8f1b16fa00fc19793fd10d20d9c78c834f1c422b2c75a845f111e2244269889690d321a443684d310d5374e8468e74866b2df422a85931e390b061af82c10652373c183833506c23c5c1da8f191b5e0adc5be83c122f2373475a856d95963882160c33506c20e5c1af8365058215b478f85e9098e2d0401c8b5c9ba303b47e54dcd86221a0a6e4c0871d1d371618883c70d07417458e43359b8a0d341da835b05ae0d5c78c833501ee3ad41b08f170d060c3e1878db19fa23c7a341cf17056e2df46d843359c422df46e783611e2e0c4415b86f3163a1804342868305da0cd41de83c10832115478e4dc5876a05b475a8fcb06ae373c78c8dc506c23c5a6e2cb7d06220adc6d8d1791b5f0d8c78e4999910226644424dab8e0e3ad26d2c5e923012df66d58eb501aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeca047c0091e2e03ac11c830906ea0014001845716fa023c6e7807b02c207a41c08e211e320d3458e82df05ca181c19786470932345420a83c107990a6e74788231d69023e0048f170612000c22b8b7d20c200fc07b8e751d6a0f1c25e814500fa2d442f683b30c7a023c8d442398612001415e8aa31e3203b435081e91b9e010c07b82cb1d6a01841e28e1483d3000c22b807b02c20f141c040ed86120014001845716fa40b4302947b077a0f041e388691e3a39d46e78619163a3ad411c8e2081d70ed478b8309000a000c22b8b7d01d603b46e7807b05361a84302868f03d22c74a6784171c423b6c2db806109320b5c7f2429b861205844338e2081db0ed478b83090006115c5be886916c6104419586af1e3e1a14a3d82f11e320dac5a040eb876a3c5c18483750006115c5be83bd08221abc342947b1e320da4036d21d08d50026002800308ae2df407580091b9e0c840238041017a03b41da8e75111e0d8478d846b10da10445b186af089218ac75c8dc8801301b40048e2105360d3c1b38f1885372df418b8b1d0c161a94037800308ae0e02004c00516fa017c030863306b20d3478d8f192a26373c03d831702c21a8434f86050d22533c01b803d1db6002481b8201066e0dbc28b40eb800a000c22b8b7d010202240458e751d1e052c0758e2100c218cc78d8137111e031431a86a51152058600286331e360184001845700f60c5c110413796fa0c1c190831f1b9e3c7c03d82210d42181401e816110b103ae0448e7501163a3c5be80eb060e0c846e78b1d0c0218acaa4888281d7022473a808b1d1e052c040800308ae2df444780c50c5e18c4320860710463ad40208dcf163a0c5c036c3611e3500160028e21026e3ad409a8e8f0286048c00180eb06c201b4111cfcd1b9d01b678b845716fa01dc0b186410c8618140368edb0622533a036c71f10ee0804785806d1e1103ae0028e21026e3ad409a8e8f0286012c091800308ae2df478d807d02c6190432286050d4a03ac78b802f203a0a6c6e788631aea533c110838704463b6c5d98f0a85373c6c0758f17000a388409b8eb50006115c5be812300fa0b02075c0eb2a26373a075c0051c4204dc75a81351d1e050c001845716fa048c78d807d02c6191435286410c0a00c40758d75299e3b6c2f685eb04422ecc3f4831f277508861a6838081d70c5c78d40058006048c22b80051b9e03ac75a829b1e360c5c0378b7d163a08843038f1d0c86554a14dc0eb1d6a00146e7812316fa0d8478b8311163a181c321946f1b5d03ae0028123000604c474780eb20e639d2086cf1b062e373a075cb7d029603ac2328f1d2a9218b431c94cb083a0d7c78c40eb9b9e01bc014804901d63c6c6e78b7d0c020c5c58e40eb82962df431586370c2e4084086829b04d60a8c78a40059b56001478d800301d6048c22b8b7d02ae11ac1b68f1705830c2408890611ce904460a288c5078e0ecc31e4005800603ac091845716fa0ca46e88fcb008239d405a8eb5118a190431780051e2e113c4478dc8800b374473a812316fa000c22b80eb0652010475a88c50c8218bc31e8145005601241e380c5000a423c0f685ed06ca185c11e8f2104223c2a075c07500e23c6c75a81671f95030e58e806f213502e647b89b2804f425408340038006009c1838b7d06520c746e78f17017239d41e3835f1e321a0ca3d8e210d1618cc31881351b9102e6001835f1e320b04013800301d6022418e8f170652373c1838b7d018618cc05c8e210d060ef48f340c38582009c00180eb1d6a0c7478b8f190652373c18381231b5e0f04088946e80070b0478d80c308be3ad40758e751e36030c22f8eb500063c74013830716fa0efc78b83c7066a0cac6e786f12312106431880871d1e10ac78c90570d060d342b64335877e009c78d80c308be336475a40c38582030c0758e7500063c7419a83c7076f0db478b433581860b041df8f17076e052c19a8e8e878b0d3c71043bf8006220a1dbcf1b004e0c1c5be8001076618041db89131b9d0ede38380c39e36009c1838b7d1d6a030c190832b20c23c5c78f8e75078e05141d9869d16a254542a8803487671a1431582ed00260312061cf1b1d6a01f40018f1d004e0c1c5be8dcf018608e47108b1d0442182c3528c031b4e3c6211cc07d16fa017c030834d06b23c641c086a10d3e18143489517299e002476d833704020dc48ad40c39b9e3c6c75a807d00063c74013830716fa048c1108e21026a3a3c0a190810c86181ca678edb0186041ca6f422180fa2df458e86030c1e447c67b40c38112048c6e780031e3a3c6c013830705822df409a8e8f02864204320863f0c8a190c30286390d4a545c002810f08323f7c1b68f17065e462470a8499077a0d3459d81a507662ecc94f40039e36009c1838b7d08b2000c09182211cea41846e7807b04723ad40a4946f1a52030c3208645078218143528f17163a533c1c0831f1c423b6c1a68bb30fd108e616082211cea03ae04480eb0175030e22c830716fa0524a378d290c821914321868f0d4a462420a80c31e2e13cc1e242218006048c78d8459004e0c1c5be8153078608e46e782210c560efc0628eb5000a3c1211cc3c30182000c0918f1b08b210dc013830716fa0c8478b83e3076e21f407b8eb480073c6c22c8437004e0b045be80031d6a) (ReplayFast.packedGroup 6 0x392c5be863302663a3c0a590a11e163f346e7802100f20c441e3803707661802000c34d0006392c04180411e323c5c15b802f00123ad40278b7d069e38840308063238a048c747814b002201fc78581ff04063c2476d83c7000205d400a40118296000c72580831e2e010478c80110c5a18bc31c8a45021e107478e83711e42084410b8f0b03fe3c22008c14b0006392c78b8b7d237900265be80710292015478d801300fa11747108011069a018409181630c82030c03880551e36117403e80131c4200441a680610246018c047843702ae01040018e4b0576002417083b5219204ec02f8e7501ae0084454405f8cce02449cf8d1d085a353a008c08f002200a4454401180e2015478d845d00fa010478c8149009e000c7258b7d002204b480e401180aa004c71080711e36117403e814916fa004473a805f01860dbc7908211042e3c2c784810d2392154409183852846058a061c0551e363c5c18480411e320adc81680f705d9017e02a80131c4201c478d845d00fa052421b80410006392c5be86410d42058c0b2838502460494112805f1d1e3c2c0ff820301224b4c43c8703085d00460618f0b002203aa086c0550026388410b91bf1e1103ae0018e4b00aa01c478d845d00fa0e14350862f15f1030e0018e4b010601c402a8f1b08ba01f40208f190292013c5be85f91e42030c1c286a10c5e46e460940c38006392c041807100aa3c6c22e807d02922df4112816506de190478b862f2371023e0478f17060e01540098e2100e23c6c22e81490006392c1908dcf018604dc075408f860e01540098e2100e23c6c22e807d0292010478c8b7d056e0f04176868b205a190c350808f210103de1e0807081db428478540559f9a373c03b805500e1030e0109517205641c2047c12304420182038cf1d06c63c740208f190006392c5be8f1b002601f422f8e2106e23c840388dcf00420c5ca8b8d590c02182c2ab865d0d4a3c2c110806322662ecc0f68f091db605d492c40719e363c741b88f2100e20db478b80411e320adc6d88553223240b43508b5080e30c241db40138006392c095801280830d9c0618e2129d60da478e8f17078201040618e2116fa01c41af8f1b022211645b1832b1e3e0dac5a084c71102078c6a6404186d23c7419880411b9e01ec04740eb82460182061c35f0006392c0978012811f3c640018e4b1b9e00840148b7d06be3c6c18b8459006e356430086070c8e1b0434284591e322df41b3836b1e2e3c841e0855305e2129429a82ed082a14dc2dc844505721c5c2fd40558006392c0108b7d06be0d8478c8f1706220f0482e803680a7187c293401396fa004c0298dcf00aa3c2c04787e904da07b4093408f80aa3c2c0298dcf00262df424c810d0dfe07b40f9819e80ab014c06181ed01da08f2029c0031c9601540418e7501da3c6c0128fd11e3e010c80f83071d6a117c02985530ab23c84785836b1e32198c11d40539e3601540018e4b010639d402183211e2e407c0758eb4802703b476d801303da07ec11d8f0a80273c6c03a80031c9600940298611205a03dc78f808f00aa020c73a801316fa010c80f830706423ad478b845f211e0bbc0a48b4106e23c7207bcfd1011f03b404780c39b9e2df408686fe80ab03b478d80031c9600945be80f7057a044402a8dcf01862c7437f834d0c0607b431280ab076a0514047906905be1264197414586ce03da093c1f320923c22047c1ed0476023a02ad5131e3603dc08880031c9600945be8f1700aa02ac31486b506d23c741e084590821015678d80ed01ee0af402a834d076a0b7c19584131e3e049c2ac8034824f3c6c07b811100ea000c725802516fa0e1c35090850d3d015678d80f7022201d40018e4b004a015430a86a508260e02088c30906ce3c5a07bcf1b00ea000c725802516fa3c641a780550c22189c05580f71b9e4fb45be80031c96009478d8f19069e03dc6e7807500aa1854352838107ce3c3ca898f1681ef0c5c06140ed8aa23c6c03a80031c96009407680f71e320d3c02a86150d4a22141c240f786ce03b62a88f1b00ea000c72580251e2e0c246d6834f1e3203ac75a83691e363c5c184855116fa3c7422c8d59070e373c34e8807203e39d2075c0031c9600941848dad069e3c6403a8b7d08be2d44351864302c605241e6408f9b9e3b6c5be8f0b04525152038c00321b6000c0388359057a0b94aa6883106be3c6c030806316fa0da478e8459011e20cc1b3836b08ee0f8c79094671cc2412c30f93f704be032467a88a0811f3c741de80031c962df420c83a925ca10c4362842d219604cc73a84cb214d01c686d90e880830d7c78d4009869a0b7a002c0611c41000e002800316fa002478b808f1e3618cc71080eb1e3201046e78dcd077a0f044358f1d08ca479a020c0ed00123c5c0758005011e3c6c3198e210006115c5be83291ba2010473a8eb5078e01c40888b63024e42a46bd40ed80123c5c0478f1b0622088a075c08f1e36002478b8fcd1b9e0c440478f1b1f9a373c00286331c42002478b8b7d163a1804303862b0c86191c07583b5017a02240458e751d1e0f1c04340eb800a000c22b8b7d2986104473a83bd0782022430c8f1d23820a6a047c0091e2e00145be8309011e1a8434e860501da3c64a758e21163a373c830803f01ee39d475a83c7028a)) (q (ReplayFast.packedGroup 6 0x1582132c52f0a6a20846d082db10320fac40b423d84ca1c4c2fe823c84cb13c418382650bce40d4414423d902a0de4278856301d6204211dc2dd173908e619f80f0844b0b6440a422387464372110c53b10a652b495742179116228a108d22b1ded07ee7a88efb038a37d20fcd00d1bd107ce5a08b3283d317b40f4884b25cd06565128941124e06544b541eb83f2279c548818f16ad07a62f285ed067a42bc2f482a929ee0b2c168921683c7045c299944f1d620754198819faade09e20b4c9b7071105962a4943482c72acc0d4895882c316dc576825e826f32e408fc11f026e158423b9489280d055e09689c4828b0b6412f41378a2a038a08fc5b716a604dc5a489d700622b94559811f01c6179c2dc8b690e1a1c2c14b86d31f7a122c65c81df1c8904de4b7812da53604b45a48137165e3ffc2058824826f04b41f88b48825b05145a9812d1ade284c960929b07221f3c0a5412d828a2d4c09681371ffe22ea09bc137104a103445b9180829721242b04145826e04b412f8475028a436c2d982d514e504de096813704be051416d82d515f61034412959b0336501a0a2c2db258104de5ad917f16a504bea1a8030825b0b740198b528257022c09a80b6824f17a4413411b83520002088c2971019043e41393b5101904362f2882881ef038c2a094d51c1e03dc0bd819d03fa4bba07bc5b704d21f844089305103e13b477c8a2d246634ba078d1a1102103b613d880f162e1f4a075c2310fc1035e5f08bd90a622f72017c02f13e1030e6fa81bf1ea102ee98e8df4815714c41189246811f0f3c04a4087863e5132018c241034a00c4a03808f0512021c048c22d04562512047c031280e4fac0d282411842023c048808704622804521928107e220247ff8d628123023c9f59407006230840d2824104d23b9c11887f70816290a047c031280e3fec9f5808f0506179c9188a4e811f06940188c210482280450a808784c63b9a018d4070fb600c4038c231184100c6a0393eb00e230840188d910b362892018c37527d601c4a038ffb011e02446108191010202ac50685e703f240d47a1941f0a6a1c4c297893917b6196423e903d034e0744018808727fa0c5c4954087941a1f6c7fd940700e24fac043851281573fec610819127d6501c048837f06f624ac50282d71375024614187da811f1f6c1418c2101224fac7fd808f1ff606449f583f107d62834503839125cd02469f58ffb07ea24aa047c3f91459021e4928231010e36442ca85e703f1021e4928375090227f49a9870b1f7a021c5168405140e236c1fc8a08810f078c2f3843723f607e2040c94d03222822038c8cf27d5017e00a82d904be4fac00a82d9000a481c24d84750362097c65a82631b850016002803f09360c8481890ca808300148c783211bb2432c064803e800b0014020832122be0b64038900b106200542f2817b02fa098ca4082a50236017ca6e80e280e3001402092a506524d42002c497059e01048058831002a457c216807102f60c84294900b000901c680582cf008210b41908831002a00141b58a8c80bf2d745c1805e800b0904071826316ba24f40028f4f09463d1a02ac59717a9010601f8015201620c424b804100e20c8467a80c907c60da402d854f04c60152038c32116ba038c01f80c907c60da402d405580aa0012033cf2f1f56129c7cf40639e62128c7d04055a93e2382020c03f0642402c418801501920f8c02a804080bf53447b4405586d2150c86b404181c62d74131900b000a527c1b888e0806b2e0c760402f8a6a14cc4f44015a96216b417c802f002a529a017c2db296200bc01a92a51faa0b6403192e0806b03ec05d402f85f20b6ca5885eb006a0f8c020802f01de02ea020c0f302d900be17c802f006b0d8c197402f85f20cbc16c836525564ab41f1849b254a163c1d4806306be050486b92d31fd60b6403181411185005606482608027263c004c283129d000e18f95568003000c72580051b9e00840008b7d06c20dbc78d836d1e423c7422c8d590aa2155c01a4005aa2600060048eb50002004c00280f11f95001678b8dcf0622000c7258013000a010478c8f1716fa51ec346860b1e2201e407640138026002475a8001060e381c431401380123ad478d8001002a01ec009401580823c640028f1728f61a3430580091d6a00040018e4b16fa3c44009d01f1b9d00160048eb5002605ac78b83c11e3a004c0048eb50002115c2328f1b061200146e780f1002900160208f190006392c5be802100f600dc30586a507020d341a78004802b00240b44013877a004c78b83c11e3a00540918001008202540699117010210d41e08f1d1b9e0c440018e4b00420ef45be845506c6178c78d807b006e180c31280ab07ce0fac64f40158012119c75a401380123ad480f80019e2e39d41e38000802309bc0f5400180823c6478b8e750002004ca3d830700860042009c0031c96020c0208f19056e2df4343868b0d2218c419b91b9010e519478e8e8f1e2a0dc488a915a802339d478b80411e32000c7258b7d1b9e00846e98013002251ea009cdcf06223c5a008c68b0d1a18c4305806725b9000673a80011e363c5c0088e2106c63c740a980131b9e0f1c0018e4b00823c645be92dd0c6a1a34187947a8027010478c8b7d1b89004673a80011e363c5c0048eb50006) (ReplayFast.packedGroup 6 0x498c9129145116611b42be880b18ad027e04f80a1014622aa252c889045203b607680ea892f09ec4bb41278bd6049a232c4b913a9118e580939a889f0da44be444789b639ea222c13716cd10ae2a4951e884f11dc64c42c587560b1220bc46f0d110c0623a9207060233aa20acccd2092334a209c24b253d104697d814a87ff2f2c6bf8297190d0fd61418c8687db4f2c5e6438588e6451a1c0c5fd0d321b5c245846d10c90ae615c8238829725441c08b4307da15840a58b4907ea2d342998add046213a42ae8aab0dee3ef4a08438195ba0fd41f6814b169215845a6883f07022d1451d8951046212d45a584fb070a0054952831907fd0e161c08b4502962d241f6856115ba254411883f5169a12d45a584fb070a2c145798d33072e13d411f8f5c87ff0fb42b08385160a2cd419983f5169a052c5a48b272606443ca6943f58bc60fb40718b4a87db4c641c28b0507da2d0c1c08b4508fa28ec0a58b4915ba1e2ca92852f0662254427482310aba477437c818d0d2a40cc6de43ed95ba28eca4583cc870b0e144a843dfa8224abc1e2cc0f0ac10e161c2814b169213d42748af305b22d0a1c2c38516860f140198b4a878b178c1e243cf8dfa4aba1e2cb4d15ba052c5a48a3b078a158441f833f13862d0a1e2c3c50a5e052c5a48add147620fc19f911d168625440c6823123b90f161c08b45147650d498c43bf89f22e2a0a5ca3b07022d140a5923326310cf6a6a82b321cd052e0a585e9240617a456e833d1686179419d883e867b17a45a58381168a2b74501883e82970cf45a185e5169a17a40a58b4a867b0e045a285011476481c19e8421164d0cf616d8fc707d60cf21c0c381077e2d2c4a884dd0bd22d221dfc4e112a10e0624e8add07022d341df8b4b25661c2c7de8aab255e14bc1e283cd84f608921e2ca3b029a038a1dfc381169a2b742f48b49077e46c455543bf8e4a17f42f48b4907022d3456e8a3b19a22d0c1df8af314662c1419f9274877f2b741c085e9169233445a18a3b0a12481c41f9319076f0aa441a43b38da636321c0c3810bca2d221c2ca3b067e48d21a0c33f06810e062f18b4b26320e045a1859715ba28ec4a882311f1a44942b0852f28e50e062f1917f16950cf62f48b4a86770b6c0034337a9f64c8a19aca9b13f10c3e115822d13390b2e3fb87de858329ac6c742a393e200bc4fa426d89d2064c249906704a5099626e8f4e847b061c104423b84ba19cc36842399b1a1b4c37c86d11f7a14d491d888d257646c4a54855c844b2b141418bee824f178c14841118a6a13647a140f1967e03c4598410daabe2d9a07bc54b120103c61368b0e81db0a0c3f140eb81e22044076882701d6207c11c87d281db178c07640f181da03c4086881e81e303c4093882481e303b407880ed0bce08f44b840ed81da209c07b822501db0b0411d85ad01da0e8409388251052099440a837b0222207c16d8813054620842ce861d086e10ec19d83df10360d9c6e342a384c227fa132c0ed0476049c412882905ae0b74409881f06fe044211dc0ed024e209411d85eb103a0dfc1bd881305ae205211dc0ed0476207c16d82ca8477049c412882904762234410423b8476140c165423b824e20943f084e9105220642cf85ab0bd652f47f9852f26b642cc2b0410f89ce14d430994090ab503de075881f01da049c11e882481db043c40f80eb104e17ac087881f01da20540938825105220741bd888d104203dc8f0410f84762e7408783fe84771f840938825102208c4414823b104e0994a0e423b802a0c3a076c0ed0476396c413423b861e03b6093882510520894151823b05b2207c3f085eb103a2044076881b087634dc410850304c23f6a11dc7e1054608940938825002a207c274823a854755c4112423b9052049c412856104761fcc4e182a2847720a40938825142e1f8200ac509002908961a6882701d6207c112823a861f17ac187429b8bd2001a093c29b1026049c20385ed10390a6e2f4882701d6207c2f6829a861f205c1f6881885df11bc2688d8d0da6118a165c5eb1f4e2072088c111058317ac40e41118582206c1d0843b29b2208415183bb0166348c2f58813091216b42a88111072e42ac17082bb008a2982160d0e50b5a12242e2855115fa2084160881309ce4b142b0847d027202dc08888ed23c10b0657e88b71041044624485c50aa20b4416b881309ce2bf496288210ac22ea49cf91e0821f17ac413410d81d603c62f1882681d716dc07582c1022220a2075c0f101d6209408685b7021d03ae2db80e300662054075882901e2043e08791e081d7209c2728811059620842f38597103a0dec0758d908597209c40882cb103647843e991a11166038a165c5e7103a0dec41384e510220b2c07191e1286a4682165c52f0a8e15842388cbc8223178c08842c1904e052e2ca814a8223038c413410f904e2044087917f1041043e0ef923329ce2094297810e81ef044407b882482231f8440f84e9102208c408885610a661574097c8030df104463f0881f09d2204411885510222511c2ae881d0a5e17ac09741118df21bdc3698fbd2342077c0888e45091503de07b8813024e207c1a685950802052c40b92331406069468a40f78a0203dc09342b996f243fc7d2423d847a0a8e3e98810847b08f416d881285370b6c4b8426da9a6))) (q (q (ReplayFast.packedGroup 6 0xcde17980a10a020a0c1fe8b1a85e702842408057006a236c8bf8283142102862408057014200d446d917f148d028606380a1191e0ff463240a181c6015c1798fc7147a0284179859501c6166462e846f15ae41ac65942f381c645fc17983fd190e166464542f389ca0ff481a870d107a052a14fc27b1809054e13d8b70818f038c60880c7029645fc1fa40c781c6031c2f280271822054c14a827d0bca0a7c1fe80e3091216dc9f38c610ada2fa462e837b201236fc6c8429f8bca0a0c14ac0e30b6e24a4222945906f60ff46c88b1b15ae087c804818d04f6473455f415381c600cc06385e51822054c56a8b092012063413d8abd04cf08fc8e64153818e009c019828307fa3102063c0e3182245fc5ed405780ae031c0a98fff0512052c20580ea849f13b427291a4847b0a0c645415383da0a249d2814a818f07b460a405783da4b9a029c2870e5500ae01a90db008e0b7416a802b08ee014c058877080a710b4642801c8057011c086953905aa436c01a8eb901c60aa49d588a4804b0d847628e671d92054c72380830056386c0128ec700ea186c1a780570c2218bc96e80c700a60aa47f84053853e0a5462940478c2a00d686d8027021a3ffc09a804700a600d411e8b6f081a0a6211ec2a504ce37a48f084df01d241cc760403584ce47841528b831bd2137c07490730069014e1d080b300a63ffc08682f90576518c2c492fe82bf168453241359ffe15ea029cfff0742474c86d80b3026a014c2d683e105760074803823c8263038c68f40b7833635b2029c05321b604c47ff91d31dc1014e029810d0bdd014e86d813501663ffc0868027074202dc32580470bd220e42b5856f02be038c8518aa703ba014a0afc261196a370c0fe81a119c605f42d9938f134e0a945c18f68816f436c09a820b016601ec00e85e9004e3ffc05b90828257060c2a1410d804e179c08682f31ffe093c095891b00ba07fc213948682570e1c1798fff021a057c19b85b1074202cc095801d200e27ea1c3c2f3021a057c19b838701660f4c00e43879ffe179c9ae424f85e63ffc2f3810d02be0cdc12783d3003a02cc9ae424f870e04340af83370b62009c2139587274e025c127842d03ba08121c3c2f30b620e84aad833f20fd0bce900815f821a306408681df02be436413b858d0bad057e086815f042f1634a44415f82be044c08685b10bed057e2d883a1021a53c47ee815f23c6309ca51415f821a077c01383a1077619ac83182e10b1a0af4a92410d8bc601b207fc2b705e501b607192d91ffe217496c8fff0bce05b42d883a100da0d8c1b083da80db4b642f28fff0bce16c401383a100da23242d8880504ce3b1c10b8f77198e057c64f406d874201749f2835c804f009c45b806c80f74134105406d890e0b6c036810d0c1e038c25e406d81fe17b42f390db090e009c13382d7076a01b4307861880db115c18383bd01c636542a78b5d081e1abc34786850d4201b49b48f7d28f63dd418f831d06423e247c18df509a201ec1c3406da15211241af836700d9186616d8614821b0b6c243861481ff121c16d810d01fe08bc16d83a1077652dc05984bd0c32038a07fc10d090e0b3430b8625296e179407f8d1e8c4b121c30b92d8806b0a9401a461983ba30da30bc48101c6183e1e994b6821b121c16682db05ae0e8430a83bb0166007430782830296043430b8b54821b111430b8b5d161e0dec79a83d30219185e1e980e28c1f121c16d86171a3e297c307917f15c1185e16d84870c2a0b3416b8d1d273e4ddc1e980e3194a2d745e48c51192e320429884d122cd185696c8613890208ba307cd1f14be45fc32f4487804e0e842d690db2a6e0c7caaa43e3852e3b3a1e9c4851499009e86d8027059a53fcacd8a4d004d05de0d0817f1499009e01382cd02ee53d47ff9200804f0b6c1d080270b6241fc7ff82d7004e178c30742f9803a4e7ca704027854e184c16683a1004e16cc3618fdd25ad009e86d82db1ffe009c15288010341009e0588027059a0b6c7ff82d70742543c803817b0b5a28ac2864027a1b60be4166802720c20f8c1b482ab215e232a013c2f9090e3ffc197835f07a6009c1f143d385b6068405882cd07a61852243c2f91ffe0e8486d90991ae20b3416d83a1090e16b4131461591ce53020bbc3a102ed184e22682d71ffe076ca77460f9a2a4b6205bc839016d085ea5182171eed17de1d0956c895b24ec5474483933622f40ae89da88370cfc90043d78ff20792129cd690906357a119c5a30b4e25b20b1c16316b508761d48fba839f064c129866d0cde1b5c20d4081839e020459441cf832617da0a8d44d0dd5036612285a50ce61b1c9a7825d095a0e640609526801f06a412285a508de064c8a286d10db619cc363865b0ce2096412e84ab07ae07340e7932102a2087411980d9001d12d625a891e8c171fac4f346098352440226ac4d109aa4602302c293170117ee4b98c748bf30a0ca8e45f7831e29d22cbd43b080e4e2ca1d456d90a234b4698455389ca2d722a3c22b046229222a1ca6b126907160e28ef28a83469c6f745378462089c5444517874254da289d3ff12651406141814a833f045c0cf44f9a1da35e225ed32716a912ee1699082896b005c7d489d88157137405540a38d8e0f5a050cc61131613a481a870d0e161b4c35c8fbd15ae) (ReplayFast.packedGroup 6 0x389c6bb956903b600441b286ad1c6638f41b18e3b0b8e1f343e5879b0f8e42fc23884e721dd033604b8049009e03740268e2703b6077c6bb80111c660af406684370bd2178c22a851d06c604d41fa8e390ac60dec3c782970ecd033606e804f0092025c71d804d1c4e076c0ef8d770022178c7198271019a17a409e8a8318b20bfc955413d857a23cc1a382930f0e0a5c3b140dd857a03740ef936881bb0af404b8a27027a03742f18369069606241618344827b178c15440dd86d64822066c097123604f404b8d770bd2013c02482bd009a389c137811303b6077c13885e3152a012402780cd14d60b1c3ab854f1c6e06c471140cd809e01246bb8ab11c3a316406684551c1638ec2c980dd007e368a09ec2bd012e05b42f1836902ee0d2c161813d057a17a41a2c497079a0fd20bbcdbd291605da15ec097044a045c6bb804b009a012470681db06320d1400e4225a3e61d2c13d8748812f178c04b41dda1b2093407b40978bd201740ee8225068e025c15e804f009212a43498542868f012c02787c30f7a1e941a390c1026a1a4c93687a8812f025c0ee822500ba0e1c2808786870f27b4149c04f0ad61e742bc87a0844b012c02787c10f1e1f343dd90cd08761afc39391fb0ecd077604b81dd084e08943c7840f012e0c6417c83af0fb9089602e804b044a0ddc1498387054e3a8a1c3c37b070d0a4e02e844906f61e94149876c8893012c027804d1d4e3a440ff836b1d2e3ab42aa8e9d0b823aaa213c35f27c10dde3b5827d0e950896459956b086e0ddc3be878d044a1e4a1bbc4d3009e01341bb87a10ec2168414b924a86ef4304112869324f21d920eec04f009a1e1c3e087c3057a22cc24387be812f178c2f4809706ee045c15e811503ba045c02e844883bb428c293852d03ba0dc442043778bd2178c02e804f00920ddc15e84a90d26109c2a1c3530a4912a6254878504f61dba254c6b70096013c866922e86ef025c2f485e300ba013c08984df095210dc1b88455026a14741fa85430ac615ac3e487a707f64dbc1bb87570a064fea2b5c04b009e01241a982250d262ffc3dc45638096013c02487cd0f7a1ea41a990c32259150e025804d14d6432c3ab85430f9a1ef43e585311f91150e027936f0f921f141bd94d88a3b012c3cf87bf0f821f0c8ac87b489bf428ca9244a9812e17a42f1804b009e013425487bf0f821f0c3da851d0a661bb485b86bf0f5642ec09a8fc689530174025804f00920fd41e685ad026a12a43e687bd0f520d4c86190ba895312a43dc82250f7512a6027804d08763d04138826f03b61c6454a43478096013c02487cd0f7a1ecc1a990c32085025e2f485e300ba0da404b849707ea0d1c1a582c3079b0f34205c4d30f250f3620583cd0f1d102e027804906a6089434986b70f5d0f3602587bb0ece475c3d8434787ea045c2054097868e178c04b82011afa017426f922f06d212a402583cd0f121dcc3db87ad05264902254c66706ce16b48db83e4879b08041e684a90ead0f360c683cd0a4b0e1c3be44df87a6044c30f44d385061d721e6c04f009211bc8b640978bc617a426982ab012e0af61e687868557044c0ef816507a62aea04bc4d306d217a41af82bd2b02178c09981dd03fe149400e82ab1f82025c2c885bb0b5616f40db8e8b0ca63b3a269c5e30bd2017424b83f50816045c9b44497809e01343c387bf0f821f0c243c51d0dca1c94a08876288930fd4205c40b084f1e3c207c27b0eed102e205877504f61e32205c225245d0fd6027877d0f461e943d085790f3a045c1c3c27b0ed90dde3cb879b0f2a1e641129180866f0a2c3974225809e012402690d306a5011e24480e30066028402b891f20f60cdc5788407091202840718057006641ec48f833722fe0894023827b190d011e24480a10b6e038c02b80c7090200cc023857320f6247c19b8af109d64b0c2dc870d0da645d423687ff22a5015e02b8481018e028401983871486288c52c859b09d616e48bf8713150e17f45018a8906ee158c1188512870f015c06380a11a4e12042448387080e1bcc1508a3914ba280c14b8a5b09a61c721c3c43709020e1c2038af10ef229721c3c4070de50cde30f815783be4e34384852a818f031c7e380a101c6015c244917f080229641508cd524662bc2063c3fd080e0284071805709120a845788a5322fe48cc65d40a18142031c0ab951c85e709f456b415782ae031c071848100ae0fc41fc8a430f9e211a14ac27d15b1055e05080c72a3a031c050848101c6015c51f87cf1086102c63440c781421aa428080c7014200cc1f882831605031e1f8859b02ae031c0508057052a0bcc53d84e506f636446b1892e85e7120402b8a030bca29dc53e92b909a60a5c538871c852b120406380a101c61f3c14193b282af02840ab827b05062b020abc27b07e20892063c0a1018e139427684d302ae0a541f58496852b055c13d897882af0a542f8828307d6055c1fe8d4c852b038c02b8fc707e20a520abc0e32466055a14acd131a2e48cc53340c781420a0c019814b182a031c1f88b02818f0a0c9e085b90e163ef407183fd1626498c55291cf164633342f282948143038c02b80c701420bcc8bf83370b320e1c1fa90350e160a0c7de840f02ae281c93183df1549103e1fe814a87eb038c8bf83370b32093a1c3c283175d)) (q (ReplayFast.packedGroup 6 0x5a40d4898a82d305a4620804d18ba003c616834718c20bcc6328d2b0df61b3c33b8b890b4a0de430e84370a6a136c17584ab095e31542bf82e9241e0972179c0a30bc6318a0b4d42b067e4892051c1690146316a0b4c00f185a0d1c1798c60809b0d1c630816918b6003c616804d18c60bce2788b890b3600cc62085b90e260e040714169809a028c631404da856013462d85eb1f8e178c632816918be2e242d0800f185a0d1c630837f09ce0d0417982e68683013462d85eb1f8e178c632816918be2e242d0800f185a0d1c630837f09ce315c21d8ff30a5e50d473242f3981650a45d0955082d32e242d0800f185a0d1c630837f09ce11c453c85330ff64b1c21b843d18ae0cc48568c54809b178c0078c2d068e31842f58fc706fe262c27a84fb171231942d0804d18be4d6c53287fb086e10f45d08c5718aa0c04894828c809b13ec2d5800f009a11948c6907d15ae0a2451e833f068224141408be8809b11d44f184c4801f0d1c630800f02d2318c2f18c6505e614bc299853518be317423b946729720132179c16918c6003c00a8c550a12178c63285eb1f8e262c5a387250bfa0bcc62e85ab24c611d41679195273e164417d88ac85e70d1c63084dd1b6e0b646204169801e028e0718ad704fa2fa4a4593e8801f316c0078c6301c6028c632816918ba11f456b8289147a09f4a448be882d30d1c63084e51712166c2dc87130dc62eec4c540a3801e318c06f8c5a801f178c5c48c650b42316c1a38c611316003c62e85eb1f8e140c2d58ad705e6064c5f493e9244a028c17e937b05524de497f8c0704e6315c0898c5f02d221d42bc40a398ca0d1c6308fc718aa10f4491958918bd014e22d8ed0801f316c1838b89068e318456b898b048a13442d281a9001e064c247901500a61b441e480a2868f1794a1585ed18ca3f1c1a384370876315c56b827d17d255ac42643478bd2318c632834718ba262c270923f0e3a14bc875828f241239921a5d48b24c50d1e56b834718be39949199310868f14542f480e318c50d168088a9e866f17b4018433588361592187c87315790bfe2db80308473101c7e3400b801608e210cc00b04310bde005901c858f002c6ab42c3801634d215ec00b1ad50ae600586b28563002c2f94293866a0c3c5278231127d095e57591d4839f064c0e7857f0b021b64248423ba9ce2d7211bc5ad07560f82112c3ab05ee4ab210dd3f905fa40c453541358b8a04d20fbd317166d07461418b38827b274463f41358bc651fa086d31516790336a3f810d026a04f406681ada916038a066d287019904f6a3f81350bce033498b80a10de504d6a3f85e325ed0436a3f810d05120332086d47f1ac203362f180cc81bf179c02340cd967e03349b983fd07e22c540868b2481bb0f5c54a40cd8bce052a062d4251262290204bd4b10bd2143a028ce2500a207dc773406b812641d2034cf8509463dc2032c27b05e5014e8fe81a90475013e00582b880970b642f682b0809313a44e1403989ba4eb2008c8530dbe1b8c373872525790036016802903a1002e024870d026a0044112800b001a166c2dc84d90eae012c67284150816014c006804900960b0c01c82250e4204d4957852f28e61cc2025c2c300160044029800d00921c342cd85b909b21d5c27282250e4204d43a18ccd286a4cfc3e3400d80721cca005c0390e6600e411280490e4204d4029804b052e4abc8fd852f0016013ca39809680170124029867d0cea04d428a8065001a002c034806b0a7e1bbc33d862f0ca219a40d682570786031406f82370569013e00880490e1a1bd439b404b80724694149803980921c3409a801127521d5c025804f0072166c2dc84ed09ee03343e687c70f3616642f682db04350336008805300921c3401c859b0b7213dc276804f026a4ea43ab847d044a1c8495782850a5e1e2c29487410e861d14a5c85ed10620b6c5344039809e012c024870d0ed200e43b3404f80960044024870d09e64d4c81a876880970044024870d27521d5c1128135199a012c9a980dc8097179409a801100921c349d48757044a33348f5811e8093089402482bd026a033400880530506012c240948b0ea9012e06686b9009501260668695026a013c09e82c71166012419b874c858f04f434a80490a4904f616380cc809f1ae41da813c809704d4025804f006a22cc3a894830ea50b1e09a8c0b04490b0e1428052857b014c141874e819b0334029413d80a60a0c09e42938bca1ce201cc0110b2a00442dc93a9099e00e45c587568093013c0248354827b012c027813c82ef077c681413d8e9e42ec3a940538e961cfc00880e300a61e24a4591f080a700443af859b01c6014c3c7804b009e120427285b90e1a1ae41bb88b30f0a42ec212877f073e00d43c040538bda014c09ac0e30021014e0088053008e1e22029c74b04fa1daca45873e80230044029872d05161d2a029c0110506014a008c0110eb600441418790802317ac00840dd8e7a0a243a34097850a1cc2008c011012e0336142873f0e75025e008873f0e9501362d592548023089404b80cd0bc617a40088369012e03342f185e90022012c024804d1c2e4c3409f836b06ce386470982a925fe41cc70891af1c12171c1e587b2809b178c15487f90226025c0668fe30bc617a41ab8011867e013c024804d06ba) (q (ReplayFast.packedGroup 6 0x40fc0d381a919922ce2006c0c504f600345bb948b03dd0036086823125ee13cc81a87150d021c4c32c800d0e163ef42ca83b502460a5c95791fb056a14e40a48d9108ba01f415c83f905ed04360628c7f28ba522c65c40c5821a07dc08880c525ee011c27291130bce16e4a3f87130e161b8c7de83e1171a263c5dd83cb07be11f4297914d29122fb21f0c23112ce4abc8d8852f04f60f92088d2f703ee139497b81f7008e444c892852f0062179ca3f811107c20f7a1f2c97b286a273a1f0d2f7008e179ca3f811122264494297828307c250d459c43e1a5ee011c88985b90e2a1a0413d870b1f7a36441ba8b77052e47ec15a84372a8d0f7e63d943511f1042623b8108847714bc29a823a879b0de402643cb971a2eec63d413d865e0bd417240c5818a04f21e2c4dd00210ed61da828b254d0ed694c88de83e3270c0f843ab88fa1f421c3c32128990d2e7e387d902950d1e85890b523690a862688552846b30ec69e404d854217ac1a59579069608d415085ab068e01341c3943b09f60b5468e85ff1db10e1e578823506960d1c0268b8515a609143798c3f0b4230cc15085e923020e1c61c81e508e214cc01a8b63087a1fb48b9872106621c1489f88f0870f08d41a58347009a2b4c61986f3272e00d46038b630b1e3ff41f99214868f0d2c5698b8518661bcc61f8235070e0d1ca1d9397048a16841da83ab0dd20f14618839d0b061b4444f8490878b0a842f488b32302078c61c43b58b424e5c1d586b11432227c8b743ab88da11c461c88b3286a5494618852f06624baa1a3c38706960ed456986f3187e4e5c15085e923020cfca45834721ba439ca2b4387869622721bbc43b070d0d2e1a586f31a910d2e79f8283143e168414b8235054250e4578957b069650ec6d2828307be13a439285fd17ca0f14505434b854217a419f948b2302095c2b08341846228ba11ad5072af6295c1d59181046a2e8c1a0834b06ee30e21a0c2a10bd60d021e4c6e9076f0e7450c4347987230c46198fa318550d061d58397230208d41a08347076e335c6768cb086830a843798235093a0eac43f854f1f0617041a08faa876f295c1d5918101563cfa1a0c3ab068246021a5d181174650e419f943b09aa270a11ac6f3046a2bfc1a582358756460429a9439076e48ec3908af10da6522ca1d91fd1b7e08d21dbd439051e2bc41d7d0c525524e321d5c5e905410e1e1ce8a8a86ef0a5c7c88f3e868f30ac1bd8c328683137479f421184223bea150c34728722bc4a45922d06820a821a5c2831789095e12b814a868f038c916405fa916017a1a0d43b061f17b402342f381c6031c2db8615018e4804063948b25cd0586824816084d3092c67040c78bca031c0ee85b70062098c0718269163200046648d2717b606a46104269a18e4bc4824854b154d077607180f783ba044c07b40c7818e038c2b285e704720d2a12ec27d16d9031e2f380c714bd08e61fe84108447100411c41ff861e0a0c4c341ef850a2882098c5e70b5216c409889150b5e2d7447f8263036a046a098c5b10b5217e405c40bf93623cfa04fd39d1e950146712805103de38a2033c0bf234a03b404f8a62804b009403341098ef64a7204ccd8305d6022e12e8f2880c711e46a3405f800a04c2020c0052401009603184a1093e3caa002c005009600941c3836d01160dc42f4826903e6038c5ae40058bca009402083630096017c2f485ed02d60db40038005065d017e2f6845502d617a41794041804a17942f6804108aa017ca4683b1023244e2045c371098d017e01285ed0bca010422a81e90446113ca2b84350086046486581190096126c21682d5222e4b52020c041009600140214041809617a42f2920704c61994083810902d20b544d28fd8804b02640259207004a0c040d9402581c602640c485e50096481c0f68041260a017c24d858b0b1a161423c8341271e07fc23c85850b1a162c1de85ed219605a41f283610bd20d74131800725fe00040b5808b068e00921a0d10507ca05a615494a08083012c04c85e502d20c042f480e316ba098c000837700960d0402087e90a450d0613180e3196a010c3f441698096481c0fe938f0b1e16246b3938f0b1a162492140998bca012c0b4849b070e026476c858906820dbc1b0857503fa4e3a1a0c545098d02660b483410bca17b491e809905aa17a490b40998096126c9d5939f085a02642da8590870f012c90381ae86830d0402585e5240e0eda1a0c5e905b60d020b4c16901c617a496c41698b1a48f413a85e502d10e0675d8db8809712640254377956a06a44ad434786ee120a025c347067e14142f682dd1fa217940b5804b017a022493380be80970d1c16e8505009617b41a3833f070205ac7e881e9070e4b4c0804387868e0e0416994be8703106c1a3437796ba0fb40d48b9902ba23ea1a3c50504be4b64283850510710d062f6924485e70c6441642eb98da0a0c595429b8e4a17f4505425d8cfe23d20b4c113291a0a6a087c283001f028c63185eb068e31840518c631712013462e85a5001e30b47e3837f24c6043c62a825d086e1874175410f801e30b41a38c611f8e0dfc0b48c5b0146318c0268c5d021e0baa12ed225001e30b41a38c611f8e0dfc0b48c5b0146318c0268c5d2252315c12e82eb8bc6319212ec43b29b105a60268c5d1712) (ReplayFast.packedGroup 6 0xefe0ed8ce687730a0c0cf83eb001d0cde217800884b32a2429b851280af015c24485b7066d04de24480470b3616dc2f6813704fa111412c818d2255096602385ed0b6e09f4124859b09da16e4385867304c60a9413d8ae9291e09640d383b8826f011c2f683bf17ee0a0c09b43bf8b3613b402385ed0b721c341da8aa115710ed69a9870f079616dc01883b5077d0f2e4c184e512fd0efe2db8263054a34845fd43b58b6e1bec07184cf0a1a0ed41418445077e52e4a9543bf84c60a945688943052e0ee611f8cbe876b166c2db818d05062b1c8958444875734e40d489be844752dc242822287230bcc2dc90350b361fd414d4373969e0cf61418c90867744a4004431987d20132187d19300110c2e08984de852b0ee417142218bd20e5a0e8cffd25cd06b62a38a9681b7040406d82ca80cf08a4033419f814217a45f98ad904fa2fac0cf8c6b035a31bc638830b1886263427492b50da21b741108c750a66078c8b38008835b218405085eb18d20a545f581df07a62b640cf8c6b18e221841858c43131a4a7c0e884e9043e1be4a23419f90c2067ca4593c2833f2fcc6378c7110c20c2c62180a1035a31a40cf8509061e00247d185e318e90c3e18c92a4833f4f0c1858c4318e206b4634837b18de0284026830f05d611cc26d84470a62330437c92c700121b9c198851b03aa067a187c4c329750c2e430830b18d60cfc5f9430b931a2b641108c75014209f4144828b03a22fac51f89070df201742f585e918d231c427489c3061631bc8cc81df2a9e34dc10f82eb0aba14bca7342218bc602820d6c5eb014102ce05b82f28143028463980b7014201341108c72814331cc0598843035a31ac5f980a101c6011c3e78390814331cc0d68c6b01422b6400782f318ea226c81a41ad9a0a28fc56c8c7304fa06b45f541d18da6074424782ea861707a458b8c7103e231ba059c0d50b6e42e42db8ad918e6038c1448a3f0ae602ca17bc23f00f502ce5f98289147e0eec059827d214652245f540a189ca02842f68c7083a30bdc63981d109d217a463841d1861631a40c9827d17d61ae4369914b051231bc51f923303be11f46668c710a5a31d48a283310afa0a2c8b281d1120d0c2e17b85eb18e50bde0c9827d17d61b4c24484ed22960a246378a3f2466077c666943518e231d4466852f0cf24494147821f128d02661528099053a0a4450784391e590ad62ab8df4816f037c05b8d1a833b03241ec9006816f02dc071812d033a037c0968477044705eca4340b781be02dc096c0df04be3574111833f025a0132146c2f3206a29542dc422381be013407192011aba522c200828c83c3078402685ed044507de1df80e283c3037c0f08d5d01c6412494e41e181be16dc41c805f2401037e0f780df00660b9a096c40127d1037e0f780470902038c06f80b503c1037e0f7803303ee037c9ac80df03de00cc24080350615037e02681ef09d6037c15a90350e1a1b4c38985fd0d2a07dc023848b08da038c14185ed10ca04b206fc0df03dd0ad63ea81ef090200d49b5429b8b2a166c5cd41f7809a07dc110c401001d07de0f7804d090207dc05a8221081a461a110c1ef090207dc05a804d006a20da0fbc1ef008e120407181f703c33ff46b2816706e6162c394871f027614b461e846b03c210a20fbc04d21b620da0f7cffb045e07bc01a804d0fce0dcc2cb41ef809a100468841d19166002209ace4323c104462328bf8821b03b43299500809f08fc3f4400d88060132004c009009e01340068845021a102463b400d801200342f58c77009e01341da81111ffe0fec0074111801200342f58c77009e01341f78c66819b0fec026404f801a17a40048c7f026a31e418380cd0f062e34a1881ed022231ec29a84d1009d0446a1883b503a200340888009026a31e418380cd0bd231fc281898f09d2270c63e847d223a402c9fc41d1801a00242f48c7f026a31e40e884e9131d07460068111001217a463f813518f2043463b8c4506f60c1c0669431111a31ec28192c518fa11f41e981af27f104d600680150223044416d800918ce003c08683e718ed044608681f700122b6c004800d022217a463f41118012319c18380cd18ee10f42cf800d00120c1c066898f032634dc4918c7b18fa15241d54009850604445928009009a00342f583ef02950446004804d050600341da81351ffe044209ac283001a03ac2f58009009a0a0c204814a80130a0c0048b37001a00541418b2500122cdc16d8b15021a0f9c0a54111962a17ac1fd814a80130a0c0048aa8821b17ac0064009850600249b640c78a661582004c0c705062cf4004800d026a51fc14b8283296a09ec084852f0a6607445d28ac282130a6c95740c78bd20032062c4d7044101f626d804c80971024026400d809651fc2f2800c809701f41da800d0b8a4bdc071804b03da04249df404b80fa043498b80c7018a003497b80e30b8a0ed419f804b0676522c6be891d04c60cf45bb897b036227dc000410d818e031403e92f701c62cdca458ac2818f031413d807d25ee038c2e2800d076a31e45c6833f0676263c19e8dcb18f5031603e92f701c6171400683b5021229fa03ed2f7061e0032009d48b0009003697b80e3002603140068adb05122904a4588f8801b043497b80c5076a0034a3f80c71aba0634701859b0506))))) (q (q (q (ReplayFast.packedGroup 6 0x43ca0f7c52f286a013a02fc0e304760fa402f84450812040c02781ef02060774222823906f2481c180828d080636040044403a032100c89c43798b42111411c84cf09fa01341bc9151052e080202fc05f07d110261f583e90aa205dc0ee80b307ef080405581ee875f11cc2ce838506660e7437494412596404a1bbd0930bdd0a0626784dd06020faa020c5e50bda010211dc33f07ed07de0fb8281016e44244e1418985fe44240f8400585fe08042f280e3247a17b40a5818903c20e3c8fa8009000a09dc085886f03dd001691e838f23ea00242f282010bda06240f083d70296077400283f308e2038c0f785a1052e0ddc306824302165462081c103088a48f41d7410385fe08ec08183310616361a11dc201047603dc071423b8df2522c1f981df0476282c05941038812002435c80f701c633bc146803502060782204c8b305fd0cee21b843b0675101e27380e322aa1bdc7de8201255e07ba202c2d7009a0b748ef4403822e0bfa200c471091645a436883311f7a438486443a3874633121fec19f13960a5c4b243f99ea63a5420e8f5682a3054402643f7816e0a1c10043f588a200221e9c4bf04510ed612683f681e303c411141e98506054a0c4c2ff008300d4020805d07d207a422a8189270e01ec6734115822a0022020c3e907a60104078c283047101061e9803500820fcc0ee847101e20a0c14640f184a64ae40ee8009076a0e7c199909f0506090c07843d3806a094c0ee804107e611c40a9820103a6067c12292b900120f4c4f040f18012077407880e304721af435f859f06661b9439385cd2222147a020d093008108d68f6800883bb2d940ee4007800e08d21f9c007097908ee003823a87e3001c2914253800e094a078c00701e10fb600383ec87d7001c5ae43e9800e347a13fc00704fd0f960038bc887c3001c66543df800e327a1ecc00711490f4e0038cc68773001c46443b5800e2d821c8c0071b290d5600392f286a3001c9f54345800e43c217fc00725b10bce00387588567001c6ad429f800e2f0214dc0071aa50a360038b3084bf001c6464259800e32a2127c007176108e60038b0e844f001c67f4223800e314210bc0071a1108060038ae683ef001c56741ef800e2ad20f0c007164107760038ca483a7001c5cc4165800e2ee20b0c0071b09054e0038cac828b001c6864137800e357a096c0071b1104a60038d4481c7001c5b540c7800e2f7a05bc00711d502ce003895a8143001c4cd4075800e26f2032c0071a81013e0038b6b018e1112023c16b1a7d00ce972800880630e8c0044007806201d40948033067e097c0cd8007008d00c6018800724c5011e16d89b900c900c607180750066013c094833f04be001c02385b71afa098c0fe80b30062078465c8511226900c60038307006232e42f68238806302cc02380a109c200c402780e300ea00cc094833f04be16dc1318a510e2619646be820103fa06340f681230462074c71484050dfd02ce03a8033009e04a419f825f226e16dc1318001008e02840d4800704ba0d12050c0e300ea00cc0278129067e097c89b85b704c600040188d7d03fa001c1528047141e3d140e084991ed100ce019800714bd01d600385648063001c2b2812905e6013c07180470b6e179405b8263036a1f3c2b982db0a1a336c0d08e610ba23f72003c129000e077403a80e30252001c17985e50b6e00c4111814480eb02cc003c0e3000e02840a2948b25e201d2050c0a101c6077c10b938e81bf10ec7e3400781be04a402780e30b6e522c00381611a0504a668d8612823f0964521411182222a4c1188a468223089c1158c9c809f013c01981ef01c60acc08f80e302ca044208fc04f05fd0446019804f14bd0196026840d23c1013e023806501c604440fb85b704c6047c021804e823f1264094406581c60b6c17982cf025201949cf948b20924e3a032c2db0252047c096813700ca0fac13d819e826f2afc1f58ac0825b0b6c094811f077104a69cd812c823f10840bc8830814749fc5af40a180663fea03ad5331af9015ea988008808f3084071804729163462023d50b006700cc02b84890c2e037a019c0470bda093c03a80470bda00cc08f80a100ea120402b80e305e600cc0518c53206a1c3435c81291166055c0048367180e0cc4983909d0882163c21b83db188504a603a803301462e1c17981371311028e03a82f300662dd405080e30902015c81a870d0d72028c459815700120cc4081d0bb021627b2051c0750066054c03a8033008e17b4179848904f60ed44ba40a180ea015c02380e30bda0bcc01980a3175a33ec67e93b50a6a14bc67c9435053d01d602b80e3008e17b417980a1180e16343c5852f00ea028c1ec828d0e261c2c2fe8fbd1cd20a0c95f8b23055a566203ac0470bda093c24080e300ae02844598009073a055c19881ed080a0e4438686950d7220f42b8835506a2109403a812881431204023848901be0bcc2db83d307be0fac8bf83d9080a09f413d80a1053616e43868571013a19240758b2d02ce040c92843df87a609ec05143d3808e17b4179848907a6028c5b98c0d076a25da1ecc0470bda093a1e9c481008e45fc1f585ed0912037c17985b717f632e4324859509ca16e4202870d23c220f42b881671582027409d8b2d0207199c081411f83fe484c08f43cbaaea) (ReplayFast.packedGroup 6 0x15641583e0806701040f180328083004c1f9805503ba010408b812d0bde48f41eb827704ea07542c785890b1a07c4004833106ce10dc9b790bd013e0fac37281d324d61c942d090e280ab010408b81df04ee48f42f7404180aa06bc02081df04ee48f41f2404182c20154096801307e607740d8923d000a01040f48333062d07a6002827703aa11c404f90bd03a60f2400741b187ca06be2a885ee80ab17bc0858309063604b400983f3013e097c02a81dd08e206bc35d800500820f841db81d280ab10ec91e9233271a48241f583310a5e015497490cc835f0ccc8668cef27ea0a6c01a8fc68337077c1da855b0a5e24020b0c3090bdd04b60a9809f85060012009d48b067e004c002809f035e06c41bb81e9000a077409683eb0722037c18b412d800a0c5c0ee83e10666058409683e5221e26120b0c333115e0c041dc84cf03360a5421d8160836306bc04f80132916077419f826303610a061f282830a66054a131c005062e0f941418153014236040cf88af05020f3414a41b1835e027c00980052916077419f83eb07220c5c239828302a62f9c1d7819f0056003a0d7c09f002607dc0f185ee83374274861934281bf0ccc1d780df26dd046e29781dd08e6146c1f2828307be1bb411183150d360ccc10f92f506a5031e0078035033d027e04f80130592179c19f80052916077411f820503b6046c1f581b7018d046e19f85af0a9a4e6c26682bb1a3a41f2045c08b1eed027e0cd80130592179c19f948b03ba001404f83eb0362031e13183f1018e046c127409f8bce16bc11f826307e206bc04f846309fa1fa204fc3970772010c04f40c784c600041f583ed08e60c5408d81c11942031a19ec31706660f941f0909d0d7a0f7c34c86e086530e741f0431b800a0c5e14182228593045c0fb85d904ea163c1b481f083ef045c019c1f70066002416482f8862b0c441c286e70df20f94a0983de862314c41f241f7822e07da184d23d183a0e3c02e838c85e70bec3274295a6861c049f8428d823a0cda0e5c2170a660512045cf7f083a3a72039c08b052a0c54039408b8bd20c2414a8315011601f48d2828d1b15022e14a831505e60c241b084cf0652178c1b282a90396362c64a8d93052e06d404541cb8bc60aa48d2823f036a135c0e58d99052e3272179c295062217a4179831585b628c2188c3090bd22f5a184c30909d20c362688c1e86130c2416d837309ba542a184c551052a08241cb82dd1ba90c1e01883ba852b0a5416d830706120c345a784dd12a50c3627484d112a90c261ca8b53234a135c5ad4307872a0c1ca24833d09ba2e9a183c307050613442748994860f0a0c64e84d723490bce17984dd09ae2f42179d1a509a225aa14ac5eb05e501f603e829523490bce1f5807d052a17b48d2412d868a04b421c813685e30c1c1c1403b860e00ea01bc307006d00f6183803c85db0c1c17642ef860e0bc2026c30900990ae6186804c85470c4402642a1862a013214ac4e300990a36277804c84770dfc0264239862e013210ac31b0099082627a804c8403139c026412188320482004c431001107de219800883e310d400441ef868600220f1c44b001107862298008823304640044117822e00220aac3b1001104761d480088207333460340b98506047205bc5a51ff102ce15f829480db320c900404f893a0a8a017c5c5005d001617f8005009e179c03683a327de02e2036c005009e179c08181dd0bca111403681e1026202cc90182ff067e01741f986ad06d24f9405b91830da254a410440b78dba1adc00481dd06620d9c85d916307b64aac08583eb0b1e09e46cf81db035d02ce03680050bce02e2036c005009e179c0a5810300da0b5c9e4404f8206077400285e5088a08e402783f30166052c1bd8155016e14bc0f1800903de01b41468439185107be11c81dd00120ccc222837b03c20e741fd83e72686013414686970d261ac435b9177083e133c45a41e3800a078c9f782fe83c70a34059814b03c60f9c0f041e3a5720bfa05bc0050bca111411c80b30296040c0ee804f07e602dc75886ed0d361b8205bc0050472040c0ee8331066600241008287016e47d42ec91f882ab00142f28445047202cc0a5837b0206077402783f307d614c479a404f809e02cc0a5404f800a013c1f5810302aa01b416d93c883130fbc026415588ae078405c88af019902ce2f38004809f02cc00285e5088a040c1fb81dc800b013c22283e9000a040c1f440e386ea54ba027c04f07d1017e1bd8db71fe615dc37c404f81c608e40aa80090aa2017c1f9810303ba013c884916681c7038c2a8805f07e60fa4081818903b905560aa823903c6302c1f441e382aa08e4071855100be0fcc0ee81f703ba07bc0aa823901c6154402f83f305fe07c42738405009a078410a828d0b3e0e6c0f14215965a17ba0f7c1550472038c02f83f307d60a840f781dd13860bfa0f7c34318160f64aae89d282ab10641a6815503de0fa20aac3e901c60fac29a805f07e60a8411c82f302060774177888d22fa33cc600837b06fa055410a82b883df08e411d80e300be0fcc2a881ef080e0134013828d0b3e040c0ee9109080108ee071805f07e608e408181dd0aa207bc203804d04762cb40a5837b0bba02ca11dc1e1051a167c1cd82ff03c711c40f186e90dca1b54392824313e6)) (q (ReplayFast.packedGroup 6 0x7e01981ed008a178c74e80e11bde4e747a58203054e38bc7b2806f003e075c8298036808b010c019804b13fe01146f782a31ede12d4064809f06da0d9c04594c51ffa02d48c8834902810326019804b1bde0a8c7b789ff0e35012e0198045009606bc1b38043289a0db42d6828d011603a41d680c916fd03a615d94c523220d7416f404b9ede0a8c0218dee808b01140258f6e808b00cc0228367035e178c07082bb06de0db42f585e91f0605b47bf8ec705c6116c5da8892808b00cc07085e91fb627fc07681cb008a37bc1518f6f057612fc0008541270a017c170404b854601146f7400d801a012c7e340e1a08a37bc0748ec701c239f483980e71ca5072e1658d9a836308eca48409f86da027a020c1a503d60a4c1208040835f000ca264145955a2acc4468aae814f029c0a24005886e10ec0024183822e09d42c781f082df06d400041679b520ae4728416580fa2d6c104895482c3178c0194159806606d40c1858b2545055611d83cd1359054e0198991296200542818c23190e064c88081a9171d05160b78159109d04fe007819f07ce264209bc96512d20f9c4b141359d060f0c7c341318002465c1e18e78825b0bac5de8d511aaa3e444e0412b9a6e18145cb4129973608c45f0411b8b8e3d32086cdb31bd602ec07bc3c705d503c6017804f13dd038e1208d83138e0fe2067c2210065032e2f48032818f00cc28184c8816728dc26b865281632adc5af895d16d2272458840a18bd600ca04fc367013d025604a90ce813f00c419b4097803a0464004407580ea0022019c03305fd023621b843b00ad02261cd841680eb055495290dc80cb107474d405f85a213fc27d85030b5617ac2e0805f0776019400e8fa91a3a02347f38089008a05bc259823f094901960c38fdd2b01017e2e085e309fe17ac00184fb0a0616ac2c783a701663ed402f806519e23f444f2887b02de033c1528889021a0a6466f40659f6a140c27d80b302f6140c0218003074e163c43d8003019e4e3c09a405fa4520604ac0403594364a7a015c2eb0882562a004c02b03e1001608b80088007000c17f8003006a09fc001800480ab052c46a83e311a1010677582391b81000e86d80410b5a000c02a851712be178c2d680550a2e17a4001804107420b442f58261008a52c483f850f09623f8425f94cd273e00d41528241045203b43298ef10096283202ac0b1074216b402a805f02564b8a02fc30300ab0e847fe8003008216b45bf9099012d009e11c8dea80070e8401381d10b5a000c28b40418af60e847fe82dd0b5a436c16a80b1110e2bd400e4033800a0fa2015c3690011004e1bd84e92889001e21d805e800b0d4400385e500660014009826f047e4582009c033000e00142e985d90bce0174986813f20e6004c0b680af14de0b1417c4013800a4c3402e813f000e179c0b680b5015e0be400d8389242d001600380330bb2001c2f38007005600142f28013008207dc1f980f106660a0c12c825f001e0e7437086970d621aaca4b91268083004c1f9802b000a00d411a80a105060f7c21c819e8067001c01980750bce07540fe80650082015404f84370bca00ac002833d03c1027e21b802b000e001400983f3006a02840f040418066075403a81fd00ca001c2f285e7002600ac28a80050b1216bc2d8827507d6045c020811b018d015601981d500ea07f4032800700aa1782032c0070bca004c1f9802b08e200141e5813111821784297851b0dd20f9414186b100c901d60198075000e00ac28a88c10a42076c1b285e119ce04c203ac02b000e0014009805500ea027c063811704ea163c0f08008818f179406385e10b5e0c441f540c787e610dc050c4710506074c111819f048a0ccc2d391ee813f179401a85e71d4a10dc19e83f480eb004c1f9802b08e200cc0ea851b0dd21ac400380050bca0f941418065a56a028202ac01307e600ac238803303aa14bc28d86ed0d36001c00285e50bce175402082750b1e002414183df07ca088c1bd93428083001c2f3801307e600ac238851b0dda1afc002810b022e0a0c1ef822320864fd40634033800e09cc2c4858f0026179483f95808057001c07b81dc800f0aa40208007005600cc08b8055073e027c0cf40558082001c0158033022e042c2f6801307e6015413993df0486094c673806505560772032c4710daa1aec3918fc301950156020802b0066045c08585ed00260fcc0ea81df03ba11c41df812d0dda1b9435f87251f86089c0a28be3042d001e0198117008217b400983f300aa431413981dd03aa001c00983f308e200cc08b810b008217b400283e105060a0428c944104460cc41c589d2800f07741ce8129001e0194003944f0dce1be4505807480ab00cc08b8329008200140198271022e042c2f680550d761c8c07181dd06164824198852f217604a400792af02c9038e39186fb0d763f0c0659161043e0f94140842501c6157a065c1450396088c957824e80ab004c00283f301960774238828300a9032e02080330bda0aaa02ac1531432074a019c0410bda004c1f98033055209dc13a81d503be076c121824d03ba11c40b0812d0dd21b943558725026e00ac0658055027504de12986d5073e04dc159819f28220a7a065c1670196090c2338a6f06aa094c36a4055813a01520b0ccaf261904b628d91410395) (q (ReplayFast.packedGroup 6 0x5d611c804d1bd502c62b0803d016105ce0af8c1a82e3469411d89dc82bf049c0668ba082bb06c442f4067836a09840334147847646920a2c2151bf104b615282911b0604b202dc05b21a2251202fcba1019a0a42019c05f0065050e9988032824f049c0194015802a00ca0a0c7e5006504962618032824327fc01940ff953200ca07ad54d006503be69d803281d7365c01940e9a97600ca073d4b100650396956803281c3441c01940d79fb600ca063c5bd006503062d68032815b16ac01940a989f600ca052c5030065027e2848032811f170c019408581960902041cbfd155901de141813e80b70a0cab0405589324e1201bc10f0053012ca8d8029006e00ec1f394850066033401e80150bd2013c01980c705fa140c9bd88e4809f051414b8ae515c2223456f4045979e0f5a01bc0330052012c01b894512960f9c066894d002a17a44a991a5111a0a144aa8925018e1b0c17e8503115a52e4ac040378096546c0228e5900523a1c06b8083006e0ef402780cd24462a9409180ad0c4618ac8588af908c243ec801404f806600dc1de951b008a39640148e8701ae03ac00f8015009e3e5c02d80fd1d9a42c431a868d06423e2c11b82e5069a0d1c71a835929923e4a027c0330b82007a01bc0330096546c74980370a16142428180dd07ce2ca4175888d165d00de7cb80cb047e3d540e081c713d500a6a8d80450096115c00f802901e62c2c0758bab007a39640738df88053013c091951b008a012c22b801f00aa00a401d906d00aa115c0918029007a0c3c09d810b22761aec355882b007a0c3c085913b0d721b2c7eb8147019a03ac00f80f5024602147008077004200dc3038643208d021601980cd222e17a400a801f01ea023c9f18297065e140c0a240298b8a007c72c8ecd1f2a039407580f51bf200a403b8021014a3a8c0a18085013e02a454086230c4e0db41b88369077a1a141588f8b1f323e4c29e80fe814b445c9f18369077a3e2c8908f92813f021431d8ae280ab10dc21d830f007a3b3a027d51b008a012c00f9223013e03d400f845728a6029402a804f01160a1c019801f08ae514c0478ed31cba049406683e71d52067c10e85ad07b60894994819d063e06d46da408f806603341f3819f07aa00542f4832f15be2b9428194d915c1013e0198ecd1d9e0f9c6fc815d011e03340cf8945009e00542d6907e80ab00cc00f845728a6030446a805511a222ac047829704b60f9c6fc82430492033402d88dd11a609cc0278f970b5a061c6fe40a5887e10dc22b801f28a6035402a8ecf01160384052845b1dae3adc6dd85671da903860668ed7036a12e426040a588b63af47248eb71b76029416340458b8a0aa402240dda59e003a022c01f20da011206bc0d5013f098400f408b8d9a2512022c033003e03ac045803b0096033402280fb0b82115c19782bb013e03265e780dc813f0cbc15d92192755022e01980eb008a007c07c80ef01f63a1c766808b00b617047cb408b84d6012c4a2894b128205741f388ab20a23a8c037c60d022d0116019801f01f203bc025803d1d9e10dc037894b1282250c12380cd07ce27344a681a7002a17a40638045234901be00f803d01f6016c3888f9680b737e410a81c3124237e4027c0331dfa06ec0e48f251f2e140c0da404b8142052a022c95329b2255201ecbd3291d00ee00782971549008e0198003016a2a647fe83a71fa221ea00fc0330046011401e85030196007c77a823f1e9606e40b740238066011401e8503184207b40da800100960cac0198f6f003e3bd40b980cb234a011401e850301c237bc011803b0c02180c32685f50caa065c0cc8f350725012e01e831f008900f601980cb003e01142f18f810bd652c40258d970b8600f42c2849a8097032c00f8ef5038e012a00fc0330bd200cc0228d970066178c019801f008a022c7c085091fce06940f6804f077a016c0378f6f255a068408e817102f605e40908f3d000209ac10990410cc240b417682ef056e129c7bb836b1f0501be022808b063e3e0202dc033008a16b41de850906d23ddc18f81a503da007c0228f6f056e0684176817102f605e47ee86871e7a00042148621042643d2027c01f222e00cc022808b1f02142489b80011cfa06840bd817f00de3dfc1b683691ede0f1c027805b0a9d01be0008e7d07864c4c027c2eb1f0614a403781a9009d01be06b8313177d007e01980450bd2365c00f8f8100de022e89b800100e23d2c0e088bf1f060dbc7b784a3183d01c601985e9047d01be0198045003e170c2c285eb1f0252c42f18d970bd23bd424d803d037a05ba01ed1a518420c34305401f806601142f48509003e3bd401e82410fb63d2c3f88071127500f6019801f008a178c6cb85e9007a3cf40db800100de022c7c1854f03be0a9c3298f64811700cc79e80450bc647dc2f491a51b2e00bc29a81df130101be77a81b9009708fc7a5403d803e011401e804b00020cac2a0404b806601146cb81b4807b00cc0f680451b2e05bc01980450bc647dc2f491a5003e3bd40ba84cf1d3a0384037860100760cac6f7403b804600ea00fc033008a142426785e30bd23a7407090831fce06940f682f9003a05c40bd81791e7a00040258def003e46948fb806f0c0200f489e80791c5e080c7a5406f8cba19340eb81d902be403a025c32b0089) (ReplayFast.packedGroup 6 0xae038800d065600ac00680cb004e00d400b80bb02c2023c0508e8b0b0a469410584cb007e182c02282d701fe0182022c137027e0a5c1418cf312a900ae7e68047011e16142c4800d019600d4000802702c2013401582d705b206840bd807b06b214b42a78051054a01147b48f45117e3daa028c17b271d013600b8027008e0e1ca30800c8057005c0138047070e007c006805102f60684167804d002e0284032808f0b0e032c013803502c2522c04b854f02d22a040f982eb005601cc4844051802e02840328331011e16142c480cb004e00d405d81610a5a44342a781f305d6013413c827302164a3c08b404d81c2023a023c32b001b010c0138017019602840064027819608fc05080d7014a005c0134035a97201c402381210069011e0388d72805b02ec0b0802f01c9005e065802d2972005c0da8121047e00d200bc02d2972039c05080cb0006090403f80eb019a068c00b804700a2047c0268f46802f12fc28781b306c2005a023c04302ea011a075c00327d101fe03f802c81cb194c7b5406b9112041c07640558ac20a0c64d402d81ce0154195805501ea03ac03880cb00d600b4114800102520394041c08306e606a41418b9081cb032c00180f501d6039c26780bb023a039469b812715c22abc118827b02123d34564885506d2055a093cd37031a0a0c4968649001e2e4c09385a11896248c41e837b19361be40cd412982c60a0c5cb81a919390476050811d0175049e02e904e805b01540758c1f0196469403581ed00aa03d403880e7099e028405d85352a16049c09489dd031a440448b802d055a0862094c12700b6556c1d989dd0a6a1be43908db724760ab44c4406b80aa03d403881a5118d015602180e70142000c03880550452032c8d2812900d6007c1ad820b184104a61ba823902ea06741b782b4823b052c141815281cb10dc21d8459023a007c19180e4824f14d42ae86f71f7a346402d89dd06764aea091c459295d02ee03881610176035c05280a1004e000c42f80cd2745013602682a3003e3f346ee40bb82c2028c0da816123ee00040d480cb01762f84094826481773f4405d40db85062e6a05ec0a1004d02ee0b091f70fd208a405d80cb02c2153c1b2836f003e05d404f81a102f605fc57740bb82c247dc3f48001035202a406580bb063e0d840ce40bb82c204a48fb40a98002030c05d84a72315029e297852b02c22a0407580cb011e161c2c485df04e607c41b69461293e21c417584f907ce2f0a039c52f0662009c07580cb1e9a029c0398000814f155c8d288bf037e3e141958df080e73e1c7a68161036e35cc89b91bb0a560a4c77b8855005e063c0d6406580ca01cc1b1835f1ef101ce0328073014e0dc41b48f7c814f3e1c1b58f7880ff03ac0da4073803e009c06580eb006601940398557234a029c0008d7300fe0442053c557094e26a203fc02701d6129c0b740739e920da47a6406580660f040328f4900ce0d7c00f4067833e11642804065804e03ac01983c105d6067c06589c700ca007c22c89ae80cb03ac1b28d73064e07ca019c0271e8e00cc00f80cb01d60d947ba83271ee622fc0b740339e8e009c06580670ab2155c7b98f75014a017c1b880011ee200b4107845900660dac7b6834f00ca38b476180611fa2052416181231bd618f4838406586620d3c71680610266019403940679e8e01fc01380cb02c2019c22f84591d863dc4540837106d205ac7ba8f6d01d601cc1788d070d3e1a4419c853b1a1501ce7b6834f1c5a2b2c099830703e2161c15f808f013e0b92033c14b019608f2019cd01135a08c462340278086032c019800d801a007c0138150801b0d841cb835706b601cc0c3800d00ce0bac03e80a70a1e12541b2852711ae14c47ba82a31be9029e7bd8e311ee637346f9407385ba01cc2878f73054637ca033c1871a2e03346a840338242035c03391a50152007c1cb836106c600cc05340a981ae04840ba803307a5019e06b8067096e0d8400f819d04720ad2033c0d7024200cc0ba801f06c6019c1cb80a786b6082c0538deb038a3d1a053c2a31be23774043c3c1138d019e0b08175003e0d8c8fb806b06b6082c04382a31be2019c6ee40879e8e019c7b8406b82aa0e5c00f4033a1060b840d280332709019e4e3843d2809017e0b081b7298e06149894027809a021c01340478e3e007a022c0e702c2049c14e83e71741005e05080a7003602a41b68161002e4e7c0be8c2f055206d4065823f00be1044767806b003e059c0a34017814e006c054816105520c1406080cb047e010c23d80170b220f4402387f90142011405e816b0202036c130819c808f051405480a7003606d41b780cb047e2f1c021801701421c440af842d02820cfc023806682bf11ec0f384990315051605380a906de058415481b5019608fc5e380430142057c8fb8653005e05c47cc40a9808611ec00b80cb015a02a40508161240e09042ff849b123a4ebc0be870904e6057c3298171028a3e5a0afc16102e5029e0b08043014e0aa40cc40a782be541414780430196006c00b80a1277201140b5891d017a029a0cec01f047237720afc043054a057c0ccc199047201346fb41999bf20a8c7c54197807a48845744045803601120c3c31903123f1a0bcd1a50ca645c20b3c15f197d029e388801f1a7e029c0b3823b0695)))) (q (q (ReplayFast.packedGroup 6 0x10c0a8405f8196009c01180a1047e0e5c7d4835b00f501661418b9680a304948ca404d819601340288a9f04f62a72028c28304b9013629780350a6601340178b9305062aba026c04d0ac250d4693404d9a4e00fc1418b94807f39840ef8032806b46145cb4031887607ba017c031005e14d40658ae4806300bc29d85350a5e158401880cb017230d40ef878b076a428a019c23f253d00be14182890a7614d42e2852f0196328c525814d19710076006800305b60b3401f83bb074e032c0138045009a008c00e80511cc200cc0ea817b03b6060411f8161055200d41758a0f00b247dc01789df13d208cc924405998360c7c5364035807e0eec065802700460e9c16682db003a00cc0ed8161030205ec16b8003006a08fc02291c500c2494401b820d23ee46943298cf30c1500d601f83bb0196009c01183a7059a0074019817b1a4900ce0b0803300a200fc1dd80cb004e008c026858f060e000c0068327063a0d8c0508017271e0262019c2cd05ae00fc18383bb0196009c01183a705b600740288e61008a0e640018071001a02840da82050552443454080c9006e06342088035141e28dc14e8653016202cc2d19015087200cc2b44051807e0eec1d382cd0196009c011801d0b1600341b581612b06153a000d087000101360798000808f03ec000404581fa0002020c0c7000100fe00080f9014205b201bc711000100360008711001900ce42b8422801b02840b580cb047e003406580170002009c07c80ad01e600cc099809b1b1d00d660d8d18806702b400682072972363c23a86c9001b0004065800d00460982006c0a102da000407e8033001a0bec197400d86c20034056836502b100ce056803306ca0d840ac84c68067032c00080a10482550c0198037007e469444c80cd006a052a01fc23b280900de0b0824100660a4c0148037019a00d6144811e806700cc7ae82151bc500ce11c82a11bcd00c606594068043008456a402784c20002009c013004e003c481890d116200b401880a1121500ae01592a080632434458892d0056244489386d30df2032c94d84e927e500b612285a109ae123c23781a901121b440cf80c101b100ae90092e703be032ca1a8103253614bc20984e9043e4772013c283002722ac46c88e30096235406588e90462004a011c0a114764b9c22b80b5004e008c0f293cd04d23ea2011c001004e115c0b0802300063ff40188a81016a501c41d82a5027603f4079802b005a0b5c16e823b008210ec7ca402d816a229a015c36106be038a013cffd00b2115c7fe8161074a1ff40f24023850a000c22b8ffd00622a04a038241033e10e4011822b1841008e001819f03120b6c0d287db1dd900861bd8ae4803f067c1f3800e8013045c0044017a972402cac0400d86ca131a000c00d019600b4013801f0042000404f8323065a069400b805f1842008c0fd802b00663bcc1e083631ded00ceaa084ac8057009c01080bb0a6a2f6a00bc021001a000404f81a5003e0cb41ee4001803e005c01982e9078200d40008363019600b4013802100d200ac7a64035804e06d2019c027036a00cc0108001006a3dcc0e08c20806b00b400f8021064a1fa46104033811e1614065802d004e007c01a80ba802f023c2c280cb005a009c00f8021002e02ec17589c71e9e00cc01acf4706ce06d4192836f0a4e1fa40178f508067009c251816e805b0084042402b822224dc4ca822d2349007e0108017003e032c06b80a5048202f200fc00d0142007a011c021034a090400b8081138e3b9a00fc01f005a00840658241002e0584015809f05b60b64047832f00ca00cc2c284cb0662008c8059049151a00042a781f3006a04447a680a71ea100d603b8954805700b401080cb005630840109407004206947fd8021048202ec69b81111dce0644514402d86de0db40b082a9002e06d41b380210196090401a809f151a023c2c4858509362bdc1c387e9005900d601080bb034a08440ca87db141a0a5c22c8f66805700840d28017048211645068ef3010e3b9a011c3c100cd008601a801702c2000400680cb0056008c88b803d047e034484880d301aa024c13a80450ca637a474c8f451c9e083c03c8021057a053c7b3836306e200fa022c2290fd2027c7f3403f82c205e201ec1610551008e0b082a90056032c01a800102c2008c11f80a106e200f40b6806b111206ac1c081f908b620ba01ec161002e009c011800d019602841b8854f06de08fc297802b006a000405d8105013a22e4096803f0fd208a40fc8859013e063401e8a37053a12343908b46807f041c08280d502c242943298de91cee3d1474c8f611ece083c03c9088804700fc015800d019600d411f836106da0bd400f80a1008a011c0b68105015e00747308521009a008c0a0404d8056003402680ff0279013618f800c808f000400b816123ce01ac44481ab03f2116441740458002005c05d816102d6479c035888903560e040fc87d7105d00fe015800d019600d40008027002e00fc022920900e20134023810c809b01c401a8027001a0114015801702c20da40508a810306000400b816b23ce01ac1c080a902b5011e05d8047018606fc08d4047802e02ec0b0802f026a0ff2022c0cb0002005c05d8161007e0a74507865303e604c40d4809f086e04ac51b403f802e39dc9ee80f71ec1) (ReplayFast.packedGroup 6 0x32740648709275d008e1418022802b00540d2400b806a002c94d8b7b004e4694004801b02c2481c00f802915ca2d6c0b18297005e44c42df87230afe090c12486cf27b22b3403e915f02264bfa014c003004e002400f9137240e469400d816119720a0ca458c4f193a153c651802f03523cdc03e915f00520ebc73440298006045403a401f800603bc15d82df00be10b2005c0292535002600594072536007c0048029867e2dea004c003003e002c94d94071972099c00d802916a6158458680e9093602845ad88550b160022014c003003e002c94d94071972099c00d9449050603a424d80a11946313c64e858b005e002606f8008803f000c005929b280e32e413391a51cd2006c00f819305062e5c65185a1048a11c401681cf224e327404e86d1001a3024187401f80164a6ca038cb904ce009c8d2801b15662b942b080c516b602b4006801f00ba343c32582c0803f000c00594071972099c2b0801b15ca469455980c516b602846748e6907ce2cbc00b805104ae00461cb80288017006c00580110506007c2b08533007213a40978a0a80730044141801f0ac2002c00d8161007a00e452f819701d252d4324403d845e3a8407480ab125900e6031801b00220a0c00f85610a66002c1188027007a03a419f849b014206d4234858d029601140238039061e3e8c584403d804e018c00d80110506007c2b0800b155a168414b8041068202b400683750142308c00b837b1a1e2c1c9d7805d06d60d7200fc01104f60a0c863801f00c6099c563401f8022002c118828302c213a400f8267054a065c03b401f89d208c400d81611a4e090414b82a91eb10046001800b003605840078011091213a400f82410aca4b9c0218289028600f40508a3b07ce03340cf808d1a6e291c4da8050807b000c24482891a4e003c0168a4705ce02b4179401f803e4474001800f0022006c005801f00ca13a4244958103aa52e401e8c25172a15840c981cf1dc600b41738255013a326c0288e71001a2eda01ed5812972004400584e9007a3bfc79381b900ef08fc7ac4073a836124a032c00300221224013823f239a03840fa82e4803f0044005801b2402007c13392a0803f13a4299917718021b4c0ea86f91e050046005801b02c2018c008806700ca08bc73190c701d2126c16c92a1036a24b42a7858d041214cc00f406794be0cd40ff406580c60044005801b00ca44746244065a18e03a419f849b189a312c5c3858d0789018e7fd856525ce431c0a140118016006c0b08011045e480486380e90936153c95081b5125a163429984dd003f110c01c4011804e002c00d81610022297c15290c701d2126c2a7903b0c92018c29984dd015e3e747838e5f04a2065a008c00b003e004426e80a1190e03a461140118016006c0508c23171e431c074849b1912321c2c68010803f000c1a6837b00ca019c173801b0016019400f801700a20dcc041802f00d73cdc1b28f2e803f000c00f40678006002c032800f04121374648801700a2008a032c003001e0f9c00a819e8017000c00d805b1842346400580670506264c863833f0142265c4c480651321019e0018953218e0cfc05085611292052c032cfa3022e01d2005cc2103da006c03289610e6a019c4ca84d10015019e001802700ca3084050899100ce080400b821b027d019e0018065128a003c68c805b1842006c0338989107a0dec37c92c50336265a033cc21223a016a032c4891a32308400d82830116250403580a102960194033406b805e01844aa40678b420a0c610805b22a20f3c1bd821f199e2522032c003004e0a0c4a58c21040213444aa801704360f9c4a640618a5e14cc5d240518436009a024caaf052e2b82021c7db140202447774015802a033200dc161055205840218b6923ee01245ab84e915d2006c2b08ab701562d7c006823f055d0126021816123ee2da4574801b0ac22adc055805116bd006e0b0804300364dac574948b24b9006e0b0804315d249740b0804316d247dc5ab84e900362ba455b803f03be14bc50586fb0d9e2de45af81030067092c01940438006043c0b0932d02c202840248043048a009c8fb8061014602b4006806500ce13a4141801b191e4a5c5fd80731d6601ac8858017015e0b02035c4e900d6314a039c00302c247dc0339297009213a400d908300e301a4172406b84da2a841bd809d0df20c3c0cd845b1bfe329a034c05d05ee0682033c16100924cba032c16123ee012403240618092010c0b091f709ba006c030806583264cba030d1f70352137403086570cea1b7c0e680b72886087c118828f194e2fec0ef84132189018636991fd265d006e0b0829300350126050804902c247dc03080650506527465540658006019c0328015021e05841f385fa80cf05849b340658092010c03092070366019c19f806480cf000c0b0885f02ba0e5c79780cd075501960b092d080c30584056800d08ea03a407782bb085a3fdc09c813b25a1017e23a80ad0272003400a8463012a0402024c16125f9010e0b080da8077000c01d8b228083254c5a794b515bd008e1f3819e803b480419a8bf500922fc200dc1eb0bb5000e0658023004e000c00e80030196113400d82d702c20aa411f94f500f621c480080608047008c0134003806e010406580270046000c23f80171b1d000e02f8003006e)) (q (ReplayFast.packedGroup 5 0x50846db8a1d170e05dc25d833f273e001200ac28f002a007c693800301422e3c007800d00020a2c00b88ee803f0a0c000401d80020a0c5c9401580060a3c00680a10002006c0b082970512003c00a83ff148e0a2c48780178192006495280cc802b000c0078009226e003405080010036002c0b084dd005e06a479b854f047e05dc789937f002a0f9c4e3400d8142000400d800b0012009c0b082a5050609f447e95111a3210445b6800d002e122400f8067226e283c1bd84dd005e06a40354017804e006c004800b0002058415280a1031a1044006827d05062db468c8a37002e182450740178006002484182e5000209f41418d192a22006c005842b0039003613e828316da3464070951111fa3e4432f800d003e420c5f884e90042005c986402180060b9200fc33f003d001660b92a1125a0f1402d40018096002c004818d00360004973920100b628d42d08005006a24b403085cb0e421b4c008822f09d2124a008c125001100160018001146a4804973845700360a3c14b8021000a00449d54021851e006c0008a350b42016c90092e7001600240c6822f09d20084015802d25421164491402d83be00cc862402ba4024b9ca5792a100da4e340188ff28043000402d800b045e13a451a801b052e00240c68021295e00ac0274005800600041478a3500360a5c973845700160024002801180320b4c01092a50021001600192e702164804912842d277204640ef843b22764a8435f87272665000600184570012006c00093e91f7e1594693907701920a3c01140018016002400d8161000a34641528197006a1924006802d047e402c09d8001183500d6a5a8f91153d00b60028009004e00340168335003d00b60138161000a065c07082a51a32002c0048a5f09d2005e0298f9b085241fa002c01b0016058400b808b007600140858117227610ec35e86bf0bfa1c9c95d804900c217242d09361153e0c045058aac800b005c147816108ae002c004801b005209dc13a801921060b4c23c94b90b1e16246c792a5000a012412b816529ad005e00181610036002c0048027002e2a7c4a08aa5296a2abc0068061005a00a4986801f210500b60858117227610ec35f87270b9d005e001816108ae002c004801b0b42005c0148113004610b4688894b01ba0184084800e80533fb48ab40178016002400d80270032420c169948b003e4a9442a825702ca4542005c0030012006ca03800b09123f9c841801715662c7c5728297253632e4050814b05f2008e085806e802f000c734801705060284645401780b232e494d801b234a501c00582830912008c00b80c108ae00248418fe7005a) (q (ReplayFast.packedGroup 4 0xc004800101420014003805b001a004c0b0854f226e481c19f915700324a9405f80cf20fa00941c94013800a3082003c005001a058400381771841001e0068009034a3f9c0094005801a002400281a51fce001c009c03f06d6137a003c003002600240039137000a420c00680a10002006c00581610a9e005c141892d001e2e4c64385a10029005e00184dd0b3a3cdc14181a9001e2e3c00a8c168027001c0048005034a0034005801b0a5e00bc299803f00a9001e001800d001200140d2908301420004005818d00360584141800f000e14bc29994351912324c95084e90052045c08580732275001e00180a1001200140d29083000e01c491c400780060004004818d0036002c0038283001e16840029083001a058400a822f09d20a2c0098017086e10f421d819f00ae048c95040178006001c004800502c2006c005800d210616840008283001e005411784e90b922a8439040158052045c085843b25d244ea003c0010506006c002804d001a00240d2908301420004005818d02c22e445c784e9182e00a40348117000e2e1a002c0110006003405080010036002c0b08015000a0a241418f91001e291c643817719360a2c4878023067e312c7d18074800b007400a800d0142000400d800b0012058426e802f247652d43928b8f0bfa) (ReplayFast.packedGroup 2 0x658037000a016c0018005001a0284000801b001600240b08007050630840089083001e14bc2999435132d001e00080052929000e0018005001a0284000801b0012058400380f100b6004c841800f12d225b44b1859d0029003e00185a10506003c00a89908027)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33031 : (runProg 6 (evenMask 217) (s33031,get4 s33031 0) p33031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h66 h69 h84 h90 h91 h96 h98 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s33031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4778,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z5195 u90 90) u96 96),Z1108,Z1108⟩,⟨(R u44 Z2256 44),Z5529,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3351,Z6875,Z3351,Z3351⟩⟩,⟨⟨Z387,Z4871,Z387,Z387⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5289,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2548 121),(R Z5630 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7255 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z594 u108 108),(R Z4979 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1805,(R Z5363 u90 90),Z1805,Z1805⟩,⟨Z2698,Z5735,Z2698,Z2698⟩,⟨Z3831,Z7558,Z3831,Z3831⟩⟩,⟨⟨(R u65 Z849 65),(R Z5110 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2052 u39 39),(R Z5428 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2947 57),Z5848,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4435 u96 96),(R Z7761 u28 28),(R Z4435 u96 96),(R Z4435 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4794 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R Z5214 u91 91),Z1187,Z1187⟩,⟨(R (R Z2318 u46 46) u61 61),Z5574,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z453,Z4896,Z453,Z453⟩,⟨Z1572,(R (R Z5315 u90 90) u91 91),Z1572,Z1572⟩,⟨Z2620,(R Z5646 u96 96),Z2620,Z2620⟩,⟨Z3691,(R Z7361 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5039,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u98 Z1848 98),(R Z5380 u90 90),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2745 u61 61),Z5768,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3882,(R Z7596 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5129 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R Z5448 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),Z5872,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4539,Z7826,Z4539,Z4539⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z4828 u96 96),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5239 u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2413,(R Z5598 u96 96),Z2413,Z2413⟩,⟨Z3471,Z7038,Z3471,Z3471⟩⟩,⟨⟨Z493,(R Z4921 u90 90),Z493,Z493⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5331 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2658,Z5670,Z2658,Z2658⟩,⟨Z3750,(R Z7444 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1903,(R Z5396 u90 90),Z1903,Z1903⟩,⟨Z2852,Z5786,Z2852,Z2852⟩,⟨Z4207,Z7675,Z4207,Z4207⟩⟩,⟨⟨Z977,(R Z5158 u84 84),Z977,Z977⟩,⟨(R u44 Z2194 44),(R Z5479 u91 91),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u128 Z3115 128),Z6795,(R u128 Z3115 128),(R u128 Z3115 128)⟩,Z4663⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4846,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),Z5261,(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5614 u96 96),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3521,Z7173,Z3521,Z3521⟩⟩,⟨⟨(R u44 Z555 44),(R Z4945 u90 90),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5347 u90 90) u96 96),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2675,Z5696,Z2675,Z2675⟩,⟨Z3787,Z7498,Z3787,Z3787⟩⟩,⟨⟨Z779,(R (R (R Z5089 u84 84) u91 91) u96 96),Z779,Z779⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5412 u90 90),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R Z2903 u64 64),Z5817,(R Z2903 u64 64),(R Z2903 u64 64)⟩,⟨(R Z4327 u91 91),(R Z7734 u28 28),(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩,⟨⟨Z1067,(R Z5179 u84 84),Z1067,Z1067⟩,⟨(R Z2239 u108 108),(R Z5507 u91 91),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3263 u125 125),Z6832,(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R Z4752 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4782,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5199 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u44 Z2260 44),Z5542,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),Z4876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5295,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2560,(R Z5634 u96 96),Z2560,Z2560⟩,⟨Z3645,Z7262,Z3645,Z3645⟩⟩,⟨⟨(R Z598 u108 108),(R Z4983 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u44 Z1823 44),(R Z5368 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2706,Z5750,Z2706,Z2706⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5116 u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u103 Z2057 103),(R (R Z5433 u91 91) u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2957 121),Z5852,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4447 u96 96),(R Z7768 u28 28),(R Z4447 u96 96),(R Z4447 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4798 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1194,(R Z5219 u91 91),Z1194,Z1194⟩,⟨Z2334,Z5586,Z2334,Z2334⟩,⟨Z3420,(R Z6982 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z461,(R Z4904 u84 84),Z461,Z461⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R Z5319 u90 90) u91 91),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2634,(R Z5650 u96 96),Z2634,Z2634⟩,⟨Z3708,Z7389,Z3708,Z3708⟩⟩,⟨⟨Z657,(R (R Z5060 u84 84) u96 96),Z657,Z657⟩,⟨(R u98 Z1857 98),(R Z5384 u90 90),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5772,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3886,Z7604,Z3886,Z3886⟩⟩,⟨⟨Z926,(R Z5135 u84 84),Z926,Z926⟩,⟨(R u121 Z2121 121),(R Z5452 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3045 121),(R Z6738 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4587,Z7846,Z4587,Z4587⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4832 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5243 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2428,(R Z5602 u96 96),Z2428,Z2428⟩,⟨Z3491,Z7077,Z3491,Z3491⟩⟩,⟨⟨Z523,Z4927,Z523,Z523⟩,⟨(R u65 Z1703 65),(R Z5335 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z5676,Z2663,Z2663⟩,⟨Z3758,(R Z7450 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1914,(R Z5400 u90 90),Z1914,Z1914⟩,⟨(R u103 Z2863 103),Z5794,(R u103 Z2863 103),(R u103 Z2863 103)⟩,⟨(R Z4259 u90 90),(R Z7691 u28 28),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩,⟨⟨Z986,(R Z5163 u84 84),Z986,Z986⟩,⟨Z2204,(R Z5488 u91 91),Z2204,Z2204⟩,⟨(R (R Z3232 u61 61) u64 64),Z6803,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4711⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4853,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5270,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u128 Z2500 128),(R Z5618 u96 96),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3551,Z7193,Z3551,Z3551⟩⟩,⟨⟨(R u44 Z564 44),(R Z4949 u90 90),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1765,(R (R Z5351 u90 90) u96 96),Z1765,Z1765⟩,⟨Z2679,Z5700,Z2679,Z2679⟩,⟨Z3805,Z7515,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R (R Z5095 u84 84) u91 91),(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z5416 u90 90),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u128 Z2912 128),Z5830,(R u128 Z2912 128),(R u128 Z2912 128)⟩,⟨(R Z4367 u91 91),(R Z7739 u28 28),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩,⟨⟨(R Z1074 u69 69),(R Z5183 u84 84),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u44 Z2244 44),(R Z5511 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z6839 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4786 u90 90) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z5203 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2264 44),Z5552,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z5638 u96 96),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3663,Z7338,Z3663,Z3663⟩⟩,⟨⟨Z625,(R Z4987 u96 96),Z625,Z625⟩,⟨(R u44 Z1827 44),(R Z5372 u90 90),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2717 u84 84),Z5755,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3861,Z7585,Z3861,Z3861⟩⟩,⟨⟨Z877,(R (R Z5120 u84 84) u96 96),Z877,Z877⟩,⟨Z2067,(R (R Z5437 u91 91) u96 96),Z2067,Z2067⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5860,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4463 u96 96),Z7781,(R Z4463 u96 96),(R Z4463 u96 96)⟩⟩⟩,⟨⟨⟨Z141,(R Z4812 u91 91),Z141,Z141⟩,⟨Z1200,Z5228,Z1200,Z1200⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5590 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3427,(R Z6999 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z470,(R (R Z4908 u84 84) u96 96),Z470,Z470⟩,⟨Z1614,(R (R Z5323 u90 90) u91 91),Z1614,Z1614⟩,⟨Z2642,Z5659,Z2642,Z2642⟩,⟨Z3727,(R Z7401 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z679,(R Z5065 u84 84),Z679,Z679⟩,⟨Z1871,(R Z5388 u90 90),Z1871,Z1871⟩,⟨Z2826,Z5777,Z2826,Z2826⟩,⟨(R Z4123 u84 84),Z7626,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5145 u84 84),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2128 121),(R Z5462 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),Z6753,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4611⟩⟩,⟨⟨⟨Z247,(R Z4836 u96 96),Z247,Z247⟩,⟨(R u30 Z1305 30),Z5247,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2439,(R Z5606 u96 96),Z2439,Z2439⟩,⟨Z3501,(R Z7130 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),(R (R Z4937 u90 90) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R u98 Z1743 98),(R Z5339 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2667,Z5684,Z2667,Z2667⟩,⟨Z3775,Z7459,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5081 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z5404 u90 90),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2878,Z5799,Z2878,Z2878⟩,⟨(R Z4279 u90 90),(R Z7696 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩,⟨⟨(R Z995 u28 28),(R Z5169 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2230,(R Z5496 u91 91),Z2230,Z2230⟩,⟨(R u128 Z3242 128),Z6809,(R u128 Z3242 128),(R u128 Z3242 128)⟩,Z4734⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,Z5277,Z1490,Z1490⟩,⟨(R u57 Z2512 57),(R Z5622 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7213,Z3570,Z3570⟩⟩,⟨⟨Z577,(R Z4954 u91 91),Z577,Z577⟩,⟨(R Z1790 u39 39),(R Z5355 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2683,Z5704,Z2683,Z2683⟩,⟨Z3823,(R Z7522 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z811,(R (R Z5101 u84 84) u91 91),Z811,Z811⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5420 u91 91),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2923,Z5837,Z2923,Z2923⟩,⟨Z4395,(R Z7751 u28 28),Z4395,Z4395⟩⟩,⟨⟨(R u30 Z1078 30),(R Z5187 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u44 Z2248 44),(R Z5515 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3318,(R Z6845 u28 28),Z3318,Z3318⟩,(R Z4765 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4790 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5207 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z5567,Z2295,Z2295⟩,⟨Z3384,Z6931,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),Z4888,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,Z5310,Z1563,Z1563⟩,⟨(R u98 Z2602 98),(R Z5642 u96 96),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3675,(R Z7353 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z644,Z4995,Z644,Z644⟩,⟨Z1837,(R Z5376 u90 90),Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),Z5759,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z887,(R (R Z5124 u84 84) u96 96),Z887,Z887⟩,⟨Z2083,(R (R Z5441 u91 91) u96 96),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z5867,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4499,Z7790,Z4499,Z4499⟩⟩⟩,⟨⟨⟨Z164,Z4819,Z164,Z164⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R Z5235 u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2402,(R Z5594 u96 96),Z2402,Z2402⟩,⟨Z3443,Z7022,Z3443,Z3443⟩⟩,⟨⟨(R Z488 u66 66),(R Z4915 u84 84),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u1 Z1674 1),(R (R Z5327 u90 90) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z5666,Z2646,Z2646⟩,⟨Z3735,Z7421,Z3735,Z3735⟩⟩,⟨⟨(R Z699 u94 94),(R Z5069 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1895 u39 39),(R Z5392 u90 90),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨Z2834,Z5782,Z2834,Z2834⟩,⟨(R Z4187 u84 84),(R Z7633 u28 28),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨Z971,(R Z5152 u84 84),Z971,Z971⟩,⟨(R u98 Z2171 98),(R Z5471 u91 91),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6783 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4635⟩⟩,⟨⟨⟨Z271,Z4840,Z271,Z271⟩,⟨(R Z1363 u28 28),Z5251,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2459 44),(R Z5610 u96 96),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3512,Z7140,Z3512,Z3512⟩⟩,⟨⟨Z548,(R Z4941 u90 90),Z548,Z548⟩,⟨(R u98 Z1750 98),(R (R Z5343 u90 90) u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2671,Z5690,Z2671,Z2671⟩,⟨Z3782,Z7490,Z3782,Z3782⟩⟩,⟨⟨Z770,(R (R Z5085 u84 84) u90 90),Z770,Z770⟩,⟨(R u98 Z1957 98),(R Z5408 u90 90),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2897,Z5809,Z2897,Z2897⟩,⟨(R Z4305 u90 90),Z7703,(R Z4305 u90 90),(R Z4305 u90 90)⟩⟩,⟨⟨Z1046,(R Z5175 u84 84),Z1046,Z1046⟩,⟨Z2235,(R Z5502 u91 91),Z2235,Z2235⟩,⟨(R u128 Z3247 128),Z6816,(R u128 Z3247 128),(R u128 Z3247 128)⟩,Z4744⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4867,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5281,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z5626 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7250 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z584,(R Z4960 u91 91),Z584,Z584⟩,⟨(R u103 Z1796 103),(R Z5359 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2693,Z5712,Z2693,Z2693⟩,⟨Z3827,(R Z7529 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z840 65),(R Z5106 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2042,(R Z5424 u91 91),Z2042,Z2042⟩,⟨(R u57 Z2940 57),Z5843,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4421 u96 96),(R Z7756 u28 28),(R Z4421 u96 96),(R Z4421 u96 96)⟩⟩,⟨⟨(R u30 Z1087 30),(R Z5191 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u44 Z2252 44),(R Z5519 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3328,Z6851,Z3328,Z3328⟩,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4779,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5196 u90 90),Z1114,Z1114⟩,⟨(R u44 Z2257 44),Z5531,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3352,Z6876,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),Z4873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5291,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2550 121),(R Z5631 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7256 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z595 u108 108),(R Z4980 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u103 Z1808 103),(R Z5364 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2700,Z5736,Z2700,Z2700⟩,⟨Z3833,Z7559,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z851 65),(R Z5112 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2053 u39 39),(R Z5429 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4437 u96 96),(R Z7762 u28 28),(R Z4437 u96 96),(R Z4437 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4795 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,(R Z5215 u91 91),Z1189,Z1189⟩,⟨(R (R Z2319 u46 46) u61 61),Z5576,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨Z456,Z4899,Z456,Z456⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R Z5316 u90 90) u91 91),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2623,(R Z5647 u96 96),Z2623,Z2623⟩,⟨Z3692,Z7365,Z3692,Z3692⟩⟩,⟨⟨Z652,Z5044,Z652,Z652⟩,⟨Z1850,(R Z5381 u90 90),Z1850,Z1850⟩,⟨Z2761,Z5769,Z2761,Z2761⟩,⟨Z3883,Z7598,Z3883,Z3883⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5131 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u121 Z2115 121),(R Z5449 u91 91),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z6725,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4543,Z7830,Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R Z4829 u96 96),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨Z1235,(R Z5240 u96 96),Z1235,Z1235⟩,⟨Z2417,(R Z5599 u96 96),Z2417,Z2417⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z514,Z4923,Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z5332 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z5671,Z2660,Z2660⟩,⟨Z3754,(R Z7446 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5074 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1905,(R Z5397 u90 90),Z1905,Z1905⟩,⟨(R u103 Z2854 103),Z5787,(R u103 Z2854 103),(R u103 Z2854 103)⟩,⟨Z4231,Z7685,Z4231,Z4231⟩⟩,⟨⟨Z980,(R Z5159 u84 84),Z980,Z980⟩,⟨(R u44 Z2196 44),(R Z5480 u91 91),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6796 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,Z4671⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4847,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),Z5265,(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u128 Z2488 128),(R Z5615 u96 96),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩,⟨⟨Z557,(R Z4946 u90 90),Z557,Z557⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5348 u90 90) u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2676,Z5697,Z2676,Z2676⟩,⟨Z3789,Z7499,Z3789,Z3789⟩⟩,⟨⟨Z780,(R (R Z5092 u84 84) u91 91),Z780,Z780⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5413 u90 90),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5820,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4343 u91 91),(R Z7735 u28 28),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5180 u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2240 u108 108),(R Z5508 u91 91),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z6834,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩,(R (R Z4755 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4783,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5200 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u44 Z2261 44),Z5544,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3359,Z6911,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),Z4881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5296,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z5635 u96 96),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3647,(R Z7297 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z599,(R Z4984 u96 96),Z599,Z599⟩,⟨Z1824,(R Z5369 u90 90),Z1824,Z1824⟩,⟨Z2709,Z5751,Z2709,Z2709⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z859,(R (R Z5117 u84 84) u96 96),Z859,Z859⟩,⟨(R u103 Z2058 103),(R (R Z5434 u91 91) u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2961 121),Z5854,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4451 u96 96),Z7777,(R Z4451 u96 96),(R Z4451 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4799 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1195,(R Z5221 u91 91),Z1195,Z1195⟩,⟨Z2336,(R Z5587 u96 96),Z2336,Z2336⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z462,(R (R Z4905 u84 84) u90 90),Z462,Z462⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5320 u90 90) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2635,(R Z5651 u96 96),Z2635,Z2635⟩,⟨Z3710,Z7390,Z3710,Z3710⟩⟩,⟨⟨Z663,(R Z5061 u84 84),Z663,Z663⟩,⟨(R u98 Z1860 98),(R Z5385 u90 90),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2769 u118 118) u125 125),Z5773,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4059 u90 90),Z7613,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩,⟨⟨Z938,(R Z5136 u84 84),Z938,Z938⟩,⟨(R u121 Z2123 121),(R Z5453 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6749,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4595,Z7848,Z4595,Z4595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4833 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5244 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2429 103),(R Z5603 u96 96),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3495,(R Z7097 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z4928,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u98 Z1739 98),(R Z5336 u90 90),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2664,Z5677,Z2664,Z2664⟩,⟨Z3759,(R Z7451 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5078 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1922 u69 69),(R Z5401 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u103 Z2865 103),Z5796,(R u103 Z2865 103),(R u103 Z2865 103)⟩,⟨(R (R Z4263 u90 90) u96 96),(R Z7692 u28 28),(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩,⟨⟨Z989,(R Z5164 u84 84),Z989,Z989⟩,⟨Z2207,(R Z5489 u91 91),Z2207,Z2207⟩,⟨(R (R Z3233 u61 61) u64 64),Z6804,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4719⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4854,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5619 u96 96),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3564,Z7202,Z3564,Z3564⟩⟩,⟨⟨Z573,(R Z4950 u90 90),Z573,Z573⟩,⟨Z1773,(R Z5352 u90 90),Z1773,Z1773⟩,⟨Z2680,Z5701,Z2680,Z2680⟩,⟨Z3806,Z7517,Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5096 u84 84) u91 91),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z5417 u90 90),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u128 Z2913 128),Z5833,(R u128 Z2913 128),(R u128 Z2913 128)⟩,⟨(R Z4371 u96 96),(R Z7740 u28 28),(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5184 u84 84),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u44 Z2245 44),(R Z5512 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z6841 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4787 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),(R Z5204 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2266 44),Z5558,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),Z4885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z5304,Z1557,Z1557⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z5639 u96 96),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨Z3671,(R Z7343 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z631,(R Z4988 u96 96),Z631,Z631⟩,⟨Z1828,(R Z5373 u90 90),Z1828,Z1828⟩,⟨(R Z2718 u84 84),Z5756,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3862,Z7586,Z3862,Z3862⟩⟩,⟨⟨Z879,(R (R Z5121 u84 84) u96 96),Z879,Z879⟩,⟨Z2068,(R (R Z5438 u91 91) u96 96),Z2068,Z2068⟩,⟨Z3018,Z5861,Z3018,Z3018⟩,⟨(R Z4467 u96 96),Z7782,(R Z4467 u96 96),(R Z4467 u96 96)⟩⟩⟩,⟨⟨⟨Z161,(R Z4813 u96 96),Z161,Z161⟩,⟨Z1201,Z5230,Z1201,Z1201⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5591 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3428,Z7003,Z3428,Z3428⟩⟩,⟨⟨Z473,(R Z4911 u84 84),Z473,Z473⟩,⟨(R u30 Z1620 30),(R (R Z5324 u90 90) u91 91),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2643,Z5661,Z2643,Z2643⟩,⟨Z3729,Z7409,Z3729,Z3729⟩⟩,⟨⟨Z680,(R Z5066 u84 84),Z680,Z680⟩,⟨Z1879,(R Z5389 u90 90),Z1879,Z1879⟩,⟨Z2827,Z5779,Z2827,Z2827⟩,⟨(R (R Z4131 u84 84) u91 91),Z7630,(R (R Z4131 u84 84) u91 91),(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5148 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z2131,(R Z5464 u91 91),Z2131,Z2131⟩,⟨(R u121 Z3058 121),(R Z6754 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4619⟩⟩,⟨⟨⟨Z268,(R Z4837 u96 96),Z268,Z268⟩,⟨(R (R Z1312 u28 28) u58 58),Z5248,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u103 Z2441 103),(R Z5607 u96 96),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3505,(R Z7132 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z4938 u90 90),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R u98 Z1744 98),(R (R Z5340 u90 90) u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2668,Z5687,Z2668,Z2668⟩,⟨Z3776,Z7480,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5082 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5405 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z5800,Z2884,Z2884⟩,⟨(R Z4283 u90 90),Z7699,(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩,⟨⟨(R Z996 u28 28),(R Z5170 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2232,(R Z5497 u91 91),Z2232,Z2232⟩,⟨(R u128 Z3244 128),Z6811,(R u128 Z3244 128),(R u128 Z3244 128)⟩,(R Z4735 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5278,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R Z5623 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩,⟨⟨Z578,(R Z4956 u91 91),Z578,Z578⟩,⟨(R Z1791 u39 39),(R Z5356 u90 90),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2684,Z5705,Z2684,Z2684⟩,⟨Z3824,(R Z7524 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5102 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2024 103),(R Z5421 u91 91),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u128 Z2924 128),Z5838,(R u128 Z2924 128),(R u128 Z2924 128)⟩,⟨Z4399,(R Z7752 u28 28),Z4399,Z4399⟩⟩,⟨⟨Z1079,(R Z5188 u84 84),Z1079,Z1079⟩,⟨(R u44 Z2249 44),(R Z5516 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3322,(R Z6846 u28 28),Z3322,Z3322⟩,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4791 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5208 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2306,Z5569,Z2306,Z2306⟩,⟨Z3385,(R Z6936 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z436,Z4889,Z436,Z436⟩,⟨Z1564,Z5311,Z1564,Z1564⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5643 u96 96),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3677,(R Z7355 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5018,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u44 Z1838 44),(R Z5377 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5760,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7592 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z897,(R (R Z5125 u84 84) u96 96),Z897,Z897⟩,⟨(R u57 Z2086 57),(R (R Z5442 u91 91) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z5868,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4511,Z7794,Z4511,Z4511⟩⟩⟩,⟨⟨⟨Z165,Z4825,Z165,Z165⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5236 u96 96),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2404,(R Z5595 u96 96),Z2404,Z2404⟩,⟨Z3445,Z7024,Z3445,Z3445⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4918 u84 84),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5328 u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2647,Z5667,Z2647,Z2647⟩,⟨Z3737,(R Z7434 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5070 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u103 Z1898 103),(R Z5393 u90 90),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2836,Z5783,Z2836,Z2836⟩,⟨(R Z4191 u90 90),(R Z7643 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z973,(R Z5154 u84 84),Z973,Z973⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5472 u91 91),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u128 Z3102 128),Z6788,(R u128 Z3102 128),(R u128 Z3102 128)⟩,Z4639⟩⟩,⟨⟨⟨Z272,Z4842,Z272,Z272⟩,⟨(R Z1364 u28 28),Z5253,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2461 44),(R Z5611 u96 96),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3515,Z7160,Z3515,Z3515⟩⟩,⟨⟨(R u44 Z550 44),(R Z4942 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u98 Z1752 98),(R (R Z5344 u90 90) u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2672,Z5691,Z2672,Z2672⟩,⟨Z3783,(R Z7491 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z771,(R (R Z5086 u84 84) u90 90),Z771,Z771⟩,⟨(R u98 Z1963 98),(R Z5409 u90 90),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5814,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4307 u90 90),Z7724,(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨Z1054,(R Z5176 u84 84),Z1054,Z1054⟩,⟨(R Z2236 u108 108),(R Z5504 u91 91),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3254,(R Z6819 u28 28),Z3254,Z3254⟩,Z4746⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5282,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2542 121),(R Z5627 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7251 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z586,(R Z4964 u91 91),Z586,Z586⟩,⟨(R u103 Z1797 103),(R Z5360 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2694,Z5714,Z2694,Z2694⟩,⟨Z3828,(R Z7530 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z843 65),(R Z5107 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2044,(R Z5425 u91 91),Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z5844,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4423 u96 96),(R Z7757 u28 28),(R Z4423 u96 96),(R Z4423 u96 96)⟩⟩,⟨⟨Z1088,(R Z5192 u84 84),Z1088,Z1088⟩,⟨(R u44 Z2253 44),(R Z5520 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3333,Z6854,Z3333,Z3333⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5197 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u44 Z2258 44),Z5532,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3353,Z6881,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),Z4874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5292,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2551 121),(R Z5632 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3642,Z7258,Z3642,Z3642⟩⟩,⟨⟨(R Z596 u108 108),(R Z4981 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1815 u67 67),(R Z5366 u90 90),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2703,Z5737,Z2703,Z2703⟩,⟨Z3835,Z7564,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z853 65),(R Z5114 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2054 u39 39),(R (R Z5431 u91 91) u96 96),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u121 Z2955 121),Z5850,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4439 u96 96),(R Z7766 u28 28),(R Z4439 u96 96),(R Z4439 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4796 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,(R Z5216 u91 91),Z1191,Z1191⟩,⟨(R (R Z2320 u46 46) u61 61),Z5580,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R Z6972 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z458,Z4901,Z458,Z458⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5317 u90 90) u91 91),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2630,(R Z5648 u96 96),Z2630,Z2630⟩,⟨Z3696,Z7367,Z3696,Z3696⟩⟩,⟨⟨Z653,(R (R Z5057 u84 84) u90 90),Z653,Z653⟩,⟨Z1851,(R Z5382 u90 90),Z1851,Z1851⟩,⟨Z2764,Z5770,Z2764,Z2764⟩,⟨Z3884,Z7600,Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5132 u84 84),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z5450 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4551,Z7831,Z4551,Z4551⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z4830 u96 96),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨(R u57 Z1239 57),(R Z5241 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2422 u39 39),(R Z5600 u96 96),(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨Z3475,(R Z7058 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z515,(R Z4924 u96 96),Z515,Z515⟩,⟨(R u65 Z1700 65),(R Z5333 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z5673,Z2661,Z2661⟩,⟨Z3756,(R Z7447 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 Z1908 103),(R Z5398 u90 90),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u103 Z2857 103),Z5788,(R u103 Z2857 103),(R u103 Z2857 103)⟩,⟨Z4243,(R Z7688 u28 28),Z4243,Z4243⟩⟩,⟨⟨Z982,(R Z5160 u84 84),Z982,Z982⟩,⟨(R u44 Z2197 44),(R Z5483 u91 91),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3211,Z6799,Z3211,Z3211⟩,Z4679⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4848,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5266,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2489,(R Z5616 u96 96),Z2489,Z2489⟩,⟨Z3525,Z7185,Z3525,Z3525⟩⟩,⟨⟨(R u44 Z559 44),(R Z4947 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5349 u90 90) u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨Z2677,Z5698,Z2677,Z2677⟩,⟨Z3801,(R Z7502 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z783,(R (R Z5093 u84 84) u91 91),Z783,Z783⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5414 u90 90),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R u128 Z2909 128),Z5821,(R u128 Z2909 128),(R u128 Z2909 128)⟩,⟨(R Z4355 u91 91),(R Z7736 u28 28),(R Z4355 u91 91),(R Z4355 u91 91)⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5181 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2241,(R Z5509 u96 96),Z2241,Z2241⟩,⟨(R u128 (R u126 Z3292 126) 128),Z6836,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩,(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4784 u90 90) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),(R Z5201 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2262 44),Z5548,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),Z4882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5297,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5636 u96 96),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3651,Z7298,Z3651,Z3651⟩⟩,⟨⟨Z620,(R Z4985 u96 96),Z620,Z620⟩,⟨Z1825,(R Z5370 u90 90),Z1825,Z1825⟩,⟨(R Z2714 u84 84),Z5752,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3859,Z7579,Z3859,Z3859⟩⟩,⟨⟨Z864,(R (R Z5118 u84 84) u96 96),Z864,Z864⟩,⟨(R u103 Z2059 103),(R (R Z5435 u91 91) u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2962 121),Z5855,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4455 u96 96),Z7779,(R Z4455 u96 96),(R Z4455 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4800 u91 91) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1197,(R Z5222 u96 96),Z1197,Z1197⟩,⟨Z2339,(R Z5588 u96 96),Z2339,Z2339⟩,⟨Z3424,(R Z6994 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z463,(R (R Z4906 u84 84) u91 91),Z463,Z463⟩,⟨(R u30 Z1608 30),(R (R Z5321 u90 90) u91 91),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2637,(R Z5652 u96 96),Z2637,Z2637⟩,⟨Z3713,Z7391,Z3713,Z3713⟩⟩,⟨⟨(R u30 Z664 30),(R Z5063 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1863,(R Z5386 u90 90),Z1863,Z1863⟩,⟨(R (R Z2770 u118 118) u125 125),Z5774,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨(R Z4071 u96 96),Z7615,(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨Z940,(R Z5141 u84 84),Z940,Z940⟩,⟨(R u121 Z2125 121),(R Z5454 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6750,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4599,Z7852,Z4599,Z4599⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4834 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5245 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u103 Z2432 103),(R Z5604 u96 96),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3498,(R Z7118 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4931,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u98 Z1740 98),(R Z5337 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2665,Z5678,Z2665,Z2665⟩,⟨Z3762,Z7456,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5079 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R Z5402 u90 90),Z1924,Z1924⟩,⟨(R u103 Z2868 103),Z5797,(R u103 Z2868 103),(R u103 Z2868 103)⟩,⟨(R Z4271 u90 90),(R Z7694 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩,⟨⟨(R Z992 u28 28),(R Z5166 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2226,(R Z5492 u91 91),Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),Z6807,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4727⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z4857,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1461,Z5274,Z1461,Z1461⟩,⟨Z2507,(R Z5620 u96 96),Z2507,Z2507⟩,⟨Z3568,Z7204,Z3568,Z3568⟩⟩,⟨⟨Z574,(R Z4951 u90 90),Z574,Z574⟩,⟨(R Z1787 u39 39),(R Z5353 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2681,Z5702,Z2681,Z2681⟩,⟨Z3808,Z7519,Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R (R Z5097 u84 84) u91 91),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5418 u91 91) u96 96),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u128 Z2921 128),Z5835,(R u128 Z2921 128),(R u128 Z2921 128)⟩,⟨Z4379,(R Z7748 u28 28),Z4379,Z4379⟩⟩,⟨⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨(R u44 Z2246 44),(R Z5513 u96 96),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z6842 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩,(R Z4763 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4788 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z5205 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2267 44),Z5559,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),Z4886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z5305,Z1558,Z1558⟩,⟨(R u98 Z2589 98),(R Z5640 u96 96),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3672,Z7344,Z3672,Z3672⟩⟩,⟨⟨Z632,(R Z4989 u96 96),Z632,Z632⟩,⟨(R u44 Z1835 44),(R Z5374 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2719,Z5757,Z2719,Z2719⟩,⟨Z3864,(R Z7588 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z882,(R (R Z5122 u84 84) u96 96),Z882,Z882⟩,⟨Z2073,(R (R Z5439 u91 91) u96 96),Z2073,Z2073⟩,⟨(R u57 Z3019 57),Z5864,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4471,Z7788,Z4471,Z4471⟩⟩⟩,⟨⟨⟨Z162,Z4816,Z162,Z162⟩,⟨Z1203,Z5233,Z1203,Z1203⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5592 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3430,Z7004,Z3430,Z3430⟩⟩,⟨⟨Z479,(R Z4912 u84 84),Z479,Z479⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5325 u90 90) u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2644,Z5663,Z2644,Z2644⟩,⟨Z3732,(R Z7413 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨(R Z1893 u39 39),(R Z5390 u90 90),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2830,Z5780,Z2830,Z2830⟩,⟨(R (R Z4137 u84 84) u96 96),Z7631,(R (R Z4137 u84 84) u96 96),(R (R Z4137 u84 84) u96 96)⟩⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5150 u84 84),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z2136,(R Z5466 u91 91),Z2136,Z2136⟩,⟨(R Z3069 u91 91),Z6779,(R Z3069 u91 91),(R Z3069 u91 91)⟩,Z4623⟩⟩,⟨⟨⟨Z269,Z4838,Z269,Z269⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨(R Z2450 u79 79),(R Z5608 u96 96),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3506,(R Z7135 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z546,(R (R Z4939 u90 90) u96 96),Z546,Z546⟩,⟨(R u98 Z1746 98),(R (R Z5341 u90 90) u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2669,Z5688,Z2669,Z2669⟩,⟨Z3778,Z7481,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5083 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z5406 u90 90),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z2885,Z5801,Z2885,Z2885⟩,⟨(R Z4291 u90 90),Z7700,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨Z2233,(R Z5498 u91 91),Z2233,Z2233⟩,⟨(R u128 Z3245 128),Z6813,(R u128 Z3245 128),(R u128 Z3245 128)⟩,(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4865,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5279,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z5624 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,(R Z7217 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z580,(R Z4957 u91 91),Z580,Z580⟩,⟨(R u103 Z1792 103),(R Z5357 u90 90),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2685,Z5706,Z2685,Z2685⟩,⟨Z3825,(R Z7526 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z817 1),(R Z5104 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z5422 u91 91),Z2030,Z2030⟩,⟨(R Z2927 u118 118),Z5840,(R Z2927 u118 118),(R Z2927 u118 118)⟩,⟨Z4407,(R Z7753 u28 28),Z4407,Z4407⟩⟩,⟨⟨(R u30 Z1081 30),(R Z5189 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u44 Z2250 44),(R Z5517 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3323,(R Z6847 u28 28),Z3323,Z3323⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z4792 u90 90),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5209 u91 91) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z5571,Z2310,Z2310⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨Z440,Z4891,Z440,Z440⟩,⟨Z1566,(R (R Z5313 u90 90) u91 91),Z1566,Z1566⟩,⟨Z2613,(R Z5644 u96 96),Z2613,Z2613⟩,⟨Z3689,(R Z7357 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5033,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u98 Z1845 98),(R Z5378 u90 90),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5761,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3880,(R Z7594 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5126 u84 84) u96 96),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5444 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z5869,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4523,Z7796,Z4523,Z4523⟩⟩⟩,⟨⟨⟨Z166,(R Z4826 u96 96),Z166,Z166⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5237 u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2407,(R Z5596 u96 96),Z2407,Z2407⟩,⟨Z3469,Z7026,Z3469,Z3469⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4919 u84 84),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5329 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2648,Z5668,Z2648,Z2648⟩,⟨Z3738,Z7439,Z3738,Z3738⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5071 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u103 Z1899 103),(R Z5394 u90 90),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2843,Z5784,Z2843,Z2843⟩,⟨(R Z4195 u91 91),(R Z7647 u28 28),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩,⟨⟨Z974,(R Z5155 u84 84),Z974,Z974⟩,⟨Z2189,(R Z5474 u91 91),Z2189,Z2189⟩,⟨(R u128 Z3104 128),Z6791,(R u128 Z3104 128),(R u128 Z3104 128)⟩,Z4647⟩⟩,⟨⟨⟨Z293,Z4843,Z293,Z293⟩,⟨(R Z1365 u28 28),Z5257,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,(R Z5612 u96 96),Z2463,Z2463⟩,⟨Z3517,Z7164,Z3517,Z3517⟩⟩,⟨⟨Z551,(R Z4943 u90 90),Z551,Z551⟩,⟨(R u98 Z1755 98),(R (R Z5345 u90 90) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2673,Z5692,Z2673,Z2673⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩,⟨⟨Z774,(R (R Z5087 u84 84) u90 90),Z774,Z774⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5410 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5815,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4311 u90 90),Z7725,(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨Z1056,(R Z5177 u84 84),Z1056,Z1056⟩,⟨(R Z2237 u108 108),(R Z5505 u91 91),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3255,(R Z6829 u28 28),Z3255,Z3255⟩,Z4748⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4869,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5284,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2544 121),(R Z5628 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7252 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z589,(R Z4966 u96 96),Z589,Z589⟩,⟨Z1799,(R Z5361 u90 90),Z1799,Z1799⟩,⟨Z2695,Z5716,Z2695,Z2695⟩,⟨Z3829,Z7534,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z845 65),(R Z5108 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2046,(R Z5426 u91 91),Z2046,Z2046⟩,⟨(R u57 Z2945 57),Z5845,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4427 u96 96),(R Z7758 u28 28),(R Z4427 u96 96),(R Z4427 u96 96)⟩⟩,⟨⟨Z1103,(R (R Z5193 u90 90) u91 91),Z1103,Z1103⟩,⟨(R u44 Z2254 44),Z5522,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3335,Z6864,Z3335,Z3335⟩,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4781,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5198 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u44 Z2259 44),Z5535,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3355,(R Z6891 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),Z4875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5293,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2556,(R Z5633 u96 96),Z2556,Z2556⟩,⟨Z3644,Z7260,Z3644,Z3644⟩⟩,⟨⟨(R Z597 u108 108),(R Z4982 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1818,(R Z5367 u90 90),Z1818,Z1818⟩,⟨Z2704,Z5744,Z2704,Z2704⟩,⟨Z3837,Z7566,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5115 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u39 39),(R (R Z5432 u91 91) u96 96),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2956 121),Z5851,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4443 u96 96),(R Z7767 u28 28),(R Z4443 u96 96),(R Z4443 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4797 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,(R Z5218 u91 91),Z1193,Z1193⟩,⟨(R Z2321 u61 61),Z5584,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3415,Z6976,Z3415,Z3415⟩⟩,⟨⟨Z459,Z4903,Z459,Z459⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5318 u90 90) u91 91),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2632,(R Z5649 u96 96),Z2632,Z2632⟩,⟨Z3707,Z7383,Z3707,Z3707⟩⟩,⟨⟨Z654,(R (R Z5058 u84 84) u91 91),Z654,Z654⟩,⟨(R u98 Z1856 98),(R Z5383 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z5771,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3885,Z7603,Z3885,Z3885⟩⟩,⟨⟨Z917,(R Z5133 u84 84),Z917,Z917⟩,⟨(R u121 Z2119 121),(R Z5451 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6733,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4579,Z7834,Z4579,Z4579⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R Z4831 u96 96),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R u57 Z1242 57),(R Z5242 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2423 u39 39),(R Z5601 u96 96),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3489,(R Z7072 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨(R u65 Z1701 65),(R Z5334 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z5674,Z2662,Z2662⟩,⟨Z3757,(R Z7448 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5076 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u103 Z1911 103),(R Z5399 u90 90),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2862,Z5793,Z2862,Z2862⟩,⟨(R (R Z4255 u90 90) u91 91),(R Z7690 u28 28),(R (R Z4255 u90 90) u91 91),(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨Z983,(R Z5162 u84 84),Z983,Z983⟩,⟨(R u44 Z2198 44),(R Z5486 u91 91),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3231,Z6801,Z3231,Z3231⟩,Z4691⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4850,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),Z5268,(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨(R u128 Z2490 128),(R Z5617 u96 96),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3545,(R Z7192 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u44 Z561 44),(R Z4948 u90 90),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u98 (R Z1764 u66 66) 98),(R (R Z5350 u90 90) u96 96),(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2678,Z5699,Z2678,Z2678⟩,⟨Z3803,(R Z7512 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z797,(R (R Z5094 u84 84) u91 91),Z797,Z797⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5415 u90 90),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2911,Z5822,Z2911,Z2911⟩,⟨(R Z4359 u91 91),(R Z7738 u28 28),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5182 u84 84),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u44 Z2243 44),(R Z5510 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z6837,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩,(R Z4759 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4785 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1135 7),(R Z5202 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2263 44),Z5550,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z5637 u96 96),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3661,(R Z7322 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z621,(R Z4986 u96 96),Z621,Z621⟩,⟨(R u44 Z1826 44),(R Z5371 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2715 u84 84),Z5754,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3860,Z7581,Z3860,Z3860⟩⟩,⟨⟨Z875,(R (R Z5119 u84 84) u96 96),Z875,Z875⟩,⟨(R u103 Z2062 103),(R (R Z5436 u91 91) u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2963 121),Z5858,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4459 u96 96),Z7780,(R Z4459 u96 96),(R Z4459 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4806 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1198,Z5225,Z1198,Z1198⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5589 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3425,(R Z6996 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z467,(R Z4907 u84 84),Z467,Z467⟩,⟨(R u30 Z1609 30),(R (R Z5322 u90 90) u91 91),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2638,Z5654,Z2638,Z2638⟩,⟨Z3725,Z7398,Z3725,Z3725⟩⟩,⟨⟨(R u30 Z669 30),(R Z5064 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1869 u108 108),(R Z5387 u90 90),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,Z5776,Z2825,Z2825⟩,⟨Z4079,Z7625,Z4079,Z4079⟩⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5142 u84 84),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2126 121),(R Z5457 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z6751,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4607⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4835 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5246 u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u103 Z2438 103),(R Z5605 u96 96),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3500,(R Z7128 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z4932,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u98 Z1741 98),(R Z5338 u90 90),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2666,Z5679,Z2666,Z2666⟩,⟨Z3763,Z7458,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5080 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,(R Z5403 u90 90),Z1928,Z1928⟩,⟨(R Z2873 u87 87),Z5798,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨(R Z4275 u90 90),(R Z7695 u28 28),(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩,⟨⟨(R Z994 u28 28),(R Z5167 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2228,(R Z5493 u91 91),Z2228,Z2228⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4733 u84 84)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4859,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z5275,Z1487,Z1487⟩,⟨(R u57 Z2509 57),(R Z5621 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R Z7205 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z575,(R (R Z4953 u91 91) u96 96),Z575,Z575⟩,⟨(R Z1788 u39 39),(R Z5354 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2682,Z5703,Z2682,Z2682⟩,⟨Z3821,Z7520,Z3821,Z3821⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5100 u84 84) u91 91),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5419 u91 91),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u128 Z2922 128),Z5836,(R u128 Z2922 128),(R u128 Z2922 128)⟩,⟨Z4391,(R Z7749 u28 28),Z4391,Z4391⟩⟩,⟨⟨Z1077,(R Z5186 u84 84),Z1077,Z1077⟩,⟨(R u44 Z2247 44),(R Z5514 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z6843 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩,(R Z4764 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4789 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5206 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2268 44),Z5561,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3382,Z6929,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,Z5307,Z1560,Z1560⟩,⟨(R u98 Z2596 98),(R Z5641 u96 96),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3674,Z7348,Z3674,Z3674⟩⟩,⟨⟨Z635,(R Z4990 u96 96),Z635,Z635⟩,⟨(R u44 Z1836 44),(R Z5375 u90 90),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2735,Z5758,Z2735,Z2735⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z885,(R (R Z5123 u84 84) u96 96),Z885,Z885⟩,⟨(R Z2082 u72 72),(R (R Z5440 u91 91) u96 96),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u57 Z3020 57),Z5866,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4487,Z7789,Z4487,Z4487⟩⟩⟩,⟨⟨⟨Z163,Z4817,Z163,Z163⟩,⟨Z1205,Z5234,Z1205,Z1205⟩,⟨Z2401,(R Z5593 u96 96),Z2401,Z2401⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4914 u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z5326 u90 90) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z5665,Z2645,Z2645⟩,⟨Z3733,Z7418,Z3733,Z3733⟩⟩,⟨⟨Z689,(R Z5068 u84 84),Z689,Z689⟩,⟨(R Z1894 u39 39),(R Z5391 u90 90),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2832,Z5781,Z2832,Z2832⟩,⟨(R Z4167 u84 84),Z7632,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z5151 u84 84),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z5468 u91 91),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,⟨Z3071,Z6780,Z3071,Z3071⟩,Z4627⟩⟩,⟨⟨⟨Z270,Z4839,Z270,Z270⟩,⟨(R Z1362 u28 28),Z5250,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,(R Z5609 u96 96),Z2454,Z2454⟩,⟨Z3509,(R Z7136 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z547,(R Z4940 u90 90),Z547,Z547⟩,⟨(R u98 Z1749 98),(R (R Z5342 u90 90) u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2670,Z5689,Z2670,Z2670⟩,⟨Z3780,Z7482,Z3780,Z3780⟩⟩,⟨⟨Z758,(R (R Z5084 u84 84) u90 90),Z758,Z758⟩,⟨(R u98 Z1951 98),(R Z5407 u90 90),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2888,Z5802,Z2888,Z2888⟩,⟨(R Z4295 u90 90),Z7702,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩,⟨⟨Z1044,(R Z5173 u84 84),Z1044,Z1044⟩,⟨Z2234,(R Z5500 u91 91),Z2234,Z2234⟩,⟨(R u128 Z3246 128),Z6815,(R u128 Z3246 128),(R u128 Z3246 128)⟩,Z4742⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5280,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z5625 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3575,(R Z7248 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z583,(R Z4959 u91 91),Z583,Z583⟩,⟨Z1793,(R Z5358 u90 90),Z1793,Z1793⟩,⟨Z2686,Z5707,Z2686,Z2686⟩,⟨Z3826,(R Z7528 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u1 Z823 1),(R Z5105 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2041,(R Z5423 u91 91),Z2041,Z2041⟩,⟨(R u57 Z2939 57),Z5841,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4411,(R Z7754 u28 28),Z4411,Z4411⟩⟩,⟨⟨Z1082,(R Z5190 u84 84),Z1082,Z1082⟩,⟨(R u44 Z2251 44),(R Z5518 u96 96),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩,(R Z4771 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4793 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z5210 u91 91),Z1182,Z1182⟩,⟨(R (R Z2316 u46 46) u61 61),Z5572,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R Z6949 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z452,Z4892,Z452,Z452⟩,⟨Z1571,(R (R (R Z5314 u90 90) u91 91) u96 96),Z1571,Z1571⟩,⟨Z2619,(R Z5645 u96 96),Z2619,Z2619⟩,⟨Z3690,(R Z7359 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5037,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u98 Z1847 98),(R Z5379 u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5766,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z7595 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5128 u84 84),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u57 Z2095 57),(R Z5447 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3030 57),Z5871,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4527,Z7825,Z4527,Z4527⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z4827 u96 96),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5238 u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2411,(R Z5597 u96 96),Z2411,Z2411⟩,⟨Z3470,Z7034,Z3470,Z3470⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4920 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5330 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2649,Z5669,Z2649,Z2649⟩,⟨Z3739,Z7442,Z3739,Z3739⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5072 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u103 Z1900 103),(R Z5395 u90 90),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R Z2848 u39 39),Z5785,(R Z2848 u39 39),(R Z2848 u39 39)⟩,⟨(R Z4203 u96 96),(R Z7649 u28 28),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩,⟨⟨Z976,(R Z5156 u84 84),Z976,Z976⟩,⟨(R u44 Z2191 44),(R Z5477 u91 91),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3106,Z6793,Z3106,Z3106⟩,Z4659⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4845,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R Z1366 u28 28),Z5259,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2472 44),(R Z5613 u96 96),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3519,Z7172,Z3519,Z3519⟩⟩,⟨⟨(R u44 Z553 44),(R Z4944 u90 90),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5346 u90 90) u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨Z2674,Z5693,Z2674,Z2674⟩,⟨Z3786,Z7496,Z3786,Z3786⟩⟩,⟨⟨Z777,(R (R Z5088 u84 84) u91 91),Z777,Z777⟩,⟨(R u103 (R u71 Z2007 71) 103),(R Z5411 u90 90),(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5816,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4319 u91 91) u96 96),Z7730,(R (R Z4319 u91 91) u96 96),(R (R Z4319 u91 91) u96 96)⟩⟩,⟨⟨Z1058,(R Z5178 u84 84),Z1058,Z1058⟩,⟨(R Z2238 u108 108),(R Z5506 u91 91),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3256,Z6830,Z3256,Z3256⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4870,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5286,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),(R Z5629 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,(R Z7254 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z593,Z4977,Z593,Z593⟩,⟨(R u103 Z1802 103),(R Z5362 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2697,Z5723,Z2697,Z2697⟩,⟨Z3830,Z7537,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R Z5109 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2047,(R Z5427 u91 91),Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z5846,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4431 u96 96),(R Z7760 u28 28),(R Z4431 u96 96),(R Z4431 u96 96)⟩⟩,⟨⟨Z1105,(R Z5194 u90 90),Z1105,Z1105⟩,⟨(R u44 Z2255 44),Z5525,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3339,Z6867,Z3339,Z3339⟩,Z4777⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33031 ok33031)
