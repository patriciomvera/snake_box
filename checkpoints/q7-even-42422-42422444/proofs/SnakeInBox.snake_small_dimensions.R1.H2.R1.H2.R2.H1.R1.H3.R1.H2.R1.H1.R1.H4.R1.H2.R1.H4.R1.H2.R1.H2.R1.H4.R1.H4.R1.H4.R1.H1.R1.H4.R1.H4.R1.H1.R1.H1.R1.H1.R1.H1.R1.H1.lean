import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 10805805200) (lf 8633913990591875072044) (lf 10805805200) (lf 10805805200)) (node (lf 69823216705583) (lf 137997836664840) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 720652913172807692) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 1053941277307781172) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630687883331) (lf 1130534358689366042) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 999880488116797460) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1053941275965161496) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 918836587021303866) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 138001863196740) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056379) (lf 7231952427191074488352) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897477251082) (lf 7379508363183486566428) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642841239) (lf 1053952271081799752) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104419007622332438) (lf 747672309632122888) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490077) (lf 8191210149419573297200) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 9150566939844758159404) (lf 15235113123) (lf 15235113123)) (node (lf 4362592305) (lf 1130507969470382092) (lf 4362592305) (lf 4362592305)) (node (lf 57731139018789) (lf 999876090070286348) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891648401540) (lf 102263642112058) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053937981860438178) (lf 963870381587300406) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259970569) (lf 1130500274499485732) (lf 57729259970569) (lf 57729259970569)) (node (lf 1076488969238724782) (lf 7010591492808599076886) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83417800140907063963435012) (lf 116553870213144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 1035930177333149754) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 1130534362313244752) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 909815090625691680) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635348) (lf 918820090991345692) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35737953558553) (lf 1053954471447314508) (lf 35737953558553) (lf 35737953558553)) (node (lf 16644735176) (lf 8191210127429340741640) (lf 16644735176) (lf 16644735176)) (node (lf 3195179) (lf 7674755362948341383224) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 8633913994989921583156) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 137998641971220) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 7010483405318030360596) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 136348502524000) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 918834387998048310) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 1130534359494672422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 999881587628425238) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 981901273039798296) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387139475112869908) (lf 1026937269984591936) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14027399313) (lf 7010429355525432049672) (lf 14027399313) (lf 14027399313)) (node (lf 3293449) (lf 855774093852000292) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 954848889352650780) (lf 103914386137229) (lf 103914386137229)) (node (lf 34638576050203) (lf 1053959969005453398) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 999873891047030792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506485) (lf 909831585313407038) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 8412670159695316156468) (lf 12416508069) (lf 12416508069)) (node (lf 125908377215173) (lf 1130525562327777302) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621361843598311496) (lf 792714905257377812) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 11879456909) (lf 1053928081825431576) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 918836583665762362) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 1130517867491098672) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 855768598575562778) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768329) (lf 126450683084824) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8456503360) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 7674539163777948139528) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227925) (lf 7231979452087373643814) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1026906485403975708) (lf 6375596055) (lf 6375596055)) (node (lf 9224227824150619963546) (lf 136347898544224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105784551419033653416149022) (lf 8781316788803793485836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 1071971067906097222) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 981879282807078956) (lf 1335331) (lf 1335331)) (node (lf 96114251527134608856825886) (lf 137997836943368) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 765688907164893196) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 7822257256844736544822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821732469624815622) (lf 1130500274231050272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291535) (lf 6272613643467817746454) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 918834384642424856) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 963872583295090746) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1130534361507938372) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 8191183119025716002848) (lf 1810621) (lf 1810621))) (node (node (lf 120409073885339) (lf 8486313007608072929308) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802505322647) (lf 1117002667207360584) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038103) (lf 792708305905909768) (lf 14967038103) (lf 14967038103)) (node (lf 3244321) (lf 7453340390867895566392) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 94566456492076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 1130525561656688652) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7010438369321756573716) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385041) (lf 126450682822667) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 1035927976698970166) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1130525563267301412) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973613744) (lf 8191183113528157863958) (lf 15973613744) (lf 15973613744))) (node (node (lf 117110136283283) (lf 126450682822680) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 981894675969933376) (lf 12550840499) (lf 12550840499)) (node (lf 1071978771065200842) (lf 5460866824533992112136) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3252619) (lf 909815092638990368) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 85768349941788) (lf 88521223397517) (lf 88521223397517)) (node (lf 66524279119897) (lf 981901273442500692) (lf 66524279119897) (lf 66524279119897)) (node (lf 1558297154224275482) (lf 7674728314962298044424) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 999900279326097464) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 981883680853590068) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1130534358286712852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135255904018658) (lf 8191075026037589147668) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1140957193) (lf 126452293746699) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 963870384271835190) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410282221763) (lf 1130511270018580522) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 7010483408616565243930) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 1053958868151468056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1035945568885194816) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 666607518621007880) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 90166933372964) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 954848891365916700) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414162721943142426) (lf 1117012562409160794) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 999903577860980798) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209157) (lf 3162479) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416508041) (lf 8043744285419708792884) (lf 12416508041) (lf 12416508041)) (node (lf 117111747289221) (lf 1130493676758532122) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545429098570) (lf 7453313349478921994260) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 94562295316504) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 102261024358458) (lf 7449600047) (lf 7449600047)) (node (lf 1495237412451287052) (lf 1130507972423172152) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130775) (lf 6789140497428692369440) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188949) (lf 1117018059967332376) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424767508503) (lf 126452293746752) (lf 65424767508503) (lf 65424767508503)) (node (lf 186922681532436) (lf 6493974564656153624584) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277079) (lf 8781505954281794551846) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793625) (lf 1116978477951549468) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107373) (lf 1130480481410842632) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099727) (lf 7010456379322219577356) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178821) (lf 8191291228506517274698) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1053936877918748716) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 1130485979237498892) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772475619) (lf 7010591487311040937996) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 126452897726488) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 8412553067204515938358) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 137999447277600) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 7231844335302459260950) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7748434236364146507923) (lf 100064014286872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450159) (lf 8634058113476532584506) (lf 1450159) (lf 1450159)) (node (lf 5302214727) (lf 16845176902) (lf 5302214727) (lf 5302214727)) (node (lf 8523604031) (lf 7453340377673756033056) (lf 8523604031) (lf 8523604031))) (node (node (lf 119859250954395) (lf 819740898383806492) (lf 119859250954395) (lf 119859250954395)) (node (lf 9076653869361651925142) (lf 981896875395989580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150857) (lf 828737102924939272) (lf 14430150857) (lf 14430150857)) (node (lf 3309861) (lf 8781505964177399201848) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 1116987274044571692) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1130488178797658132) (lf 13624713411) (lf 13624713411)) (node (lf 134155788370084) (lf 6789095454835348815892) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 385055) (lf 1035937874518523976) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 900819987475267638) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1103483074916057126) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 855766399552307222) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 954873077803057176) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 109959619084352) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 6272523563778688778248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326211) (lf 7010510435711887654948) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 1116978477548437532) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639157) (lf 8412697199984778100822) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 936823494653034504) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244337) (lf 8191237178713918963774) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1116991671687970868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853827) (lf 1130494776001740822) (lf 117111478853827) (lf 117111478853827)) (node (lf 135255904018598) (lf 6789140490831622602772) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 2214731785) (lf 85766202163224) (lf 2214731785) (lf 2214731785)) (node (lf 846771849111306380) (lf 1035927976699232310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129207314768067) (lf 1130525563669954602) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224480056518695862450) (lf 6789149501329412243482) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 1026938369496236056) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 1035947767908483136) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916739) (lf 7010438362724686807048) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 7010591501604692099110) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 981870487116922908) (lf 2214846491) (lf 2214846491)) (node (lf 103916399648923) (lf 1053962168028708954) (lf 103916399648923) (lf 103916399648923)) (node (lf 995415378645057692) (lf 6789068428839538032652) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3277113) (lf 8191291225207982391364) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205143286557491204) (lf 3309935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 981883683269722164) (lf 12416589961) (lf 12416589961)) (node (lf 7822338331541218279556) (lf 1130504671874973722) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407411962059) (lf 855765297758978068) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 94566456066072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 1116994970222854202) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 1130534360702631992) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577650871) (lf 7453232291282698944544) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 128651317035032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104703966975552176150) (lf 918844281589432392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804037) (lf 720650711867850760) (lf 14832804037) (lf 14832804037)) (node (lf 3162395) (lf 8781650069469870669862) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777233) (lf 8633886968994110799916) (lf 53328528777233) (lf 53328528777233)) (node (lf 12684992669) (lf 1130491476527284232) (lf 12684992669) (lf 12684992669)) (node (lf 14967029966) (lf 6125039685380314759180) (lf 14967029966) (lf 14967029966)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 918828890439909420) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 1130494775330652172) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772442787) (lf 8191210129628363997196) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 1035927978913873974) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082649251) (lf 837769594705231926) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120453641) (lf 137999447556128) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 720658410730946582) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 1053944574500093976) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450129) (lf 1116994970223116346) (lf 1450129) (lf 1450129)) (node (lf 7449731143) (lf 138002266128458) (lf 7449731143) (lf 7449731143)) (node (lf 1040449) (lf 882793492593016864) (lf 1040449) (lf 1040449))) (node (node (lf 18143888236565) (lf 8043618171436002656284) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 1117004865827766348) (lf 1515577) (lf 1515577)) (node (lf 136353804878024) (lf 8781478916191355863048) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260711) (lf 936849882932101176) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 819754096684089396) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 1130496974890811412) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 693635713455046676) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 1035947770123173978) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8043699250522946633782) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829174300739) (lf 1130514568285077542) (lf 58829174300739) (lf 58829174300739)) (node (lf 2007251) (lf 936831191234428950) (lf 2007251) (lf 2007251))) (node (node (lf 954862087049461892) (lf 109959619084312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 112158642372672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448525) (lf 5682263782215928414216) (lf 14027448525) (lf 14027448525)) (node (lf 3178761) (lf 792723701350400036) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 900805693824106524) (lf 103914654638229) (lf 103914654638229)) (node (lf 136351858475188) (lf 1035945568885276758) (lf 136351858475188) (lf 136351858475188)) (node (lf 120410684874907) (lf 7674755336560062316552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 936853181466984510) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (node (lf 12282355879) (lf 900818889976905780) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 1130507970141470742) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755017) (lf 6789149498030877360148) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 981870486713761816) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 1035927978309894198) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173263995074) (lf 1130507971886301232) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007221) (lf 7674674281662374150170) (lf 2007221) (lf 2007221))) (node (node (lf 117659959222406) (lf 119853210615832) (lf 117659959222406) (lf 117659959222406)) (node (lf 9002857885867424759956) (lf 125351037239360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8191029983444245594120) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 7674674288259443916838) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1035913683048071196) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 1117018059967332448) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 7453151215494289850380) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 999910174259494982) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3424627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166211170440) (lf 98964503003188) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172896167501956) (lf 1130514567479771162) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1126030764498763978) (lf 8191237155624174780436) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 3422724115) (lf 981883680853491736) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 900822188511789114) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1130517868430622782) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130745) (lf 7010555469509138186272) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 774704904257503260) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 981894676372734024) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 6272631650169745866760) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 8191210146121038413866) (lf 3293467) (lf 3293467))) (node (node (lf 87046200935750735069642768) (lf 8633895976193365557292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823350956091) (lf 1130500272620437512) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338081) (lf 720652910891106316) (lf 6510338081) (lf 6510338081)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 1319068) (lf 837764097147093036) (lf 1319068) (lf 1319068)) (node (lf 69823216705567) (lf 1130514566271811592) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 738667309400621068) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 837769590544482358) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687948871) (lf 1130493677161185312) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 5903651740395191353366) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 98964502642712) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622125) (lf 954865382027067450) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 1130517868833275972) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056413) (lf 828750297064472608) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 8043591149838238384156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 1117002666804510792) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038163) (lf 8191102041038283653128) (lf 14967038163) (lf 14967038163)) (node (lf 3522845) (lf 855780693203468336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 981879285223211052) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592289) (lf 137998105100300) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727339076) (lf 5903633724897170210836) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 918828892453732493) (lf 6442975239) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1053944579064430763) (lf 981884780365217846) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874249) (lf 1130504672546062372) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040730801) (lf 7231952421693516349462) (lf 16040730801) (lf 16040730801))) (node (node (lf 83418980732527781374738436) (lf 117653516058648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959840803) (lf 1053944575842664506) (lf 3959840803) (lf 3959840803)) (node (lf 14966972619) (lf 138003608305758) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 936836688792567840) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 954848888547180572) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524816023607) (lf 1117004866230616140) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 855758702970912776) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 8191291218610912624696) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 900818886352961588) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 1130514567077117972) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7231844334202947633172) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695919) (lf 9060728928) (lf 1695919) (lf 1695919)) (node (lf 103915460059277) (lf 8043735279319965663286) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385855918090) (lf 1130500274902138922) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 6125039693076896153626) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 116554675683352) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363446580124630417428) (lf 116556688949312) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 941365585509941392) (lf 666607516339306504) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 855774096133701668) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 8412670146501176623132) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814629418) (lf 1026940568519573594) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 5534689831825006821388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 8781560010671462629438) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 8486457135990288580660) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853765) (lf 137998776467478) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598295112) (lf 7010591491709087449108) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14026940557) (lf 85770362912792) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 954865381221597242) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 1130525564072607792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 999883785980395546) (lf 7986798647) (lf 7986798647))) (node (node (lf 31338296188951) (lf 128649974775832) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930791) (lf 1053967664244621376) (lf 34638441930791) (lf 34638441930791)) (node (lf 186922681647124) (lf 693629116385280008) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162391) (lf 855775193363628070) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 8634112140179386712092) (lf 6375858207) (lf 6375858207)) (node (lf 9224218816401005428890) (lf 1053967665586847844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105785658228184424664121374) (lf 5903633720499123699724) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309887) (lf 122052770775110) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 94564442964012) (lf 2617548835) (lf 2617548835)) (node (lf 96114251527134608588390430) (lf 1130534357481406472) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772459235) (lf 765688909446594572) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 7896044233139708969014) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768226848774) (lf 1130504672277626912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 6493974572352735019030) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 954863182198259736) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 981886979791339578) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465223) (lf 138002265882694) (lf 5436465223) (lf 5436465223)) (node (lf 137455329837244) (lf 828750299346173984) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 120409073868947) (lf 8633886960198017777692) (lf 120409073868947) (lf 120409073868947)) (node (lf 135801968320663) (lf 8043744298613848326220) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650839) (lf 7453277314084833198088) (lf 16577650839) (lf 16577650839)) (node (lf 3277089) (lf 7674701319752812838968) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1026915281496997932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4765294659) (lf 137998105378828) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 7674521155976508391444) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647185) (lf 128649974513675) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1053942375476887606) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 1130534359360454692) (lf 13490495625) (lf 13490495625)) (node (lf 15973613744) (lf 828744801788035094) (lf 15973613744) (lf 15973613744))) (node (node (lf 99516339626117) (lf 128649974513688) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 109957605818432) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 936836690403262496) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638235) (lf 1026906483658850332) (lf 103914654638235) (lf 103914654638235)) (node (lf 66524816023577) (lf 1053958868151566420) (lf 66524816023577) (lf 66524816023577)) (node (lf 1558297154224209946) (lf 8191237149027105013768) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506477) (lf 1071957873766760504) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 98962489475124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 1130488178931875862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846502) (lf 720657311219318804) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731789) (lf 774704900767711256) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123812) (lf 8486484158687564480566) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314784459) (lf 138000118366250) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 116556688949272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 117656200593472) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839151123) (lf 5903633718300100444168) (lf 5839151123) (lf 5839151123)) (node (lf 3260685) (lf 999889284209819684) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615939724) (lf 8043744272225569259548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105016045559979) (lf 119855223930970) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (node (lf 3522871) (lf 1071961172301643838) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 963869282746941492) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 1130494776270176282) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630363545429098538) (lf 7674674278363839266836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879587985) (lf 918828887084204056) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 1026922976333267002) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 1130514569493037112) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712130743) (lf 6272640670563140157472) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 125352782102552) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307581975) (lf 1117021358502264896) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804051) (lf 6789122469836043321352) (lf 14832804051) (lf 14832804051)) (node (lf 3293463) (lf 999890383050162214) (lf 3293463) (lf 3293463))) (node (node (lf 18143888220177) (lf 6715425585324827770924) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685107357) (lf 1130484879457419272) (lf 12685107357) (lf 12685107357)) (node (lf 122610177982670) (lf 7231817308207136849932) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195205) (lf 999913473465630800) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1116987273641459756) (lf 11476967587) (lf 11476967587)) (node (lf 12819316918) (lf 1130488178260787212) (lf 12819316918) (lf 12819316918)) (node (lf 15504007363) (lf 828739301948194828) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 837764092583575559) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 8486340043499488362550) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259987013) (lf 1130514567882424352) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 720658408449245206) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 102258876825624) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 138004682096710) (lf 6375989323) (lf 6375989323)) (node (lf 69826438225983) (lf 7674701306558673305632) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981886983818403986) (lf 7822239228152575868956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076626847213796245654) (lf 981896877409255500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711868629) (lf 7674674271766769500168) (lf 16711868629) (lf 16711868629)) (node (lf 3162407) (lf 882806686732550200) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 819754092523339828) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 1130491477332590612) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 7010456383720266088468) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647199) (lf 117654187327499) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 8486403093894271664182) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829174317131) (lf 1130504672680280102) (lf 58829174317131) (lf 58829174317131)) (node (lf 1666396739890462770) (lf 8781505945485701529622) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810733704834072708) (lf 981894675969933336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 112156629106752) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292496) (lf 6493884492663606050824) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3350935) (lf 765702101304426532) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 85770363207708) (lf 121506572230805) (lf 121506572230805)) (node (lf 136901614297269) (lf 8486484176279750525014) (lf 136901614297269) (lf 136901614297269)) (node (lf 121510733373595) (lf 999873890375745544) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260721) (lf 882809987549134910) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 98964502741044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571876035) (lf 1130496975025029142) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 7010501419716539875348) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473609) (lf 900805692213133336) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580074636) (lf 100064014630966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981897982156300482) (lf 138000118644778) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2040053) (lf 7010510430214329516058) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 1035945568885194776) (lf 100065692762246) (lf 100065692762246)) (node (lf 101716973625493) (lf 1053962166686400576) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 7231799291609604079624) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7231952430489609371686) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 8486484144393913319452) (lf 2214846487) (lf 2214846487)) (node (lf 103916399583387) (lf 1117012562812010586) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 3309881) (lf 936856481612562500) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9740205143287027277830) (lf 3342703) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 828759099600830600) (lf 1026919677798645812) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 1130507970409906202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407411962027) (lf 7674701299961603538964) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 819754091852234776) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 102263037624378) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1130511271360757822) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117028512710705334) (lf 7010528447911373914144) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1269787) (lf 6641602571436743295004) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 8043744296414825070664) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803989) (lf 7674566185375712411656) (lf 14832803989) (lf 14832803989)) (node (lf 3195163) (lf 792726997603581994) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 851282596235411612) (lf 1130493675550572552) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 122610177982670) (lf 6789122472035066576908) (lf 122610177982670) (lf 122610177982670)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228145) (lf 1130496974353940492) (lf 35738356228145) (lf 35738356228145)) (node (lf 8634112179769926238370) (lf 855760901994168332) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112711552966797) (lf 981886982408585274) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 900819985864589366) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 1130534359092019232) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 6789149499130388987926) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029701) (lf 102263037575192) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 102263037886522) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 1130534361910591562) (lf 7449862223) (lf 7449862223)) (node (lf 991329) (lf 7453367399271520305184) (lf 991329) (lf 991329))) (node (node (lf 18143888236557) (lf 837755299040804892) (lf 18143888236557) (lf 18143888236557)) (node (lf 35737953558581) (lf 112158642536524) (lf 35737953558581) (lf 35737953558581)) (node (lf 14363033800) (lf 7231979435594699227144) (lf 14363033800) (lf 14363033800)) (node (lf 3309863) (lf 999900278654812216) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3244383) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 837768491032854580) (lf 12148056197) (lf 12148056197)) (node (lf 1017928978064244931) (lf 1130500273425743892) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029942616103) (lf 6125039689778361270292) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 1035947767908483083) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 918834385984782390) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979639883) (lf 1130517866820010022) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 999881586957139990) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 112156629106712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 963886874261880896) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 5903624711100845686792) (lf 14027448521) (lf 14027448521)) (node (lf 3211529) (lf 7674674287159932289060) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 900805695837372444) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 1053959967663194198) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 909801898499457032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 999903577189695550) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 918833288486420532) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 137998776188950) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 6494019607249497178132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 85768349646872) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1053942376819408950) (lf 4228259887) (lf 4228259887)) (node (lf 1053962173398212802) (lf 1130511270421233712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8523800679) (lf 8191183115727181119514) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 1035947767908483096) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002839869819446395028) (lf 126450683084864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 675614717875765256) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 8191183122324250886182) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1053928081825988636) (lf 4228112411) (lf 4228112411)) (node (lf 102816351084699) (lf 125352782102624) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 7674512144379207122956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522875) (lf 111057654333510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 101166882275464) (lf 8634103146174271488052) (lf 101166882275464) (lf 101166882275464)) (node (lf 47833655337027) (lf 1130517866014703642) (lf 47833655337027) (lf 47833655337027)) (node (lf 1126030764498763946) (lf 936830091722801172) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 5570207763) (lf 98962489376792) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 8043699252721969889338) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301325) (lf 1130525565012131902) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905708437688) (lf 792721500045443104) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738707987) (lf 774704906270769180) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 8486484168583169130568) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 855777394668585002) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820304) (lf 819749698637578284) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956087) (lf 1130504670667014152) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 7453205258689818394636) (lf 6510223393) (lf 6510223393)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 10805805200) (lf 900814488306450476) (lf 10805805200) (lf 10805805200)) (node (lf 96111964126363120197550110) (lf 1130517864806744072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 738667311682322444) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 7379535399074901999670) (lf 58827831877675) (lf 58827831877675)) (node (lf 98530627489893313900199942) (lf 1130494776672829472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 7010456384819777716246) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 837769590141796376) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 954865384040333370) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 1130525565414785092) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056381) (lf 7453313356075991760928) (lf 2056381) (lf 2056381))) (node (node (lf 102814874558611) (lf 810733701276532764) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642742935) (lf 109959619280968) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134423) (lf 8781397851398063046664) (lf 14430134423) (lf 14430134423)) (node (lf 3178785) (lf 8781505959779352690736) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 1026915279752134700) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 1130514566540247052) (lf 35737953509409) (lf 35737953509409)) (node (lf 1603338648727339044) (lf 6493929535256949604372) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 918828892453707908) (lf 9060483136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053944578930204834) (lf 100062001102902) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12101532530700077006856) (lf 1130507971080994852) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1949904) (lf 828744799506333718) (lf 1949904) (lf 1949904))) (node (node (lf 99516339626131) (lf 6442975256) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 1116994970625966138) (lf 3959840787) (lf 3959840787)) (node (lf 16040714443) (lf 1130534363252768862) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 999887084515278880) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 963856087936139292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953542169) (lf 8043744303011894837332) (lf 35737953542169) (lf 35737953542169)) (node (lf 52232909840411) (lf 8781505937789120135176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 936849884542795832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 918833285130879028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 1130517865612050452) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 720657308937617428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 113261375783046) (lf 8456503307) (lf 113261375783046) (lf 113261375783046)) (node (lf 97318390243469) (lf 954863185017077814) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1130504672948715562) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 6272613645666841002010) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 1026937269984591896) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387137825643986964) (lf 981902372551442496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 8191237164420267802660) (lf 3178765) (lf 3178765))) (node (node (lf 6936696433977169445004) (lf 8486457122796149047324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1414164371814629402) (lf 1035947767908532314) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 5682263784414951669772) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 936853183077679166) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 8634031088580233429044) (lf 12416589991) (lf 12416589991)) (node (lf 125907571875973) (lf 1130534358420930582) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 7231952420594004721684) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 810742494416699416) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 963872580610555962) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 138000521297968) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 84669375234074) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 136347495694360) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930775) (lf 125352782102592) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531270608053633044) (lf 6125039683181291503624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 8191210143922015158310) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1035913684658733084) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 1053968765098475622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105785658228184424395685918) (lf 6125012663782550487052) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 1071978764487606342) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1026915279751872556) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 1103463281961631756) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 792710504929165324) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 4295163911) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 8043618185729653817398) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 98531217821735768159698950) (lf 1130507970812559392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538450182222) (lf 6789122477532624715798) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12013756563) (lf 981884780365135896) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8412697184591615311930) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 138002668585030) (lf 6376005711) (lf 6376005711)) (node (lf 8523735135) (lf 7231979448788838760480) (lf 8523735135) (lf 8523735135))) (node (node (lf 102265051635858) (lf 810733703289798684) (lf 102265051635858) (lf 102265051635858)) (node (lf 7010591510958326464662) (lf 963882476886474828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 7010591485112017682440) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326241) (lf 8191210153817619808312) (lf 3326241) (lf 3326241)))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 1035922480751755308) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 1130534357749841932) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 675621314945531924) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 9060728896) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 1116992771199598646) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399305) (lf 1130496976098770982) (lf 14027399305) (lf 14027399305)) (node (lf 1704112) (lf 7674701301061115166742) (lf 1704112) (lf 1704112))) (node (node (lf 117108525670533) (lf 8456241176) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 1035937872303685696) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 5903588682303826657288) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293443) (lf 999887085186564128) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682651) (lf 1035913683047809052) (lf 121506840682651) (lf 121506840682651)) (node (lf 11511056563710617616408) (lf 116556689047636) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1558295504352788506) (lf 882780300735184904) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178801) (lf 882809985267433534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1026919677798383668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 1130491477466808342) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857387704486) (lf 6272631656766815633428) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 3288473613) (lf 819740897712504856) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 981884782781349942) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416439491) (lf 1130514568553513002) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 720660607472500762) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 981902372551442456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 119853210615872) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 6493929528659879837704) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 6789167522324991524902) (lf 3293453) (lf 3293453))) (node (node (lf 8117414155484147122316) (lf 963856088607408156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105016045559963) (lf 8634112174264247173210) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 6272559594774731063308) (lf 14832803997) (lf 14832803997)) (node (lf 3178809) (lf 936856480001867844) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760533807327459983364) (lf 3260783) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 963869284760207412) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 1130496975293464602) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545428901930) (lf 828743702276407316) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027071633) (lf 954857684640038936) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 1035930175722225722) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 1130517868027969592) (lf 121510062301387) (lf 121510062301387)) (node (lf 16577781975) (lf 6789149504627947126816) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188937) (lf 1117019159478976536) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407855654) (lf 128651317035072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916741) (lf 7010483398720960593928) (lf 14295916741) (lf 14295916741)) (node (lf 3326231) (lf 91266445000742) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 7822230229749414133804) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 14967062742) (lf 693631313126834188) (lf 14967062742) (lf 14967062742)) (node (lf 3227973) (lf 1071978764487688286) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 94566456229932) (lf 12013838499) (lf 12013838499)) (node (lf 12819316910) (lf 1130491476795719692) (lf 12819316910) (lf 12819316910)) (node (lf 15504007331) (lf 7674674273965792755724) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 94562295316487) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 8633913996089433210934) (lf 102815948431523) (lf 102815948431523)) (node (lf 40136939708425) (lf 1130517866417356832) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361574202983892762670) (lf 7674566193072293806102) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 29138736029715) (lf 981886979388424216) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450157) (lf 981886981804605498) (lf 1450157) (lf 1450157)) (node (lf 7449731147) (lf 1130517869235929162) (lf 7449731147) (lf 7449731147)) (node (lf 1040505) (lf 8191210140623480274976) (lf 1040505) (lf 1040505))) (node (node (lf 119859250946194) (lf 819740902544556060) (lf 119859250946194) (lf 119859250946194)) (node (lf 9076653869361651826838) (lf 1026932871938179148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711868617) (lf 8191183105831576469512) (lf 16711868617) (lf 16711868617)) (node (lf 3211559) (lf 7674728341350577111096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1130493676355878932) (lf 15235326147) (lf 15235326147)) (node (lf 134155788124324) (lf 7231817312605183361044) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 647215) (lf 1035945568885194763) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 900819989488533558) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50032947060803) (lf 1130507971215212582) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 882787995034877974) (lf 2023669) (lf 2023669))) (node (node (lf 954848892909928580) (lf 109957605818392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1026932871938015296) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502259728) (lf 630578721601978376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3514795) (lf 765702103586127908) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 7822320292945868685340) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622839) (lf 981902374967394390) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 74773770584072) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 8781532989073698357310) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 7822320306140008218676) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 1130500273559961622) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7674584206371291693076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 954848888546885656) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 1026920779055136822) (lf 1433647) (lf 1433647)) (node (lf 1053955576194228418) (lf 1130534359763107882) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007269) (lf 6789167515727921758234) (lf 2007269) (lf 2007269))) (node (node (lf 117657878806662) (lf 1117010363385823256) (lf 117657878806662) (lf 117657878806662)) (node (lf 103915996881045) (lf 1117012562409111616) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 675614715594063880) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 828753595599355942) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 981870489130188828) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276715) (lf 1035953265466703968) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 7231790286609372577804) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 999906876395864132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275492) (lf 1053941275965521972) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412670170696942895236) (lf 1130511268944838682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407411765419) (lf 8191210134026410508308) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 98960341893144) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8043681238323460374586) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 138001460543550) (lf 121509793849485) (lf 121509793849485)) (node (lf 2039929) (lf 765699902281170976) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 774704902110019612) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107957911) (lf 963880277863219272) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295802005) (lf 8191075019440519381000) (lf 14295802005) (lf 14295802005)) (node (lf 3244315) (lf 792726999885283370) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293657) (lf 819749694476828716) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 7010483400919983849484) (lf 6510338129) (lf 6510338129)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 981879283209945132) (lf 15235080355) (lf 15235080355)) (node (lf 35738356228129) (lf 1130500272888872972) (lf 35738356228129) (lf 35738356228129)) (node (lf 1876069) (lf 8781505939988143390732) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 1035930177937129530) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167022243) (lf 918834384642506806) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729796874309) (lf 1130494776941264932) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 747680006213517334) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 109955995140120) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 1026922978078392378) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 1130525566220091472) (lf 14027448523) (lf 14027448523)) (node (lf 991297) (lf 8191237162221244547104) (lf 991297) (lf 991297))) (node (node (lf 15944730714125) (lf 837755301054070812) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813337) (lf 1026932873683042380) (lf 31339772813337) (lf 31339772813337)) (node (lf 16644751572) (lf 855758700689211400) (lf 16644751572) (lf 16644751572)) (node (lf 3326247) (lf 101162049650744) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8043618184630142189620) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 1130504671472320532) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 6493974571253223391252) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 119855828156506) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8486421108292781178934) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 1130525563401519142) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 82470351978518) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519248516) (lf 1117004865827602456) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 31339638464533) (lf 981901273039798336) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 6493920521460625080328) (lf 14027432137) (lf 14027432137)) (node (lf 3227913) (lf 828752498369429540) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638221) (lf 918820094346887196) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576115755) (lf 117656200675414) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956933029675162) (lf 8191291192222633558024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424565) (lf 104460584534078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3342697) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 8043735278220454035508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 1130514567211335702) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621353597059760200) (lf 6789194534027151147028) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9731940489) (lf 1026906483658555416) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 1116992771602710582) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 138000521019440) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 855768596293861402) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 119855223881752) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 128649974775872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 5903651732698609958920) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 828753597881057318) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 1116978477548699676) (lf 6375596059) (lf 6375596059)) (node (lf 9224227824150620029098) (lf 126452293746784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 8191020978444014092300) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162431) (lf 999913472794427462) (lf 3162431) (lf 3162431)))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 101166882259080) (lf 8634112153373526245428) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630151028807) (lf 1130525562596212762) (lf 56630151028807) (lf 56630151028807)) (node (lf 1126030764498567338) (lf 81370840350740) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812127763) (lf 1026919677798285336) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8486421110491804434490) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 138001460822078) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056427) (lf 8191147090228696973344) (lf 2056427) (lf 2056427))) (node (node (lf 85231410240267290920763402) (lf 6715425576528734748700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802102669479) (lf 981894678385999944) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672326) (lf 8191093033839028895752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3375389) (lf 8781505956480817807402) (lf 3375389) (lf 3375389))) (node (node (lf 87046201075363972919787536) (lf 837764092986343468) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823350956063) (lf 1130507969201946632) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457250336) (lf 7674566187574735667212) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408201))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 1319056) (lf 918828887084367916) (lf 1319056) (lf 1319056)) (node (lf 96114251527134608856891422) (lf 1130525561388253192) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6913024035) (lf 6789149493632830849036) (lf 6913024035) (lf 6913024035))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 7527109351664846848054) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217785703672605851654) (lf 1130496975696117792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 6125039690877872898070) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 100059853537304) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 8043744288718243676218) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 138001863475268) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 7674674284960909033504) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 8412526031313100505116) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322663) (lf 1053952272424058952) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716439) (lf 6494019600652427411464) (lf 16577716439) (lf 16577716439)) (node (lf 3211553) (lf 855785088968278072) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1116987273641721900) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 1130517865075179532) (lf 4362477601) (lf 4362477601)) (node (lf 13134550210374361710628) (lf 6789077440436839301140) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 253969) (lf 6442975243) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 1026920777310011446) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027399365) (lf 1130514568150859812) (lf 14027399365) (lf 14027399365)) (node (lf 1949872) (lf 7674674279463350894614) (lf 1949872) (lf 1949872))) (node (node (lf 117108525670547) (lf 125351036977176) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 963880277192015936) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 138004682096744) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 87967910117408) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 981870486714056732) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524816023605) (lf 963886874932985940) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275530) (lf 882780298453483528) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440941) (lf 8781587028970692018232) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 954862082686713908) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1130525562193559572) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 7674566191972782178324) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 126452897923174) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 8043744286519220420662) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410416455883) (lf 1130507971483648042) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 6789122479731647971354) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1035944469373550616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112755220) (lf 117654187327552) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107603027) (lf 8191020976244990836744) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 999889283538534436) (lf 3195149) (lf 3195149))) (node (node (lf 8117288054694580748428) (lf 8634031075386093895708) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1414164371814563866) (lf 1053962166686449754) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (node (lf 3408183) (lf 8781587032269226901566) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3539307) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 954862085505450036) (lf 11879637129) (lf 11879637129)) (node (lf 125908377247941) (lf 1130491477735243802) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 828743699994705940) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 819749693805658136) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 981886979388473402) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 1130534360165761072) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 6125057710773940551712) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 8456503320) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772698647) (lf 1053968763756265536) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531270608053633044) (lf 6272613635771236352008) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 855775195645329446) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 1053928083168247836) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107381) (lf 1117021358905032810) (lf 12685107381) (lf 12685107381)) (node (lf 105785658223678075989245982) (lf 6789095450437302304780) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 130849266532422) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1035922479140831276) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309487) (lf 1130484879725854732) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789603) (lf 792710507210866700) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 6442647559) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 837769592691966006) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 1130511269347491872) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182190) (lf 7010483406417541988374) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161240211) (lf 100062001020952) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8486484160886587736122) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 138003608223814) (lf 7449747535) (lf 7449747535)) (node (lf 8523735103) (lf 855771894828744736) (lf 8523735103) (lf 8523735103))) (node (node (lf 119857237680274) (lf 6863008536317934354460) (lf 119857237680274) (lf 119857237680274)) (node (lf 9076653869361651925158) (lf 963882478899740748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 7231952413996934955016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 855785091249979448) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 1053936879261270060) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 1130485979774369812) (lf 5033746499) (lf 5033746499)) (node (lf 134155788370116) (lf 6125012668180596998164) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 385031) (lf 8456241163) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 100064014368822) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699776136) (lf 1130500274633703462) (lf 114362699776136) (lf 114362699776136)) (node (lf 811059) (lf 8191210135125922136086) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 918844280247222296) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 1053952271081603136) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 6051162634893771505672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 1053928081825726492) (lf 86322065875085) (lf 86322065875085)) (node (lf 11511308769138242404376) (lf 1035944470984310868) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 122610379350219) (lf 909801896486158344) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211569) (lf 7674728344649111994430) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 1053941275965259828) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342723) (lf 1130493676490096662) (lf 112713432342723) (lf 112713432342723)) (node (lf 135255434215590) (lf 6493992585651732906004) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5435957261) (lf 837755296490422296) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123788) (lf 1026920777310273590) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 129207314800843) (lf 1130517867088445482) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 720660609754202138) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 117654187327512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447589) (lf 1026940568519524416) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698586323) (lf 6789077433839769534472) (lf 14698586323) (lf 14698586323)) (node (lf 3326221) (lf 6789194543922755797030) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615890572) (lf 963856090620674076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399648939) (lf 1035947769519194202) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (node (lf 3227961) (lf 107759119417412) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 981883681256456244) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 1130500273828397082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1630361895557480490) (lf 7231979442191768993812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027202705) (lf 94564442800152) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 1053944574500143162) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 1130525564609478712) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781943) (lf 7010510433512864399392) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 126452293746712) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855638) (lf 136347898544192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916693) (lf 7231844327605877866504) (lf 14295916693) (lf 14295916693)) (node (lf 3408153) (lf 999890383721447462) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 8043591158634331406380) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685058205) (lf 1130488177992351752) (lf 12685058205) (lf 12685058205)) (node (lf 14967062734) (lf 693631315408535564) (lf 14967062734) (lf 14967062734)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 918828888426643500) (lf 15235063971) (lf 15235063971)) (node (lf 12819284142) (lf 1130493675819008012) (lf 12819284142) (lf 12819284142)) (node (lf 15772442819) (lf 8191183108030599725068) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 100059853537291) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 9150422830154240180278) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874311) (lf 1130525562998865952) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943847) (lf 8191075027137100775446) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004497941) (lf 102261024309272) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 1053944574500405306) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 1130525565817438282) (lf 6375989319) (lf 6375989319)) (node (lf 1040481) (lf 855771897110446112) (lf 1040481) (lf 1040481))) (node (node (lf 1286173) (lf 837755296893321244) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 1035940071327137868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852233) (lf 828737105206640648) (lf 16711852233) (lf 16711852233)) (node (lf 3227943) (lf 882806689014251576) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 819754094670823476) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 1130494775867523092) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 693635711173345300) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 117656200593419) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 7896125297933001785398) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 137999849930790) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 7674728322658879438870) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519248530) (lf 1117002666804314136) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 1117004865827602496) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 5534689829625983565832) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3547567) (lf 792723699068698660) (lf 3547567) (lf 3547567))) (node (node (lf 88521223348365) (lf 8043681221830785957916) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1026938369496318038) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 1071931485487415304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 909831583300108350) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 900818887963639860) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 1130504671606538262) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 8191093040436098662420) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288604689) (lf 963856087935844376) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8634112154473037873206) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398221003) (lf 1130504673351368752) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007253) (lf 7010591495007622332442) (lf 2007253) (lf 2007253))) (node (node (lf 963870385950048390) (lf 117656200593432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9002857885867424759972) (lf 119855223881792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 7674521149379438624776) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 7453313359374526644262) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1026906483659112476) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276699) (lf 1053967664244621408) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 666609715362562060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 936859778536783942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490069641) (lf 3359091) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 1116991671688233012) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670172895966150788) (lf 137999044624410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 129207851638955) (lf 855765300040679444) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 900818886352863256) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 900822186498523194) (lf 16040452267) (lf 16040452267)) (node (lf 121510062301381) (lf 1130514569895690302) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121032761) (lf 8191120068630932701216) (lf 8121032761) (lf 8121032761))) (node (node (lf 50031738724379) (lf 7822194192156302082076) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 963880279876485192) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 720650714149552136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277083) (lf 7674674290458467172394) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 819749696624312364) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244535) (lf 1130496974085505032) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 7231844329804901122060) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8486484153190006341676) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 1130504670935449612) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 999876089399001100) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918820095555379332) (lf 1053944574500093963) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 837765199746654370) (lf 954863182198341686) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535120437257) (lf 1130496975964553252) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 8191102048734865047574) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 112155286831128) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 8634112156672061128762) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 138002668781648) (lf 14966989007) (lf 14966989007)) (node (lf 794689) (lf 882793494874718240) (lf 794689) (lf 794689))) (node (node (lf 18143888187405) (lf 900805692213428252) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136309) (lf 1035940072937799756) (lf 66524279136309) (lf 66524279136309)) (node (lf 16644751560) (lf 7674701293364533772296) (lf 16644751560) (lf 16644751560)) (node (lf 3162411) (lf 1071957873766481976) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 837768493180338228) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 1130507970007253012) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 6789122476433113088020) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1433735) (lf 126450683084811) (lf 1433735) (lf 1433735)) (node (lf 103915460059301) (lf 8633995060882726027318) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 137999850209318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 1071939182068809750) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 112158642372632) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869924) (lf 116554675683392) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027432081) (lf 6789068426640514777096) (lf 14027432081) (lf 14027432081)) (node (lf 3260681) (lf 7231979450987862016036) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 8043735265026314502172) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576115739) (lf 1035945570495938646) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029609626) (lf 936823496263729160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473717) (lf 1071961172301365310) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 954862083492184116) (lf 11879637157) (lf 11879637157)) (node (lf 112713432342661) (lf 1130517865746268182) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282196222757368004680) (lf 7231916391796985692180) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10805715085) (lf 1035913683047514136) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 900822184887844922) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1130514568956166192) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 8191210137324945391642) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759301653) (lf 125351037239320) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424645268) (lf 136347495694400) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 693629114103578632) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 8781478932684030279718) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 85770363469852) (lf 4228112407) (lf 4228112407)) (node (lf 9224227824150620029082) (lf 128651317035104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 666609717644263436) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244351) (lf 114356189265990) (lf 3244351) (lf 3244351)))) (node (node (node (lf 352267) (lf 3539315) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 9150639001836842729524) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 137999044902938) (lf 56630687899719) (lf 56630687899719)) (node (lf 1126029114627145898) (lf 909808495569223700) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 10134659219) (lf 1035926877187244056) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 8633995063081749282874) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 1130534361105285182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056411) (lf 7010591498306157215776) (lf 2056411) (lf 2056411))) (node (node (lf 85232590831888008332066826) (lf 810733699129049116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841255) (lf 1035937872303882312) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856248672278) (lf 6789149491433807593480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3440925) (lf 7674674293757002055728) (lf 3440925) (lf 3440925))) (node (node (lf 10805805200) (lf 8043618180232095678508) (lf 10805805200) (lf 10805805200)) (node (lf 69823216705591) (lf 1130511267736879112) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 8191075021639542636556) (lf 1859683) (lf 1859683)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p39521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce439d8885110e1e4c3af908d196a46d461082af055a329412f8cd8a36b1bfc38091b1187e04840cb8190a3631bfc38091b0a3671bfc38080310066308461f91b1820206bc0c951afa15246b617e91ab85de1a9a86ec0df21b946a60b0815d1866432c60751a78ebe221c39d51a598da199c63c500fa01e2fba8d1c6ff2343402c356519f8d8a1af437e919d8c9e1a828cdc5210189466688b8cad1996094431e8cd2a32f149c2f75195885e005a8c9d07b0d4d464628b8cb6a31f1c041bc8418a31b0374893518b820241f261acc3502b6313a8c3c063230d462664981d318b9461e1bc8152a2bb0c7c8ae514fa29e312c0e88c4ca30b321c0e881d318da423c62950eba1d601743ab8799016e1a2412950b7816e42dc3d05183910a1e7a8b8c71d1429305e8b88c171835460637f86fd09ae455c26e8031011145fe107864104a545f602e908d04a21904665517b816e43bc846517991021e5a8bbcc5318722fdc8bac15d028d45ce06980cd17d145c615882ad193d45be3c4916d91021cf28a4c05d229145ae3338cb8a2d305840fb516780b602dc878814ea2cb1bfc2bc857b0be632f28b1c7510e471c8c3d6830aa2c3036c05b515f85ba0c2a8aec33f20da0f128adc88b0fa9456631d86411a211ca63cb872910d61a428abc6ff0dfa135c61184ef1a19455606b80d317e1454e5b5871516d94546105824ca297452c3a3514f83a60764633514d85161e848a5d0fb060d305e1558c16a073011c81c5149806601aa8a3c0d72205451665c91438c82342a8a0c8870e8d44fe635864118ed44f631c8cbea2771c345e8513981c644de027809ca26b0a2c3ca9133910e1e82877d0ef0f2d44c602e9112a25f07440cd912d816e0224895c751110a1d12894c0510141449e022809ca24b018c03c87050e06011402381cca12f147484b50e38a2a146468547338ff602dc399875a8e5f1e4c3cd87230e5e1ce43fc90e2a2471ca4890c755016d447e05b87510eaa1c8c39487390fea438e871806ea23b02dc2438755223722043fa51198f3620fc3fc511780ba017c65b511584120a9a889c20f0499425e37f86fd212d4446217857b0919443e31d8ce4a21b1c04868510b804e0a9a884d0cb1911441e36286bd0c9544160768206a20702dc3a887230f5a0c1a880c05b01a6059405b87510eaa1c8c39487390ece43fe0358005028d43f606d850f211143ee44387aea1f3147406250f7a1e202da876d0ed016d43d64408766a1e7035c2129088a1e31d9c877c8810ea943b63ab90eba06a051a874c72f0f69439e80586a8a1cb07640ee8c60a1c7002424350e18cce317286fc07d00fe31b286ec1b721051f3602d833d02be0eb40a387cd21b722143b150d980b600d4068816121af01ac86ac0b7210f421c39c477790de1dda869c7010dfa086415350d185ea105281fd03f060933c60b18cf0a13f427c3c950cf832e07fa866c1d9028d432e0d490aca193109418250c7910a1e4a862c8870ee5430e1698213054d430626e86ff09e613bc6898d091a4210ac24890bb1a4a42fe29185eea17b22143f850bb8a16017c0ee80b70ea21d54391872910221fd429785d5090942e63b990b7910e1d4a85ac6a721671c041778414a1631c0483f50af85f21052856c7010dfe0642855c701082542a63808414a14f092c852c76910de1e62851c14700d642863b1909f910a1ce284ec8870ebd426e022902aa1330364690509789de135a84ac76b041e092c849c72f0f3521864448860a1231e6c05b872f0eb1423e38086ff21154236107824aa117041c0ca5089860a02dc3d69087910a1d42842c1970332066c6248c2d2107013404e50818a2e344a83fc0bb082941f638086ff032941ee38087cb85fa105239bc7370f9541b683687d48437086c10e86d0a0f3024c282507782ee06823ddc8890f7541d607682048afb1b8423f857ca0e71054838c0c30be141be10b802c8f8b222c3e2506d91161ee2835c5470ac541a62e3870aa0cf05141b7487990f21aca3bfc77f1043220c41050658da61bea831c81d1063222c41850618d6620d44418878905320744458828a0bf047c2b1505d8e020f7c1f0833505411cd61a087c10e6a20942b15057a0ae1b4282dc77f0f7b220c3de50598a9216a282bc0270052186a82ac22105ee0a82829c6e5028a15fa828c2f5053d413e17982a0a09b171c26584fca09715142b05049803600a4238504787be0f8c109904585ea0a82821c213057e0a7a820c307207f1e4c81ec8850f590f8e38083e28fbb22143ee503b817a080281cc06101ca01e281bc7f7206b21bc3b4503387ce0ca41ab5031818200b210bc215042e1b42817c52309b540b637485ec86a70d4c099502b80c203b4814c4ad00f1409e35286ad05e2409629380c4a047147c2f545338a1214ca810c0e50401407e0728061095601e280ec5a32016403a41cc8851071406e07f8134a03328541f48af2a02f284c1f48af0a02b1bf43808b22a0271fc4808c8851021403e60185a5180d403636c823d0c69401e2189006a017147c2f7500980c203a42548078a00f13ac802c51d09a508ce12182330059400e36386b92003173c1f8870a9fff173c3854ffd85ee0a8a7fdc219053d3fe625b85ac9fef15442a9802c9feb0c841fb83c29fe70864179825c9fe317547f7c5490b4d) (ReplayFast.packedGroup 6 0x1fc06b83b119fd1d768478c5903a6035c02d86ff0dfa1c0439182a70136030c16a82f709ae33fc67b80810763145488142598236423c66c86ff0dfa1c040ca81912196009c0808197184230fc03d80cd0072021c3a38745110e22143d7879f04b20a9c16a830684b3308403d8cd90e0a1adc36486bd0dfa331c16782d705162844107820d196a3294130839119d20d644fc839b13e1046e84783b104b2046a1e3c2f70d4d096638286c90d7a0e5c1c8825921a60984165868887631c1436486bd0d120e7c1cb839104b2434c3e4439f8dfa1c041cf4115a35e1bf43808c73022a0ec41cfc3c7073e40521d8d1af18e6045408dc6fd0e020ec208ac115074631bc8d78c7305b609541b0825918d6017408d82f7190231bc16d86ff0dfa1d742108b6d08061c4c63e900b18f622ac87e475d99021bfc80a871321ce31f2344c6fd0e021d7208dc05d18da437c1079135211904568d783a304aa045463986fd0e02434c08d825b0d121d765008a2f07f22842344cc6f18e61c1435b86bd0dfa0b2c130823918e21bec63f841b16c6471c5b3411b98de31cc38286fd0e02046c165826118e2106c1d8c3c715dd046e37e87010eba280208acc6b00ba0e8c63791af18e60b6c12a87050dfe1bf4380868918ce201c80a8b111402227c57783fb08362a543ea8c710f361e5c1d8883f1102290448c872d0f460a3463682a70056082410982d301be07fc0db809b1862136457f811b022a31e425a8016900f1a2463391af18d60e8c6378c7304aa201c0638206900f0f1c1b082db20821f5602e86fd0e024234125911518d91a268d78c6b00ba0e8c6378c7305b6095437e870103aa107c06b8aef11562db4182908907fe1ec428388810f2e09448cf868919011f2613082ca874709541d1475d945e0ffc4fc43c78dfa470437e8adb07f22aaa1d1c3a30dfa1c6418a8a2e87471bf418a8a1086d322043cb908c84ab09541b4439f87f62a521b4d0150dfa1c0438c8aee864742341fd830a84ab46bc12a4281863e0cfa12ac36904aa31cc84783c705023364191826b194a1c648e4432384aa0da4639908f078e1c648df428186d20954639908f18b20aa43918cc705020c8c3ea888b0f720aac1568c21236230fc07a875d063e0cfc1cc91bf084a432c646436984aa0c8c3ec88830f921f5444587b905520d841908807211e42ac62c8723198e0a041d18cb514f633a41b4839e94f709841328ca5055633621d1c36121560aa43918cc700fe423c62c836719d20e8c15582af19b230841388bfd01c2423c62c86ff0dfa1c040ca90cb004200a464681d321b2141c06284db05e2293e67b851519fd1c8e37e87010e450e8e67482a90dfa1c04652833f04de09ac5fe8cd9074630841568cc70ebf084c15243a381a646cc8478c59236230fc07a815d2292469c8da439fa11e0d848558c5900b60aa435b86bd0dfa1c0465a836d07320e8c65282630422097c5fe82a50df633648d98165198e034c156806b18421cec8d88887187e1d7c07a91b507360e7c5b543a3a0fa1b2438286b7073208941ab836121561af437e8101187e0cf452783a30df629fa403c36104aa1c042098c7284ab1bf48e082548e470a94192c02720f9095612a83f50d921af437e880707f20c94391908f23791c8e15486fd0e021c8a403c25507ea0aa437e8701078e423c391cc6d0e46082415243258dfa472c1da915286471b2435e86fd064a0fd412a83c906460c8418f8723211e0f1c1fc8807237e09841cb8aaa900f1c1435b86c90dfa293c55583b106ad1c8e15486ff0dfa1c0463682a5054600740158213043202ec06182d505d60bdc26d8c6918d631bc6408c790562017412580810a2a304c3cd80a1107e137440384c1085a31d427c86a884ab0fd414091b723862a041fc8a7b04aa46ec130826b17de31ac637805901a6423432cc7230f25095653d86c90d7a1bf453e82a914f6473419d86b70d921b1435e86fd18de0ab45558c13071e013c12a825b048a2d9c37d8c7f0c5e2dac32c8b2f094e1ab28e6c6b70d921af437e8a4f155608f41c78b6304b62d9c37d8c7f238f19545b54a7d84be0e3c5554a7b8e0a1adc36486c50d7a1bf463491c906ae472c1c7825b0df631fc31891c714f629f432a8a7ea38f1bf48e351cb8dfa2aaa8e4c6b70d8a1bf43188aab0762293c8e3c22716c52a0635b86c50dfa2b6c8e38c6923920ec454051c98e0a1adc36486c50dfa0d5c540ca810c62089c5f151c787ea1b2435e86fd238e0e3c638825f18de106c5b651c78dfa09ac6378b6d055a107c6098c67238b037c10351c38dfa47028dbc6fd236e47061ff83f716d946de84783f5078e0fe48db51bfa11e1b2435e86fd237946de84786c90d7a1bf48db91bd87222aaa8dbd08f078e1bf455586fd076a1c545b543c78d921af437e8adb07220ed45b6871d17cd0c961e283c7064a0c8418f82810ebb46dc8d7875ca37709c41378c6f055631a20f4c0d9016e07a4297475d855231cc5fe908f18b246e461080dd224e46c40d48c3f191a056c8478c5901ba449c0d48c8d03a646c461f805b028e1d8c3b4888510de1d743cc91b5211a00fc65a8263194946e615782ad194a09b466c51b78dfe1c048d78c73211e31648dc8c8d032a432c0808c21187e03240ae91b6a373423c62c80d102c246de8d9805900d6)) (q (ReplayFast.packedGroup 6 0x42ee20a8cf68f97483c03e87030dfe1bf43e5852509ae136c26e842908621414041925b05aa0bf490090bb19e9496e37e87cb0dfe149426b8703249b136c2188505004a03143cfc0e10f3d1f2e90785a50e021f2c67b520f8b4a1bfc37e8701078249340118025017e0304153920ea32b01f438286fd0e020f04668888905ee0a8c92b82a7197a345c104821305ca32a401a91951a3a148492d519580b2035428480b70ea6221c39291951a1d45ee68a850d22f5497e29086c50d7a1bf438082fd08321a841c2864ea2f701643808cf71a2a0bf406a841906c20e1465c82df22f5497629f80c4a49b16941e0924d1996495c685525b818a1a8c92cc0e305a5495e38086fd05ee0a9c01586ff0a4a136a926c3c10b4a05dc0bc807d00b21bfc37e8517225e492c29580ed0a424954666923d09ae032401880c509ba022416a90fca497145c2d2807d0e061bfc37e92490a4a135c26d84dd005610a42188505249a037c92780c505ee333a924c0590dfa1c046668d1511120bdc06a9248a25f145c2d2807d00b21bfc37e924b0a56148492a8ccd190e48f426b80d10062137489782db2475495629086c50d7a1bf4444925385ee4672925c5170b4a01f438186ff0dfa1c04925852509ae136c26e802b085210c42828083249a493c91e925185ee0a9a927c07d2177035424c90baa49b1bf438082d505b6031415380e11985492e02c86fd0e02324c6668d1501a2222417b9249854e126465c821305ca329c916c0b7006a48b2923ccdd0d463432922cd250af63192921c6c70d7a163c37f8cc718a6334466a857b0e262ed2920cc29212e347291fcc2d212e3482900ccfb19f230842d29200a47b334460d8ccf0b4a425c666523b99861a8c667513ba27633da91cc7130bc648de38f8b568eb71d6c05b4b2387821bf43808b22a46b31842d28c5ca46748cc1708cf4a4672224665472791021c9a918d1c3198e0b8c67f513789b648542188cf29067437c37f8701226e2c540c180fd106544de89b83c118a63344389857b0bcd48be05b922d8ea2221439c806ea457137426b5229990e066461c522789320574036522589ba14ba911c15d0291488602c81610291487e02c802f00dd487608a91a51901486e33384c4a4331bfc38985a513a9470e17091c2a42f02dc90ac751110a1ce402c9213806e125403752118dfe1bf440a881b11021f943fa875b090e02dc214842f05c2483e26d8ccca41b17dc808520ba2da2052591c6670e1e2c8a904c2e10782004c00a8183097a0a3a903c49b223f016488f52058af6459a4f8c16113e1438e8718d130a22346a901c751016d480684b8cf6a3ff001c03751fd883e0f044fe51fba39e0b6c66351f9816e440c3a888850f5a46fc66382ab194947de86f8c6d23eb083c84851f38a2e31da8b1c0b7083e458a8f8c3c1161547be28b8cf4a3db47b417382e9196947b666082e519fd47ae8db91e0a3d31bfc6638ccd0e2616945e751bb8c8246ea848d091049944ee333913aa3cf142405b51e5862a0a8a4a4c08712921e6a8f1c20f07820aa414451b78dfe1c048db83f707f62c528f0c6ff0e022a8c5ab83ff15cd0d4e0298352a3ab01648ea51df878210128eed16d0f61435686a8072a3b703448ecc05900e5475e2bc85eca3ab00d403551d382c2034416c90a2a3a333545dd8caa91671af4363807f00f602046438c1b199a332c84b857b0b1e333c2fb88b2a39f0b8416b8cd8a39b1c7c0fc51cb8cce345a8e4c031006630648d88c36a38f016401b84a100d9470e1748cd4a383331c1b28cc4a37f107c18551bd99ee0d9467551bb892a121a87fc5f70a69428e02c90ff107e1e6c1258011000e428a87fc0590e821dac87f50818a364202877d0ef04a146de37f8701159a0fe454651b590de1f828d7ccd906d631528d3d0f50ee90e7e1cf8aeea2df1d6414487a5907e1e928a9c2f10d4144de89b8c809777084c5dd514780c616240aa5137878233523f6c8810fd944d61758cac8ff71f943fd512b8dfa1c0415e82a2a1fb44ac05b50d38ea602da85cc3c1016e42e40be5011816e14d48088750a1570bc4352412180660164068819900da469c090508781ee03d4635908f18a1405666183c119b130c6229823297771bf438082b905492dae8b781f696c70164064808700da2cbe8b6874895b703f40a34a8187820a2253fc5490baa16a253ec07f051129ee34e8a658d8a1af43244a418e0a1bf43808a2f85a60b444fcc2eb054d222637e870112011f5e44487d693e3016406881d303ee051c87a8788938f206c3f2874e93171e944a4c83f0e99246607082c5226d240610c82f3054d22ae455890114ca04644c548ab9156045c08e89c69157252408f88e0913f20fc396483398c21c4c632481f816e421c0364807803601140e781928f932224419475d8e3e2f7a1d8c759016d0966639908f18b10956444881e83230c7c1a0411b863e0f1208ac255074646bc08a908f0236316412c8c8d03a6016c66c87050e061bfc37e8701032a06440138021005204040e7875d198e0ec43e48cff100e141c28a84db19ed201e16b807f228d1f266468c590d7a1bf4363879f0a42149c67c8cfb19ea163c2fb857b17751e7e06280e30d590ec666c8cc705ae01fc06b86ff0dfa030c26d8cf707620bec65a820f22990ec666c8cc705ae) (q (ReplayFast.packedGroup 6 0x137416a817b199633549278cab019248f2210c28d02f642040ee807d00b21bfc8c784211112332c8e180b70d4a401c90a8cc8a31f1bf438080c701a6032406a923d054e008c062851d19c244ac613442182f60fd48f686fd0dfe0a3484081dd00fa016438080b70ea222143a2842119560a8c15382a90056136c26c851d09ba4396354912b21ca450e018808aa1cb309c60c8c2309324306320911e99571c4c0bd908100fa07741fa91ed00b202dc3ac883f10e2332c6568a7b8c821a4a210c07d0dfe1bf43808cd505460a9c154802b0426136465584dd218200d40458c2c851b169414690e50b4a29ec666828d05aa05ec68d908103ba01f402c83c10e26450c1768cdf01a602dc3ab886f0fc21084204514382f6169468d871314f633341e08d0694f705ec840807d03ba0a3416a80590b4a0bac66f80d3111232e468d82f519ee1c4c8a1879f816e1d6441f88710d250a36146817b0b4a346c3cf8a7b241e333438083c10e26228406280ef24dd29ee0bd85a51a361e7c66682e32102077403e8059231e02dc0698cdf216633dc1e087131a161c0453d8d190c722c828c7c17b0b4a1e7c666918f241f42d467b518f8eb220fc4388d1b05c642043898d0b1a361a4c31c8d189a0f346c36286bd0e02341a3cfc17b0b4a346c84081dd00fa1e7c06980c919be44ac61250e5a35a33da683c653228a2c823cfc0590dfa1c0444482a719720824173914521210a36352817b80fa016437f86fd02f61e7c146852509ae495c26d8d0f09ba334421484311a0a00dc24a8d071a3a425c61480c920260b5417882fb19c632f4156820f051201bc8b687a2a02714948bd4d0780fa016406a850b1a0e0b5417e8cfb03b648ba683c50b01aa1bf435086370a62404c916428d8f3e01f402c8d17051a0b5417882fb05fa0bdc6718cbd19f63344069820f03b6343c28890910c7a348a146c28d0a421e7c68b807d00ce1c043518ce3232a348c6688d0703b6439467d918f08320e1413d4d0785ae1bf435086371a1e340e0698511240d0a363cf8d1700fa016468e80d50a120a3416a82f105fa338c67d81db225d0a363cf8d1d0e020a346838cd11a06076c9074d038dfa1a8431b879f1a2e49a467d8d031a1e42ee2848059085e42ea934c6fd0d4218dc28480d500fa016417080b70ea61d5444388810ee61e843fa92091a1e48b602c90bb8932121a683c6fd0e020a8c1538023018a0c5c356428d8f3e345c68e8701051a483a681cd170a12035403e80590fea22043aa80b705ae42cc671428d8f3e343c24c80bd0a1203540bd807d00b2076c57b8cd105c202dc3a88753110a221c40887a10a62137425b84df09c20a346828c29055244a257bc0590dfa1c0444482a7197a084c172922d19511e7e681879f018616940ee817b00fa1bfc37e90bb09ae13ac29e8af71a0e34042508d109a0f126c24a8d06a4c7034c0648c1ca49b077403e8059247a332c66480c90062145c93450bb85f60bc416a8cdf1972346490b8d0a8e7b1cf444087b12175485e06985170c7a481a681c79f05fa0b5406185a50dfe1bf46818cf519ee33e426b84db09ba10a49274d038f3e0bc416a80c30b4a077403e80590dfe1bf492684d709b61374214843124c633846868d0301a6145c90b5269892a48ba931c1dd00fa016406a850d249e02dc6808751093e498644288110a61496e24a911ea49b016468a8cdf01aa1434897c0b70ea222143d690bb88420c2a3cfc5a50e021e7c8978521217645ee37f86fd249944be38186ff0dfa45ec897925a95ef1c0457c85d715ed496e3cf9260a2f71e7c92d85a503ba01f438085070a4a342c67b917b1a2a106491a80d506c203f42bd916705ae42cc66f525b8b4a1c0492d9257082a331a3cfc5a50dfe1bf43cf852123de493626d802524d547be29086a3232a49bc0628065233d465637e8701054e008c931479f8e061bfc37e879f0a4a44be92684d68f3f44bc170879f0b4a07740bd807d00b21bf491a8d1501fa035428680b70ea21d4c3aa8885110e220439c88110ee61e843fa817d24d2345406a80bd1a1612648f79195051144be2d281dd00fa1bfc37e87cb225e149401284da8f3f1694031879f0a421a8c931926b018a49be66f8ccd0e0a1c0407680e3192649b661282cf23fb0ab48fe526b8dfe1bf492e84d6a4c71c1437e870105460a9c062821324b11e7e031817b0e061bfc37e912f05c2498c29284d709b60314218879f0a09498e2d281dd00fa016437e8d1501aa143405b87510eaa221444088110fea498c934c6a10c6e342c933c50d01aa016424c85350baa122a931c07d0b4a345406a81dd00b2143405b875511021fd43a988870f421dcc3a8888510221ce403180bd1a1612648f78289232a05f40798013249712148ffc57902a947be02c91fea32b065c38182a9232a0274051805109f9465668a850d0e061c042808c25010a2c042eb852ea25f16940ee807d0f96495c665924b225d1f2e68a850d2492342a0bdc17902f61f2c8f780bf05fa465467d51ef8e0247bc907c41519f51ed641f87b5061547be37e8701078246546688023054d1f2e0bb817900fa016490787cb0a56498c16a82f105fa0bdc9008cc723de33640648031055a43f404352638f96148437f86fd24c6135c26d853f24cb00940625263a41e49862d2925b8e02) (ReplayFast.packedGroup 6 0x318a944c0c1245305540ed80c300fa1bf4380802701e603fc153818302fe0f04914528783b605d403e8013085e060c1e084b4a50b02dc8788148a50702dc3a88755110a220439c87f500da002424252798dfe49e281ed03d0fe1467636286bd0dfa0b548ce5281885210bc93d8d14a42b02dc3a88755110a220439c87f5242a121293cd00b19f105d637f817524f217ba8a7c1730e0207448a78c8d24ff0e1420c527d8dfe402c8598cf8a4f71bfc37e84daa4f305d42938aff8a3e1a9257ec7030106138428086fd0e022bfc580868315f949de018842f09c202243a488810fea46aa93ac51f1a1949ce03282ed018942d668a8d210cce42d2938c6ff20163382937c6ff20164996613879f199d496e66a879f185942d636286bd0dfa1c0485a8cbaa49f14ac356524d893e14ba146c28d0b12316a909c6c50d7a1bf490952498dfe141c2f752418602491c29a84a31a210a360ed807d051948fe2938d12a44b016490ac00900dd47d68a291f4a4270bc48ce520f8a3e149c69051ab80b21bfc8d552018dfe42fa8ddc88900b21bfc217918f0a3e333c8d5c49923ae12128c7c6ff0bdd108602c8420a3031d54440879719aa222466083f523da016437e870123a20bac10582a70496008c013836106d6054c632517d8dfe465a897c36b214544366828d0b1996142492a8d0c9a0b14442858ccd24aa345253dc2db05ca32ba44ec2f7232a1ab225acccd24aa4922146c0fd02f70dac8b3417582f60a340ba910d081a12d2210c64121211036210807d03b60f04206442181920354920440d9a4a0b8c37e86ff1a1e146402c80b70ea222143a2842119c629ec68e90970a3a103461444219a0a3494687851905c6016405b875511021fd43cb889d05da108244ecd2505c6343c28c80590d8a1af43808cbd0ca6083c3208253113a122c1b0836b0af20564630510d82f60a3469281751a1e146403e8cd1111232f4173864122fa443467d81db225d45f61468cd102ea034c8c782eb19c544be682911f1a1d341637f8d0f092a126468290071a3905d60bd828d1a4a1b1435e86fd0e02345c0ba80d30192338c61490b319f61e7c66886670782343c3248d230c722c7a895ccbd1a4a1b1435e86fd0e02343c85ac65319e7190458f479f85d644aa0bac17b051a345c0ba84b5a16a33ea0bac17b051a34940ba8889164633420bac17b051a349428a807d03b6016417480b70ea6221c3d08cbd02ea334433383c1041e0a3a0bac28d02f6349428a807d03b6016417480b702ea338c174912e82eb1d4c44387250ea222143a2828d00fa016437e870105d644ac15182a718520aa410480312286021c25a8175002d1036156879e851b05ec1468cf30819228624c80590dfe1bf4450517b816e1d4444288110eaa22043fa86ff0dfa126429a85310baa1374242842909b133ce6798d0985da1a9a679c42122f61aa2450d22d091610a42ea922509b11e7e915914288434394352440d881a0a340bd8421114233cc06980c901aa4804177879e99e705ec146840d0842228437f86fd0186136c218842905aa42040ee807d00b202dc3aa88810fea46ac0bd8cab00b233d465a91bb19e5228613f83f506220bfa210c28d1142108406980c901aa4804859879e884305ec21086a694f714ac354442182f6420403e81dd081a228465582e300b202dc3aa88810f2e1fd43a8888510220a34872917d084201f40ee82e300b202dc53d920e88431c042108d08a2fb46046864a7b94f645f2907c701082a32d253dc759107e21c41718a7aa1cb1bfc37e90e4a3030b8c02c8701197633e4107864108320d84129517d8e02342620a8cf4914305ec146840d03ba01f41e08d0922f62284354517b8a3a45ea450c7130e021bf437f88a10e0642bc26b84db018a45ec891c43101c21412857c51d0d49342668480c901aa48fa684ccc1041e0b8435e86fd0dfe1b14329908100b202dc3a887530eaa221444388810e7220443d087f5051242bc6738d09055a10c461684f309b142be37e86ff1a26420485784211a42439628e80ef24ca136a210c05909321082857c701164233fe31e8d2688431bfc37e85db0bae1214297842909ba1362206c701081a108444490af198d10860bd840d19560a3484081dd00fa1bfc37e842119fe030c16a82f505d6136c67a8cb519b210c432080d324b633ca67fc42102f61034655828d0e02463c67f841523d933fe37f86fd0e020a9c01584d909ba136c28e82a3055242040ee807d00b202dc3a888850e8a4392655d0b519fd1086206828d02f642040ee807d00b233546568cc705ce32ac8c79123084132ae0bd8cd5195a0b9c665828d0dfe1bf406184d709b613742148431249e4932210c79705ce1c0420c836122f91036146817b2102077403e80590dfe1bf421080c305aa136c218840d11120bb46658cc9198600dc24a80d3245d103614686ff0dfa108406184db00560b5405f870119560bac152840d01a603543cfd263212e3382206c2a902f61af437e86ff051a136c21880292102077403e80590e021b1c05b87510eae221443787390fc2342438986a90a56425c3cf840d06c22c6c2ea8b0902a6163a3cfc07d00b202dc3a888850e8a1bf437f84d709ba05dc0469181183219043cf4d0980b2344c9098d0899570a3437f86fd0842030c26d842909ae)))) (q (q (ReplayFast.packedGroup 6 0x46ac6874b9183b6077467d47cb8a4e0a34444807d00b21f2c05b8bc7051a222403e80590f9602dc0ba8287251a43ba143c5f7050d1f2e24c8527051a22240ba807d00b21d443a98885110e1ce44088773243e14c429a87cb19f64a8466847cb89ba149424c80bd0f962e4467b84e1226a30825c8c1750dfe1c045c883c10bb22c523e5c4dd0a4a02f4295807d198e1f2c2708c1b226b0c5405050ef991a0b846434bc799f60b8466842878dfe1bf43808b0b17962f1c1438401198d287e3aa88810fea1d4c4438773217648b49438cf6851b42cc14648bda1de02da25ac2df21190a360ba828d096a33e407788bd0a0e287a45ec28d096a22f488ad27919f522f614684b519f203bc0ba81dd117a287e3518cf5195632d437f86c50d7a1bf438086410ca622e45e68b0f018a0bac663830f050a287a45ec28d096a33e465a807d00b214742908cf719ea47b4655842f0c8202dc3aa88810fea121c24d8cfc896b05d425a92490a0e22f48408d250a324a7a45ec507242512d625a828d231e05d437f86c50d7a1c0428f8527241e49d465d86530c822c3c5e783f916a112d614681750dfe1c0425a9213222a32f465d8cc10e2603bc58a88bd018a0f0489a511583b601f402c84b5242647b488a80b6a4333474668920981de20ca89ec19b243144560ba86ff0d8a1af43808653253e482432088b9161e2f3c1e08713253a334225ac4b523da478c0ba86ff0d8a1af43299115197a3304389913d179d44560ed807d00b202dc3aa88810f2e030c0ba86ff0dfa1c049148641161e2f3c1e083ff0e26334488a8252a453076c03e8059016e48260ba86ff0e0234948c091ab87821c4458a44b583b60a3403e80590a4a148468a8cbb1a1a10bc17280b70eaa22043fa8481090e126c68f44818c7a347a146c4b5051a32d424086ff0bde05d403e85270a4633d46558cf70c8210bc85d920921831fcc680c88710010a3614684b58a0e142c28792131a250a3624084b5242647b4146483385d60312146c6ff0be615e4909807d03b6016405b875511021fd4261828d196d130e02c8499245112d60ed848100fa0164293852323da02dc3aa88810fea12d465b8cb9085e46aa25ac07d03b6016405b8753110e20043d08751110a1d1429180c302ea1bf43808d01093248fc68584b5098612fc33380091065340603e81db00b202dc3a9888710021e843a888850e721af429386c50ca6148c06081751a02342c25a9225097d340603e81db00b202dc3aa88810fea1d4c443877302ea1bfc3808d010782060c58780f3002603f4320848523fe3192680c07d03b6016405b90c1230112062408d0119e94a962868d0e9a033404240817524264a7a951c0eb01894a861e08183000a01ba94fc6ff0e02343c6898713162a22f41e08ccb253b0bac94b529b80b202dc3a888850e7201bc0039090a52f1bf438082a3062f0c5c062529181d60802680c4811a0233d2904d21b097e331c270879f18413406240817500b234048f151e580a2027a8f1c0c302ea1bfc37e87011a1e344c3898b15078247946654d0183b6141c061807d0dfa1c042928d0b196e0b9405b87510ea6221444387450ee61e8440084b5097e0024904883399961e7c1518c230552022a25ac2e5017a01f426e84df09c23404611879f00a2332c8f180a0890305d403e80590dfe1b1435e850b093212d490991ed0ca6120467d8cb51956077432080b7179e1d443aa8885110220443fa85350bb248a2240c4b5242647b424c850b02ea01f40b980590dfe1bf40ed80b70ea61d543ab8887110221bc3b987f5107a48a42bc929101d6120426d8025005203141758155106512063aa88810fea1d4c44388010d7a1b14329850b02ea01f4240922d252e451432084bf2436138494cccad0f3e306294bc75511021fd428581750d7a1b143298481245a4a5667f8cc089031bfc21784811a2e346c3898bcea5230164285849924261d5444087f524521d4c44387730ea22214408873903b61af436286530dfe1bf48f8929109ae4a4e26e8530a52312642859291245a190465e90ff190947c60ba86ff0e02349464d91810bee47c2948c17500fa016437f8009002610bc240806d02fe324c0f78bc4a45312142458429085e49ec8a28d1a896b1264285817500fa016437f86c50d7a12d467d8cb503ba48a465591ed0ca6190405b8bcf0ea21d54442888110221fd429a85d9091548a6285817500fa01642928cf7085e48a485d928f8c7a33f2914c7f30fea221c44088010eaa12fc05b84e105be2bde610879f198d12d624c850b0a5601f402c81db096a47b429480b70ea6221c3b9928f0af22bdc94680c102ea48a257bc07d03b6016405b875710de20f43a988870ee6030c0ba81730dfa1c04419924515ee0a9c2bd820908423142947c75511021fd43a988870ee61d4444288110e72076c05e84990a1605d403e80590dfe1bf4242848b0852002400984d900da060c0bf84dd0782065c297918103de19041008c84896b12d4946c0bd040d2e4602c87530eaa221c44087730fea4a1c24244b58a4a076c285852b02ea01f402c87030dfe4a3405b82e105ca12d465e8cad190a1e7c2fb8501183213845c8528d8a4a1264285817500b21d4c3aa888711021dcc3fa9287090a48b42bc928925174a2c31e8cbd0af63142945cd230af6) (ReplayFast.packedGroup 6 0xf048f78b110966031429f8afa830344dc67a914f0dfe402c8ab81751a0a453c8ce807323d60f0438081750dfe32f405980b500fa01641b0908d0f362b9c41f841f0ef2325c0c080ed219d455e0ba8287237601cc2838d05233a453c89b83c123fe09fc38286ff0e02455c84b82ad059e27fa8ffc0730a26342a8f0c83f03fe1de40cb8180a26f453c8ce8d0500e6141c37f8517226e01cc28b8511050e05d41e0924904fe1c1437f87011a2e425c1678c29236f0ab44ff519d850e337403982870a22145c66f920119c5341603985071a0a42048b585192492343a8cac41f23c145ae37f85ef1a49405603990812376492468e4d0580e60a1c44e8ccb0a2e34149008cd0913b141c44e4c2b99c2330c3f8c2f7232901ce14386a720f601cc3f8432388360c2a039d1bb233a01f402c8073050e0c8c44491fb016e1d4c44387a10ee61bf417d9015185633e429086a10c6e33d49038cfc98570bec032828702ea01f437e83c10306004414482ad0d5a148480986a1018a47bc31b80e31856340c611501585f6222437e8ccf0a421a8431b8ccb240e334a60cd16b19810c8e19187f1850e1a9a191d1bb233a0a1c80a87f1239e46dc67a807d00b202dc3a988870f421dcc03981750dfe1c041e08b1503060604008819705120aa415682ab1832016405b875511021e5c3a888850f5a0c8a8dbd1bb233a01f402c82870fe2473c05b875511021e5c3a888850f5a01cc0ba8cbb19f242341b091b706151fc68dd919d202a1f2c14387f1113a331a3f8c7f12376467480a87cb00e60a1c03e805905b602dc3a888850f5a22748df9105190d46760ed92791721405680a919d050e473c039817500fa016405b8753110e1dcc3d091ff196a0f040c181810022065c14482a9055a0aac60ccc19227232728ffc75511021e5c3a888850f5a0164846911306c218f418591b719f9467614391cf237601f402c8cbb19f2083c0ed84812121405603987f10a4249548ce8cc703b6484424d8cd28fe301cc8dd86fd0e0232ec6678cf905ca0bdc15382a303b60824154923880e70a1c353901523760a1c670924705fa404c66f85210dfa1a8431b87010832339402c86c50d7a126c217925f0c9e121c62a83770fe2335c442816500e5405614386a7050e33640ed91bb202a22249238cc323fe126c6725015850e33640ed807d00b229ec05b8753110e1dcc66e828719b2076c8dd8ce102ea01f492a8cc3202a47fc0c18181092a03cc07b819719b630ec02a8575026948ee1e0836b151948e603e8059016e1d54440879702ea42241258361236d48ce3898641179d47fe03e8059050e473c05b875511021fd43a988870ee609fc0ba86ff0e02405444d818301e6004c07e848523fe3152908c07d00b202dc3aa88810f2e1d4c44387730ea222143d6873902ea32b4663806f000a001c0c1824b07ee0c2a8f8cce30af631528ddc52b229f0a1c3564d1f99b2287c673428d8bea14d2143c301051a019417682870a0e103468f92472102453c57a4d1f881a141c176851715ea439435190e295eb1bfc2f78d1c881b141c37f850b0bde4a92143c287081a076c859927d1721103614682ed0e0210542068287051a0bb44448065060205d4877924723762bd468f9180a377453c67c4d1f943e347a8c0cccf229f03bc06250efa4ea332c4008cf51a1e287e37f870107821c4c58a48019a261f2e2908d0c881b0a3417690a9050e0a34176888902ea01f402c840d0f9648c405b8753110e20048a790ef00fa0164146888905da0a1c20687cb246202dc03281750dfe1c0450f83c1162a1c4c68fc0c501de34823e5c30100b21bf435086a3247618dc67c92811a3e0b8424d911c881b0a1c146888900fa01643e58c91246202dc2068cf90a3e33ea206c753110e20041438c91051a22240ba807d2376103428f8523241e486c68a4c918a4e148468e47cb850e0a34176888902ea01f402c87cb246202dc3a98887100232448a7ccc719f232ac872921b19ed324603e8059016e05d437f87012356287e3ab886f107a05d437f923923011f2e37f87010a4233e48d58cce850f0a3417680650f960a1c0ed92a3229d0a1e143828d0e020bb420a42878f960a1c50f8af5a31e343a50fc07d00b20a341439233016e1d44442881115ea287c67a4af58f960a341768065248217dc9518c90850f1f2c146888900fa016437f828715ea48c405b90ef226f17bc67d50ef8ea6221c400828d11121bfc2f7840d82ea01f46928cd1081a486c68b4af589320a341768889231e33ec295817500ce1bfc37e870119a249a41e08af51a2d0a1e3e5828d111205d403e80590dfe1bf41439231016e1d4c4438801143e331c655921b226e33da50fc7cb051a0bb403292a30eae21bc41e85d3051a22240ba86ff0e0247c43898b150bc60f042fb8c86850f12643e5828d05da2224032817500fa016450f828725463232143c2872419287e14682ed0f961bf435086371112019495184990a5605d403e805900ce1bfc37e8701242243bc64380b70782287c57acaf509ae136c914c44f095d484690890fe8f970a341768701082a1f2a90dc42f243501ce39c8072a43f1bfc3808b151616176458351bb91123344291875511021fd444491bb19991f2e3e58bc78a561a923e5c28d111205d437f87010a4e2e443e58cf51996)) (q (ReplayFast.packedGroup 6 0x34946688cbd18c2311c03f8641041e2dee1b5815d21d62b62206d1c301aa01642068b1500fe45ea58accd50c8232b2206c6bd0d8a194c8e180d500b22c1c03f840c960f33546568c5311431c4c1b58ad88f9701cc6408c6b0c821af4362865305d20354295850700b21ccc2948c7d0e262324206c0b70ea21d54442888110221fd445043a980e61c1438186ff0e020bc43518c27075231cc67c90ad032a008408087cb00e6096463986ff0e0206540808c3f02ba46cc02c85070a4a149c67b8cfb19ea10bc5e643a98752484c200c31924e50ea620686a3184e01cc37f86bd0e021b1c28385250a4e1ccc58a83a918f6324468a908f032a020462f858f01e615ec5da8b0708022dea58ac0730a4e1ccc28386a3184e0bc402c8b1500fe0b8405b8751110a1ce469143a980e6149c39985250a0e10343518c2705e21bfc35e87010d8e0ea45888c791a2e01fc170908f032a31742c780f30af62ed45838b7b87fe459a1d4cb7b111201cc29387330a0e03043518c2705e2016437f87010752423c0ca802701e6040467f8637217605d43fb82e110de33446298c390ed234162bd922299ff1b2435e825d04ca0e421d4cb7b111201cc29387330a0e02f43518c2718da0b841d484dd09be138463a8c1300a244d25bdc0730a4e1ccc29285070d46309c17886ff0e0233fc65c8b1118f2345c172807f16f533fe03985270e66141c17886ff0dfa1c0467f908f032a009c1538d0505c2404e1728cac9a0b10bc04084990d46309c02c8175016e1d5444087f52516121267fc0730a4e1ccc28386a3184e31ac1728175185718f463f440d8d46309c17880730e0a1c0c37f8701081a31cc67c90ad032a008408087cb00e6096463986ff0e0206540808c3f02ba46cc08a80590a0e14942938cf719f630ac67a440d8d46309c17880730e0a1c0c37f870119fe103463d8c95a15a065401081010f973414062440d8d46309c67f80730e0a1c0c37f8701081a1f2c63b90ad032a49cc0808d048f971a8c6138cff2425103637e82f10d46309c67f86a10c6e1034170807f00e6016437f850b0932463c39980b70f961d443aa8885110220443fa92670a6248ac68b4c2780e6034406480d5192a309c8658c7a99ff01cc29387330a4a141c20682e100fe1a8c02c86ff0e0202dc3a88755110a220439c87671a4633fc63d8c91211e065462f80f30202349e2bd92231889348e03980590dfe1c0463b908f032a316c0808c411a3f00cc0ae806a99ff01cc02c86ff0e021f2c63c8d17211e065462e80f3020215ec9118c4296f7423c0ca8c5d01e612061b59204881b1a8c17880730e0a1c0c37f870116f612044448ccf18da10348568195020233fc9398d0581c203ac0e74cff80e631b48478c530dfe1c040ca810118720574019811500b214942938b1119a22c54615c4bd179b12642bd806d090a2c4e85e8738947b01cc37f86fd0e0231cc51e8cc68903484c5bd82f100e614942938b13162a2c4439982e509012dee06480d524c91206040850700e6016405b875511021fd43e58c7b19221204847911118bd2c5603986ff0dfa1c0463b8a3d19952c4e03986ff0dfa1c046358a3d19592c4603986ff0dfa1c0463c8ccd147b442c0ca47cb80e6045425b83a88e67077c0f18c61211e31f21d4c081093201640c0c0b724c21d420bac05901021ccc85d407380e6464c859807380e60354069817503021f2c1d492711a3e338a1d4c7cb02ea01cc06980c901aa06041d486ff0d8a1af437e8a3d05da43945888cab19ee33d43338cfd0c9218e45e64b1182ea01cc06980c901aa06041d48a3d05da43943e580c70dfe1bf438083c1162249cc28f8b13143e472a589c175030228f438086ff0d6e1b1435e825f04ca18c469386490df62c345878655162528f63e5817500e6034c06480d503020ea437f86fd147a49e46108cab19f6425c89d4af5996a32ac37f86c50d7a1bf43298cf50c822f3251ec7010dfe05d43e583c103022c5437e8b110d8a1af43298b0f0d0624566608cff1a25226e1c791ea8f9705d403980d301aa060437f87cb24e233646738cc319c622243898caf1136443c5e7489b80e6034c3e581811986222488347cb82ea01cc06980c901aa06041d486c50d7a496c9378af70f96019444482ed19a243948c090ef19a6192431c91e88f9701cc064929901aa49bc0c0925b02ea1f2c44d929e91730c44062489b8dfe1b1435e86410ca622e45e7871324311f2e0ba807301a6032406a818107521bfc36286bd0ca6478c3208bcf0f961c4c24d8d228f971bfc29d8b7a87531bfc37e870119c233e469092650782287c5888d1d0cce34542918af483030604351807301a605d466c83a923d512ce86287f28753060429086a300e603540698c2b19b20f0438081750dfe031c44d80c505f632bc0688c89014e02a403e805906c242348f0879a830301cc06a80c901a6031c0ba87050d6e1bfc36486bd0e02338467c926505e20f0444d80c50302097c132835719da1bec143ca3d16260ea448a41818f961bfc36286bd0e0232ec240864f161d01ce14386a720f601cc0ba86ff0dfa1c0468281812102405425983c116222c54343900b1a491de620f8ae6896701cc0c09081249233ea0c0cd0500e6453c0c0806505f6404c2598cf50a2233da259c6fd0a0e404c0ba86ff0e02) (q (ReplayFast.packedGroup 6 0x199c8d48bcd184f107c0fb48c794ca1bfc3808195020203cc84790e300e6045402c88c7010202dc3aa88810ece30646138667248a488c6244c2780b230e46828cd09833306463248c780b2333462e8c431a2e01fc0ae857b250922d666f8cc30cce339a1d4cb7b02ea01cc8f68c7f07521ccc64a840d20290ea60ba8b7b23da31fc37f8701032a04040798027211e2f1c58885ef16f647b40ba8c7f211e2f1c37f8701032a009c07981011622438c02c88b5016e1d544408767184e2dec0ba91ed18fe423c45a86ff0e02065407986c90d7a0e5c5e390e30752231c3918b0785522c1a45ac6c70d7a163c36286530102346c62e8d17228a15ec45a4b0780b2440a463ccdf235e31548f8808122cd0ea663f908f178e1bfc3808195004e03cc0808b1121c601641d48b07118e01fc8fa4b118dfa1c0406182a7162131fe87180730dfe320463c8c6b18fe439c3994c7f8c8202040398c6f01a6481c63f4bb580e6016437e870101860a9c1049091049a1ccc397849920292dee0ba80730dfe1c045bd8bb51a46019435682fb18ee42b40ca80c502024252691cb7b192a2dec37f85ef02ea2dec5da84c3211e42b45e386ff0e02065401081011a460bdc53d8059212e32b48e48c51186e32f403f815d2322435a84bc175176a130c8478bc70dfe1c040ca810114f63102691c0c5212a1ab2620cc5b1a46310284ac7050e06425a5dacb7b02ea1c1438186ff0e022ed485681950042040484a86ad05f6031484bc0ed01c6073a84acb7b176a423c64a8175178e1bfc3808195020229ec8cf82f70752420665c8c5d1886348e1b5815d2145325603986ff0bde1cca5e3c0d101a6442493143a9885e14440408a7b0dfe1c040ca810101e6423c02c80b70ea21d4c3aa8885110e220439c87250ece1e5c1d48bc7184f314461b916524452f1e37f8701032a0404079908f00b2083c00b8033185e0dac84643a98dfe1c040ca8101211e30e462983a919592ed65bd817500e61bfc37e8c6f18f20b6c0408bb50d5a0bec350863718fe340c8058732976b05d40398c6f0dfe17bc0398c6b01020b6c3998c7d242e31fa5bdc175103f14843564801a39e47ec6614421984e016461c8c53199e00cc91343a982ba45220bac073022a016437f86fd0e020ea40ba8c7304b232ac0ca91b30052040461f815d084201fc171866719ee136c67a85070a3a148c6138cf919f612640f0881e884305d451e82eb198d05d61d487030dfe1bf4210817511120bb45e3880114ca14ac26b84db224649ca0bac42100e61bfc37e870102ea2dec26d8c77005206525bdc175075247b42108073022a1bfc38084c3211e06545e380f302020bac4648b7b0cce342a5bdd08f199a314c0ef8768919301646328cd51982077c1b5909516f51da637f8701032a0404079908f00e6045402c80810a2a199c6568c3918a605741b581470ed221bc3ab80b701a2032464390cb1835231e03987330dfe1c040ca810101e6423c02c8cd51a4a2dec03f90810ed221bc3ab88c7016d130e0398c7682eb108437f85ef0d7a0ea4362865323da108403980590dfe1bf4399817509b600a4214843120fa31d46408c7d227e125428c8713090e23243fa88810eaa02dc0648c27212e304a0bac6bd07521b1432991ed084201cc08a86c90d8e438c0ba84c3211e2f1c1cb858f05d62c1c03f8bb50cce451468b8c5d0e26348a5dac6ff0e020654079908f00e61ccc632924519820dac8b388c781a203245e644c38d7a1b14329807318f632046358c7d14ca03bc389864105d6231c06241758752438c039873323da108408a80590dfe1b2435e870101aa05d48478195178e0e5c079810105d62c1c5da807f016e1d5444087f50ece130c5bd857b21c105d606a90e300e632046358c790c8205d25e3c7050e061bfc3808c9494cb01cc90e4421978e108406180c107522224400908f0dfe1c040ca802714ca33fa859c07f22cd2006039811518f6320487291a4884301cc5e390150186045437f86fd0e0210844008c77032a009c1538ccb0cce342c8728d0ca02b030c03981150dfe1bf4380851f241e148c63d8d15032a199c01382a7199d108635e83a90d8a194c5e380c300e61b1c21090e51a4231ec65d8d1d0c82423c3898c5f0b1e348e2bd8bbe884301cc39983a923da030c08a86ff0d921af437e87010842423c0ca8397004e03cc08082a7162203440648b07179a199c64990cb18492c1e35e86c50ca6334458a8b068843141c0618073022a1bf43808c8118d631e48d280810f3e0a9c6098209019210825e3c3a9178d2c462838073022a0164588807f016e1d54440876716f6199c65c8c5d185a310a5bdc05918ca31246168cc09623141c061805900ce2c446568c5301020dac05b90f122ed103638080c30dfa1bfc0ca8027054e0404079908f00e6045436486bd072e10342918b7b188f077c6328c5d1833199c6294b7ba38603542838073022a01645bd8b1500fe02dc3aa88810ece306402c864118ca3124616c36b22e92dee35e86c50ca6035428380c300b205d468d8cb916223174621820f00fe2dea206d08f0d921af41cb870101861bf437f8195004e0a9c8e1810101e600a424c80d50a56141c03980590e6614a426c84dd176a1034921807f03012f3664d90cb18592ed603987330d7a1b1432991c300b2) (ReplayFast.packedGroup 6 0x33346568c5306d6314c37f86bd0d8e05d4665858f19a215ec2d28ac687530ea4206921d0a522c1c0738063117114a694683a9081a14a467b8d1b07821c3c68345298d7a103436290df07522c1c2948653222e147c28380bd0ec61bf43808b0f196a33d44598cab085e190405b86670eaa2bd458f888102ee1fd44f18487091e4492587c3c1161e42d46864b0f8782445c5918507017a018c36486bd1982326c10780d9016e1d4c44387730f420a24154908502fa03cc51eca3d02a514a6294852b161e33dc68b8d1b07821c4c6834b0f961e33ec69283c10cce44aa587c6bd0d8a194c2d290ef161e2bd43338caa961f1bfc38083c1143e4a545874b0780e61b1435e86fd0e022fd45fe8c0318160f04333865319e630021b4c3690fbd10362068a6581d6081a51ec271071d2326022901e8c97169403986ff0e0246ac5fe440d8d460bc4031876300e6192c5f78c7b18ce039c06c840d0189192e3259212918f039c062464b8d460ea43b18527081a22cc45d864b192e036464848bb9a2a036464948b399f20364646464b8b4a1bfc38091aa8bcf01cc5f880d918090ea63b180730dfe2fdc6668cad00ba22ec66a851507524a342f385f3199615e42178b15091a1fe441f826d0f36454464f45e780e62fdc6368ccd198e33442d286c90d7a22ca1d4c8bb19aa32b463690df0dfe1b1435e83a90c9645648f485ef19a10ea66438ccd19aa1454656805d0ec61b1435e83a9016e03646678ccb0a3e2c54668865323d10ea666a8515195a01743aa88810fea0ea46688ccb0a3e10bc58a8ccf090e125c66943a98eae21bc41e8753110e1dcc28a8cc70e2616941d485e6917701cc5fb80e700c60bc40628ccd18da331c0398bf70d921af42938cd10b4a22ce138889a8ec71d8c17082df19691d8e8098cc6881b445c29385070d46437c03980b7081a1d8c4598c7317de31ac1b1827118e122ce2839117016e1d5444087970a4e22cc65a8cf5251e444a459c36100e647ac80782710faa169465e836319dd1f5665c836319d51d8e2839117016e1d54440879705e21d8c3ea8c6a8ec7141c88b80b70eaa22043cb85270d921af43b1838f211a32d465c8cbd0f9716948f547698ed20a223b1c507222e02dc3aa88810f2e1d4c44387730a4e01cc3b183c10ed209c41258bf48ed3004410781831972169465e476380e609c45fe440d8eae21bc41e8753110e1dcc2838cc7199a31b46678cd1190e16942fb85e1075315e494441758a4e484a039c073235a1c0420a807380e6016437f86fd0e0205d41d48c7304b2423c0ca8bc7004e00a40798101081a33dc26d84d919ea030c28385250a3a148c26e8a3d054e48c467d807f03c2231c05b440d80e60ea412c8c730dfe1c040ca8101187e05740ba8bc7236602042068cb51112200421084c303c2468467d44c380b2435a210c51119e9103604080730752096463986ff0e0206540808c3f02ba42b40cb8175178e46cc8a4873b110e1d1c20681e103a633ec6469279219630842708088881b05d41d48cd900e6096463986ff0e0206540808c3f02ba2f1c8a48739110a1d8c3a882d9010203cc02c80b70292141c28985790be633ea1d4c17500e60ea420680651112200426184210dfa1bfc03987010f9631dc0ca80290ed2136a3e5c6fd0dfe016438087cb117606545e3802901e6040426d84d90a0e147429184dd118e02dc03f807b18a6334460d90cb1165231e02c87510eaa221444088110ece231c62f8d271a39231e24c8530917701cc02c86ff18de312c86f8c8101a6146405b875511021fd43b4927b085210c463a8495090a15e42bd85f318f91f2e0398059211e31bc86f8c8101a6146405b875511021fd43b4927b005210a42188c75092a492a3b4c51d0d51130e032852505f649ac356440d875201cc20684218e66148c64a440d82ea29ec37f80730e02103466e8c77196e034c847819502023102206c175075229ec21086fd0dfe1b2435e87010d8e130c8478195072e00a426d840d0a3a148c62f8cbb1a4234742c7836b0e2615ec56444c394f610840398059190231bc635913f0a32034c8fb84c324f610c463a849525361cbc006824c898701cc6408519227e31ac37f86bd0d8a194c28e8523176a31ec3e588ba884301cc02c852524ae49ec014843120fa31d46378c7718d631b401b849501a601bc39c88850f2630ac88943a980e604545bd8421111229948478c470752342c5bd84211112299437f8701032a04040ba8bc7211e470c02c80810986438c05b44c380e604544448c1900b21d4444287390986199c68f8c3889871d44442873900b2347c62444218752130c847842103be316a210c17516f60ea48f684c30dfe1c040ca8101178e423c8408b7b23da05d41d484c3211e2f1c37f8701032a009c0798101162210843b485130a2a45aa3b4c72301021bfc3808195020203cc5e3908f00b202dc3aa88810ece1da40408b068ed3016462a8c3b185a32ba210c6ff0e02065408080f3211e1da446443a996f605d4039811507522224532908f178e22d46238a650dfe1c040ca8101211e470c8718059118e10846668c5d188601fc019815d016e1d44442873900da126480a85ee88431bfc2f791c300b2020405b8751110a1e1439c8073022a423c60c86ff0e02065408090ad032e147c80a842124ee))))) (q (q (q (ReplayFast.packedGroup 6 0x28244dc07317ee03b403e8c1b019a02dc3a88753110a221c3a287730402033403e819702fe09bc0028c17010d1de63cf852102ea1bfc3808779195a32bc64283c1083e2b9c2d285ef19791de63cf85210dfe17bc3bc47e180e61c045f891fd17d11f2e3ab80b68ef301740ba8a7b03b601f437e87010ef21f2c44d83c1119222842d28c97083e035c57784bb016e1d4c3ab888710de1dcc3d087e10ed2477c1558363195209bc67748a1808a1adc37f86c50e021204573841f201209bc3198c8f1906228464c48c9808a1adc37f86c50e02338c2d28481201209bc66d863319423394450c6211619226e041852b14f6076c03e8cc3190e334491e80d7232a144c05b83610eaa22043cb91988f971c143818701059e072c3e583c1113622842d28c9723fa30a2450c6ff0e022b9c4ff841f055a305244dc6ff0e02322460e8ce3033616944cc47cb8dfe330c60d8c8719a2066c20f85a5134d1de603986ff0e022fdc5fc8bf1201e0f043bc479f82ea1ab2393c50922c11c9607b817c8d8f1c1416786ff0e02307461485a513fe305c13784818d921af444d440d80e61c143818c0b201e301c5f88a1f17ee1e7c0e5913d17d10ea603986ff0e02403c6038c0517e217dc585439f8dfe1bf43808a95151a12dc5434175873e1c0437e82eb054e008c03983a917de039c0628175190231ac63c8c730f3e1c0c36486c50d7a194c63b8641081a0e5c625836b0e4e2b6428087130a3e31f2206c6bd02ea1b1432983a9190231ac0398bef18f231cc380839f0dfa0bac15380230f3e1c0c36487cb04e22bec1c78c710a020d8c45043a9873e09fc1d48af71776329401d8cb500ba05d45278cab19ee01f48f687010dfa0bac153820919ea10bc320840d18b203f40ec80170e4a221c3a987f3016e44440679114881b01cc5fe839f0e021bf4175898f054d0ea60ed807d02ea1c041cf86fd05d60a9c01186c90d8a1af43298a3d072e0ea457d840d1972317468d914506d61202206c7030f3e14045dd82eb0dfa1c0415182a9054e008c03e81db081a1af43628653222e082413f86c711422324628836504e232ca464c7030a020dac62f8c1118b6138457e864107fe2e7a450c79f04fe1bf439388c92532228465d47278dfe1bf43938aca91931bf43208d0d184622862708abf0d062b02393cad7096e2af2363c07d18ca348492d91d11a2603f439343a98d921af403e81db147a0e5c0ba86c50ca60ea465c8c5d1a3645144508d16875305d403e81db0d7a28f4364839707521af436286530dfe1b1c6608cb7197a32fc2d2863915951b1e36386bd0b1e1bfc4648acb158e45649228d1291931694692915909011036871911700e6300c4648afb081928f635e817521c6445c380839f0dfa0bac153802700460a8c154879f17761b243e58afb147a2bd257dc0ef156f147c06247cb82ea1c041cf86fd05d60a9c4c7840d8d7a1b1432980730dfe2fd46058c01201e48cc60341758e020e7c37e82eb054e1e7c03987030d921af436386a30a021034293817518fa31dc6398c7917de31ac63d8c13131e13841cb8c4b0b1e0dac2bd8ab682eb0e7c20685270e061e7c35185010e021bf417582a704fe01cc37f86bd0d8e05d45fe8cf719f22bdc67d8cf5131e13842d28c590b1e15ec5c5440d8e021bf417582a700464a5a0bac07d081a1a8c37e839f05d61c0415182a9054e1e7c5dd827f222e05d48868af5131e1f2c65c8c5d1a1634546128d1705ca0dac07e8ab98af6033c8b347cb82ea1af43648397222e01f43cf86a30e021bf417582a704120a8c1548bbb157203f43e58d1d1a1e32a46148727885e00ec27080cf0116005c393874895731c0c28086ff0e0248d462f8c1109c22bec5c983ff15712bd603988c91805263e01380230d921af451e48c980e62fd46028bf317d20b9401d84e1019e14a687e808a873f1b1435e86fd0e020e7c206921d03b633dc65a8cc71956199c3298cf515ea19040bc8b1e881b103463981750e6510360ba8b90875347ac2d2923506d632f21cfc529081a1b2435e83a9072e01cc36286fd0ca60e7c5fe8cf7196a33d46558c590c82199c4648ad6873f1af420686c50ca614a490e86c907520e5c38083c1073e32e462e8d1b228a0dac549439f8a52103490e86c90d7a0ea41cb839e922b263c1fd8996873f0f0448a86bd0d8a194c37e8701160e3304333839e960f1bf4380836b18b6319460c8cf2922b1af436286530dfa1c0454a8a930cce2452294c40d0d921af41d48397198e32b4629836b19aa1b1435e8ccb0ca62c54240c70f15b1103636486bd07520e5c2068c7318d6312c1b586bd0d8e05d463b858f18fa15ec3888ac8881b0ea420686c90d7a0e5c3b190df0dfe1b1c0ba858f0a52120467b8cb519ea33ec62c857b0b4a2b1c464c36704e233a2240c6c70d7a05d42c792130d461c041e0848123d648d44648cb91a16345c1b5857b1515278e628836318ad232638186fd0e0248d42d28cbd06d62a5425b8a870a02232427e44818d8e1af42c78507222e2c1c91a89e301fa32e46858d1711761202583c6ff0e022a3490f8cbd06d631824f1c5070e02169491a8cbd192e324407e836b01b22a3c05b87530eaa221c44087730ece05f40f781468a531b2435e839700e61bfc3808bf517da2ff4807923a881b1b2435e8397198e) (ReplayFast.packedGroup 6 0x22561d381df190a30dc6598c9d210e1dce20e87cc8df71d643b580b7028e03d461980d918891a263808c51189a315c20e83630bcf2a0c14289f4884f1b1435b86310d7a1bec1448cad190e46146298ccf198a327c669836b01b210741059091155a19545534325896e0c941d3839e881b12dc1cf43a786ca0dac659439f873e2a72192cc51189a315c20e836315390a2602d805d18a10a1e0b98115211e01cc37e870117ea300c5f88bed05ca07541b582871816199c5fb82eb064a0a9a143c08100ba01cc37e870105e21a8c60285e70a1202dc3aa88810f2e0a1c1298209041e0a9c5fb428780e6302431e8c0082eb01cc382817511120a1c6398bef18da0a24637826904c6468c6388c69059631f420d82ab0e222852144c28702ea01cc1338bee850f05d444480730e0a1adc37f86c90d7a0a1c5fe8cf7198e0a2466c826904c61bec6748ca505960d5c15583a70b4a468c67d43a793de28841d38a08851301cc213428782ea222438286b70dfe1af4206828907821a2413482630df60b2c3b991a1050d1dce3808cdf19d6225465342878d921c1435b835707821bfc3808773114216944ff828711770aac65148a18e0233bc654889588360aac4fe477399c6335c2d282868d130a241e0840d02ea222403986ff0e022fe4344877304c22fec20d8ae68ee701cc5fc87050dfe1c045f982cb0ee51a26039901d0d590a260ba8889081a20040ed828921be01cc38286b70d921b145fb8cc3199a09a41318cd30c6233141658c9f06ae106c344804521ba30e419e8a4d0c42407c66446898dfe306c60b80cd0d12282444a84bb211110360ba88a1081a099c0398c031646302a450c1750512103413383c101d601cc38286b70d921af412f826517f61bec1ab88a1050f1bfc38082869143403c44dc52724e510360ba888900e6099c5fb428982ea222486f8289081a33dc66c8c8d01ae07440398bfd111220042108cf500be098c8fc46c797961c645a6440d851205d44448073081a300c64986c7008a222403287050d5a226c40fc26305951036144840d0d4d177628485151a4110360ba8289081a207c2ee489b81d2028429e8078903f0bec29080e900ca03122eec2890d59103644480730dfe1bf43808bf717f22fc42ee83c1083e2bbc57386ad180212dc5708c090a7a13e456f849317fd0a260ba8073084e05d4039840d051205d4133881e9127426464d481f911201cc6058b2317ed0a260ba8073084e05d417686fd0512149c35086370d46222486f86ff03b6207c6668d151176342c68c82e100be142c24b80b70eaa22043fa91d70915207e0ed817505da1bf414485270d4218dc351888921be099c240c07317ee179c6028c0118120b84284805f085e125c88e428982ea01cc144842784ce2ff2144c17500e60a24206c26718050a260ba828904ce10321d4d0b7051d0a260ba88890d46099c0398bf707820ea20bac6ff02ea0a24805917d0d510a26213828918f202040ba86a718fa31bc6358c730d921af4356881f071e31c4240841b06c62abc2eb8aa4903f31ac637852118fa47cc399807317de29ec1378c69103e033484d8c12903f082c02e86fd2122440c31b82ab0d420bdc6364427851231e40ba8c7314f631bc6338c7318d6109c2888c76884f020406b81d500ba458a144c289084e01cc5fe87f181ca081a3f0c04b20111e7e1559102884f0a240ba8cf70d4e336464680d703a232d416c805d084e33a4212879f22fa33ea3cfc07d0dfe1bf438085130b4a42245738b5305520a147fe8cc6884f32d48be84268ef30bdc3504427991a074403e8cfb0a26109c29087f100e62ff466c80d700ba0b6413791f8884f323466c8cfb0b4a1bfc67c85f7084e2d321cfc39f07f22b023b9c2ab13fd0a260ba82890d4d1da602e824c8e4b1c1437e870121860a8a325c71713650a260ba87050dfa1c0414482f705460a9c011821305a6192c06f87688c970a2438082f70dfa0a8c154817514f6076c03e864b1972337c649805d083e035c44e90888c9705d414487050dfa0bdc38082a3054e084c1698023055229ec0ed807d00e622743258527018a03743928bf88c9729ec0ed807d0c961c9406e8769903e0312392c07317ea2fc48aa805d083e4222325c0730dfe1c045fc8c8919c603742d280c50a4233842fb8b4d16160fe45e545dd8e0a0b3c0398bf70fc22fe2144c17514f6076c03e86ff0c9632e4666805d041e0f043bc8289234201cc6018045078232e402e8cdf14f6076c03e8d170bba221c3a987251a2a01cc8158c028e4b036c28680b68bbb01cc60180e500fa1dcc3d087690552449c86e81970e4a310a144cccd19be1c1437f8701059e309415680cd13fe0a2450187a1110e1d4c05b85dd1a2e402c68a850b1a151de666683c119be1bfc649841f232e1bfc3808ae715e6345c2eb8ae88d8f333466f87050e0249b2325c1750dfe1e7c3bc900b11362284363909b0dfe402c039864b180d1b1e1e0817514f6076c03e87050dfe1bf438082cf11921b1c15680cd13fe224c50085a5097632f405b820f22dd232603986ff0e02403c8db8be891430f0437f900b00e61c143808bf919c61694240826f059632844ff82af2136307244dc0ed0dfe402c53d81db00e61c145fb8cc3195a3344030805d0a261694240889b008a01e413782cb0a7a)) (q (ReplayFast.packedGroup 6 0x6540cb81a7004e0084143825917fa33646108c3f00b603940668039051222246638667055a32ac04382fb08421d24062825d19ea220429386370fea444467d428982ea02dc8658287184242b40d38c3f007205cc12c805b03d233641268ce90dfe1c040ca8027032e020437e8cb506ce0a24663839f878e0a9a144c2d9019a42341568948850f02dc0ba90ad034e432c04081730d921af4847824d072204540f48705090247ac25d84b7050e222440082cf0512016c0ef839f04c6305c1d18365194630f460f803f019a14a21d1c70113ea27cc1fc89fa873f05d484781e9049a02dc86590ad034e05cc36486bd072204548f584bb096e0a1c44488010512120407286ff0e020654010870319ae22d41b282fb074e0314290850085131c1444482cf01021c0462b8c55185e3044629841b00720334156840d142a27f42018528850f05d40b986c90d7a423c1268391022a07a405b84810dfe1c040ca801b21961c0c1cf83a72056140205bc08102ea05cc36486bd211e09341c881e9074602dc12c8c8d19d2336402d81d3050e32d444482631002331c65282ab084243ca143c42502e609640e9805b0102045437f870106ce0b645518a83097643cc15482850e46331a05bc17503d209341d1808102e61b2435e908f072204548f584bb050e22241318801051241f40ef880102e61b2435e908f072204540798101097202dc6458c831866106c1b287cc816f077c02d80d7083e02dc84483651176470225cc1df1912335c6508c3b06ca1dca144c081211e10342ee428782ea1b2435e908f049a0e440f483a3050e12f205bc70101ae107c84480b715061d54142888118721d9c1924287a11e05cc08a8287100e018438287030d6e1bfc36486c50e0242b40ca80270202073c1ac80dd01360914317845d00f109360f48175211e01cc1268c0319ee337c62e826904de29ec02d8cb9194e0dac105824b0f3620fc3a68289219642b4612819700f60334158803b010d0a260ba81e9049a01cc6018269197209bc653820b19ee29ec8478c5d00b60dac1258793110a1eb436486bd072e337c0b981150e02324c06b841f15060c1414282a90e463332126c3a304d209bc3f8908f051205cc25e8259196a323466c8cfd194a074c06b907d04160b640408173022a03cc0808c3f007e179c848824d09721a222f3c63d19e912f684786c90d7a0e5c0408173022a47ac25d84bd211e0a2453d85dd0dfe1c040ca80f30202179c6428c8318660dac105803f04961a2600b889f0f35179e37f8701032a0404856819703be29ec84782890bce035c20f80b721121d4415488850e461e140fb815b186a0aac61c45e7851232bc61d8ca1235e082c85383248bbb423c6268c55189e075406b841f21120aa4155872318a50e8e0398bfd17f2120416d83a28903020485681a7032e432c84780730dfe2fe45f6917317d22fac16d805b03be00e424080870e8e221c3a98727016e3014289900b180d120603982a9055a1c8c5fb440d80be316a1d1d08f00e62fe48aa8bed17e2077c20f918b17d603d40ad8073211e2fb402d80810dfe42b40cb81f70f121e2c440886f0ece1d5c0a480b70af2141c28985f3180d0c9607a815b028d07a60ba908f02e601cc36486bd03d222241d1826504ce0e445fe8c0317da2fdc5fd832505c2199c1b290cb01d61034605432583d222240ba807318062fdc192866718150cf60148476864b01cc5f881d501020bb44448065211e1bfc38086a3090218dc67f8027032907a60ba908f02e601cc38286b70dfe1b2435e8701072e07a486590ad032a069c01385e70ec60c9412c8bfd196a308461f8cc704e209b48dc8ce906b23294520836706790c9637f8701032a009c2f380f3003642b40d380eb219605cc08a908f0df60c941cf840d20560e7c38185010bba1a246758c5d02be310a19ec33d13d51bee13883248bcf1bf438089f88bbb0a2438185010d12333468d8c5d1a2a309403f81df028e143c06790f6881b1bfc380819501e600840b98115211e1c0c17886a3018a140428385270e660e9c6668c5d1a2a309468b8d0b00fe2ae21d3c40d23d50e7e1d389e2864b47ac039870317ea300c5f68bf706d612dc333839f18161a8c28041e982ea423c1448173022a01cc0f4825917fa33dc65a8c8d03a609c46748367064a020465a8763198e4234333879b195620fc351875919f222cc8f341e982ea07a4192c3150e450a1e19291ea83d305d414382710bce09b407381e9100e109e030902883d31c148f6817502e6423c36486bd072e04540f482d12362109c8c48c9319d6329c62e87d51886107407a87cc884f020460c85dd0df6109c3338cf11935201e02387050e061bfc38088068d1347ac60c84b70d120e7a37dc289010230642ee81df1032199c624889301ea1bea40cc1df195a321c66a8ccf19a60dac06c863b11791bee14480811832177405b875511021d9c0a3868986d632b43338cc08bcf05d414380e70d4609c413683150e4607a60ba8173211e1b2435e8397022a1c043b181e91926333467587d5083a179a0f4c6c50d92088c8f58061211e0a240b981150e06020425d84bd096e109c34481df074e0e7c28084fd2362011444a820f211a1e6c41f87590e5a206437d8079091e113c01680f3002e07a4619803f190507a60f4816319d9) (q (ReplayFast.packedGroup 6 0x180c33748a9917e1c7c4544c158a8e16b2609c2f507b21062608c05d0ff2446c8499121001a1da2605c0df018930262e385c0980f45043f94c05885e126c601c48718032c4c0374bff81da2ada5fec05b0af6206481b814e97f7436c3a24bf985b6107c2024bf7806e034c250806e97eb184433c4bf385b6107c1d8825908092fc601b8495090e2fbe589806c97db37ec2728f1a97d7011404f4be9820e054a5e6c5e90aaa16ea5e3c10703192eee31c8690976b0d940a34421883e07542104b9183be0dac0a34b8b819e00f4272808a96f700d403743a78c320e9a5b5cb6b0a1a145c7eb4b6b9fd2142c7ec4b638b9a1c2a5a9c7fb09092cbe03f82e121712c8e09a876387de0d5a1d4c07f05c20f041d4472d8ec61cb2184c36b0612429412542c7858e07048c64b1f906a169a58ac6410d212c4620e8420961f427c1254b0d8a1a1f8a583c031093e13940368afd965e022257bc60b0c5d2bd62c8815495b7018c0624ad786c60932565c2e322412b1e0618542957f0f040ed817c957b0bbc57d4ab9826a04f40818356952b10ac2424a8d8d320312540c57902a929ee07f81568e531ca489844b980c612e2527c43508e929061b38726947b1da400a848694430e241c086d0943f0bf481247618ec21d22500c31f078527fe272808893f31c7c0fb49efa39a07da395c149206a1caa4f5c1c10e15278e07181c309f6027a4ccc02b08e5263e004848492931b4c3854427808a037421348c985b218ec8208768917b15ec0a748bb86c2104245ac58902b122ce33f860b0c320912450c3bb02f9227e2e5870a913b085c1224897a2da01ba44ac7310f71224e2158486911714f43564889a2f22052443c2fd082d2216013810906b20912441c2fd018922063e9874c90ff436c393487d86c221ee1dd841090f345b48ec47378e6e1aca43bc0e309f2028243ac197231906fe850806a837b06f40df870a886b10d421986d090e707743f1487180d64284393486f8f8a1ee2240c2d705560834240486981da150a1cac39502a9219607f835290bf0584393485d85520a221cac6f1071d0e361c686c30729216e88c848690b30174848485380ba22f2426c047084d212e0408d02908f0b6490b472f80be1cba41fc1d321b120f603f8a80905f0354926482d8a1a43fa412c2db237d207e040921a9037017c8bf48198a264442090c0f70241203e03d8b62901b1c04823432583a60c92404c1d32441201e0e991d29003142c91647ff80f6450a039c073201d01be02c806e80d70164035407180b201c2036c05900d905f603e817c84970174125408b80f6022a145c07f051505fe03e817e830701f40c1448980be1222243c05f090d021e03d808689830204260448580be1212246c05f0919122e02f848a849f0174127425380ba094a128c05d04a1053e02d814e8293016c0a4414b80b6052a0a6c05b0299051e02d8146897f020425f408980f60222046c07b01190a3e03f828e898b020426247f5910621e23f7c88310a51fae441882c8fcf220c42547e5910221623e7c8810f9d1d8644087608fc722149014721910a1c823efc88510d11f6e44287fe8fab1f9c3ed47c38fce1f0a3c1c7e70f051f4e423882e8fa3211c41247cd908e203a3c0c8470f011ea643a88648f4321d4406479b90ea2132398c88b0e611e5e445885e8f271f9443947918fca21723c7c7e510351e2e3f287ee8ee720fc4384771907e216a3b3c83f0fa51d8e41f87908eb321bc41e475790de1f423aac86f0f151d4e44387ea8ea3221c3c746b390fe1aca3a6c87d0d651d1e43d86b28e6321dc35940178e62005a396c72d002d1cae39580168e431c8400b442181a2016421047338782076c1708404896b017425a472781fa016c866440383a2100a318c6d50c610d6e36c835a86bb1b641ae467b8dfa19ea12ec06504b90f7e38083de8b7b1bfc2de467f8dfa19fa2dfc6ff0b7d170637f85c08b771bfc2dd415980c6056203cc06100f1055e031815682ab018c0aa462f8daa18ba31ac6d50c6918ce36a86328aef1b5c2bb467d8dfa19f233cc6fd0cf10d6636c835886bf1b641af43578db20d5a1f2c70107c90f8638083e087bb1c041ee45c38dfe170a392c6d920651bee025901e8d6f01947f9468780e6301a2f3c07317e117760398be88a5301cc5f744bd80e62ff225dc2c90e1512e617e919a890301fc8a6442196d601aa206c2ad060d100e03e80f7033205f21d3c61700590e8e07f8152838f21d43d441c5838e1c240e2428985b60a220a9c06302a50a2606b828886d343ec3d0430983b601741b58ada8513107c18442878bde17c42aa85c084b320fc3f1424d85ca01740ed836923bd07a63cb88810fbd05d63f28808822b22143b840b780e61c1436486bd0e0205d40b9908f03d209341c88115016e300c67b8cdf19d631748de841b150609644448ccd050a207c1d142598d921af40ba908f049a0e440f48701016e31748de8cdf19ee33ac20d8a8300b60b6c0b9811519720a1c64990cb184a033412c8ccd078e1c92143c0b703d2337c1268cb90d921af40ba908f072231748de8cf719d6106c55787011506225c0ef805b05b605cc08a80d704b2333439182a921e61a1c44e8d1a84b34234142903e816f05d40b986c90d7a423c1268391022a07a403986ff0e02020405b90cb215a) (ReplayFast.packedGroup 6 0xfa482a510b8fc6003c2424c039806093a884c6cd0c9d441e3058630a1ff034c39750fd86520f9c1ef50fb81c6028a87bc2ab05111cbe601872e99af083c66b50f3888a31f2878c4991f9943be1f182b9101943ae10582e504952fae06e8beaa037011c80d50e78a9e16f2872c6d1086a438e30a802ca1c310b426f84bea1bf19d4646504f8432413a83ec16d20f94376021849d0c42112a86cc5230b6e17ba867c107230d2c460ea8b10a19b084412e4e5d852e0b2a728ce5d1a7e09b472850cba34e060a808c2db01b64042861c051013933de3208cf6a173173c0e750b78b9615da85ac1a9013d429e2a38560a137119c2a143b98dda167a1a7c34f077142662d185eaa12f1a5c32650958b6e063a821c3cb208542460e980d718c9423e1b08c129fa712547e9508d83c215ec0a450878e3a0c2a7e6cfcd093e12847ef508584d618c2840c1df0ca141f6068806aa0cf171c28048c191822292823c19f019602223b0c03901961d822a6c5cb0a9a15da81fcd6f1ae612446b850338dda193a814c4911aad36a624b8da8a04b0dac403501f8e7201aa7e7c2b101153f367e684a31f9d40761b088529fd33fa46a14ff5850a3fd280ac0630d961afc2c7501382c23912807c8270f860d1a804c6cf0d86163a7ffc0d305b21f8c6328739000a01aa7f9c20f10b13fb616f913091831c744604fe9894639f27f2c7f7223640d4890800b029136a62498da89fb315e42f84fd78c1218c27b8cd010f291946172912e8c9b194435f864c9ecb3a8c0b08f009e3712547ca4ecd801e12323b0c19f0ec137b66f68ecd033a37e26f6c19f033237b275fd0db028d3af636a870a9d3b082c67f4d5d885e12fa69cc0bf082d34ae6958d3b1a52066c69c4d2b9a5634b40ce8d5c9a57067c0cc8d2a8c57089c315476181121d840914e8d9c623642625c3b51895300e00a8007180534761f58d1c9c671d4c39d4e318932127c7c94e278e7242f42424de98932125c6e04249a3aa1ce412487e29a1b1bac1d98d0c97e310ac5f84d3782c634da6a7c15b1a9d349e693816d02c2059c7134d279a4e38fc0b28e229a4f05740b58e8c9a4b094c852814e9a47355c0ad8d449a4305847844d1f9a3e3dbc7b586391ee1347e68f8fe30c763f9268fc63d0c823fb2461cd1f11861c7c4564d1f8e2e1c644524d1d8b9206240e44d1b8f760d0268cc16102ce38aa68bc3e70e1534562e4870a9a2704746838d0f99420642686c06500c60c9c1c94d0b8c12193a683c11d1899341639f87f709321214004806c9a0719d433b864897f307545fc4cff85b22162397c72f0ed133f615382a1065e33ee1f483de99f3082c67bc2e70ed1225e2978897102933d602280dd00f133ce17c927e99e302f405d86a099df13cc675c43109a533a616e80cd2241339e04e80a119cb0fac7ff4ce38b4a060a670c1d901fa053a66fc05b03c20ec266ec0df0352027266dc55719b310e43684cd785be094a66ac0550aea11da5e6c1df029d29862e384c717991ca632086670e51270e2928671087213524c3c7a9106d25163cb87b891fb23f44a288dd023a270a4a2c117023e251247ec8fd130e046453048e791ce021446641a5810a0692357c6f10da10d0e22185691046209c3cd87c30c521abc1a14cd38aaa163a668c4cb0a05333e304862e8f9b1f344274c438c6218bc02b8c42999b114c232802c834b06943bf8566867b006c19e4ccb80a20292664cd7f1ea6331e24a8f54998b1ba48324cc38dce4192660cf8d1d5e0d9c7b24cbf8e9a1f442b04cbd8b9e140265dce3f1c62066c6e84cb98f361efa65bc31d068132d670d82af1e8532be30182850cd532b625b85a699571b948334ca98fa23132414c6e5028a04642bf88290ac5329e25b866e994b151c08e873499470d04650c7c3104d32760188c058a22301264dcc9d193639040ce8df48faf1f5c3e34c9d993a3b2264fc5550b813276719819f1bd1326e0cc819b1ba532668508146992f087c11086d0992b1b4411083e299271444217848d21821312648c515085e19042464c8f8c82122a646c4d509b6171c6244c8b8102144c3f14c8985ca078c8904c87819a035c6964c8581c20af40504c8387b20632640c2eb0572084c14f4c7f809201e263ec6030c512fbe5f7848498f703b406f8dda98f33af475f863b1d3931de28584991802122a63ac03109c20222639c5a5097d31860ae8c6098e3014c09c4c6f8176081a636c7770e960222635d20b0a6131a617a80c498cf03d407e8dc498cb016c9424c6181ea06740ec817d234e052262fc0570059317630986ef0da10da616b830506d229f262dc2d7041a0aac1454c578a3218e42434c55a296022a629c10702ad31461ec9050989f038405046258c021892626c5450ac5312e3759064989315542de413d8202063209bc13d003604da23cc2f5082d11be237801f08f1311e07180a0988b01442798c43886211c2620c6bf0c6130fe2a78576987b06240e64c3b8de2163a61cc6f1072110ce36586310c5e015c2198470986f0c9c1ad4c35a0da06423ecc8210fb130ce3058678985f171c26585ba985b17240c485bc985720d44108562985304b42bb4c258c1e18340164c238a9e16ea18bc30f062d30861f4870a983f047c0d14c1d8792456c3be4c1b8f4220da60cc31f0791305e10982a0917f)))) (q (q (ReplayFast.packedGroup 6 0x15a22d8d0f30f9a13a214ac2bf052a0aec46083e90e022f844a485b10b6642bc1e4827f09622e048a688bf10c620848d587bd13be1c644d447bd896209fc8a688bf10c620843de811f0fce1b9c89e90648fcf047c258827f229a22fc43187e70f7a0a5430d916b0d6e219c5528b33196e469487948678e32219c569516b85220cbc8b5461b8872186a8d5c71f0e2e26cc59c811f088a15a28d2c399044a0c5413a4b37966e1c645d149e993d21c5c4ee50afa356469415c86310872270c85784d4a35746ac7eb802905721aa426a51ab8c1218c43178241086240c426a46a98a3a1aa28d4c55d031616f28d3c51d09a9469635686a70a3a1de28d1c3150d594686376864898bb1c041978c5ca3330f5436848c18b92062446042bb85760fa48cc919f87d2463a8ccc4f5233146761f487010b8e462a8ccc315059d22be38f8717115d30863808c208ca71b9c329495f83e607b44af5195824e00b28c9c5db0b4d464626d851d0a0944ae0168133225544be89789aa91c307cc4704bb18bb22ec28bbc01f086219b2614c5cb08d230a2336d1270aed0aee15d866d22ee173c1f8918f8e02462e38591498da62f82336d177057e09fc5c083c90cda2f865f0905f8e361c7438a8b6097c3417c38c871f17c1417e5b7871716bd19b61f487010962252427684f1229219b438c871f1796277c2a3811f0ac6208c3d488bf0cde45342ff862e8cdb2eac2a2918b16c226a45a6866d20bd462e38b89b316ae047c8315149826e080c2ca91490e321c7c8ab8b8513be259c0f68e431c8a12447235149840645245b08b4d22ca151c2b1866d904620743d488310cda462638685a6a2931c5c4d99157125a07bc72485f51c8d29de29f850494a3294438d914894a329dc38f8a50a30b00a400f81388183009406051818aae00b2060c0c109b545f621c84daa0db41b45005177a2fa1a9c35282eb0a3a45da8bfc7d1109d45f629282f722ed45ee21c84310c5d0f1e17583c6a2ef0a9c01584daa2eb041c0c750639fe2418c6265173847218d28b7c6e70c9145ae36987010da233ec3758416a2c31ef41a351598bae17645d25157823e04744715155805a0cdc8a8c5590da144fe2a38c1520c61582801c5db177130ee38a89b297af15640a88c3a94eb047c08e88d0908317f441888408d53149435442bb857629d42e38bd694eb1324263900301360fc40c3913f054e29d41759150a29b453438c871f17b545365b2914b8e2e2d628a2caf30e2e2ba28a1cc1920da0a0289fc02304260c5c16950038b8e06245ebd0030b790afe15f8a738e321c7c5d642bf967e1c5c5a142bb857e29cc2e385bd0d961b0435c86ff0b8e2404263870b0576494c3534bab96961c5c5a34b81a2c62c5e53c871914950f261e4875d8e321d7253ac2a7017e00b21e4c3c916b929ce2e388c18b7a1ae437f8c2090cf0e6c65b47d580ae14122ccc45f0a090f2638b8b6c873f14f422e84ae857f16648a185c70dfe23041cf86d50e160aec15f86ad09d618d21cfc4c722b244fc2e384c909620e7c53984eb04fe05cc5e38901079245848ab853d14ea1f545ed871517b11f56301866f10ce1f5460c8b1b0e2a2c6253acbab13b62f7c5eb8b1717022d7408f844307f239ba539d1610a0a11d42dcc31511150e7e37f85c70b72131c369870b05760e7c37387790d4d0f2651f8a7314ea180c33788670faa0f2418d8321146e0e5c375914a9183171c37f83e90e160a540c583e90b32450c26384c9229a23048a291550059453614a818b07d216648a185c7098e132428288c1228a45340165165823a047c46d48c18da623028a7c3ff22b944be0f78926a01f047c2b4877f03411ad680785688b33453c4809159225e171c37f853d0b321ad438582bb057e459438f87170e362dba8b2c6f904e9458e38f871714a516665e385b90dfe0e7c6698598873f1b4c3858c9705760e7a8b0c01b0319456605d82a7004e06328abc101027544be263914f225e0a9c01180c4a29f450c2e384c709920fa40c5829511864514016914f22ab03bc8a8c23705a5453e282914d80ae0c4c169514389de450a8a5ca7722931c5453c5145852203128a1c2bd0d5944fe17a8c830042031289ec56307321ac41a04c1d863e30740d1489781aa225a394c2d70e51339e3808ce6965f076c59743a983b60ea2442c0ff1109437e29290de962305b45884d0581aa3412191c2db064533a603d8ce8a277036c1854c8980ba322263bc0d518ed432606b90c897fb07845fe4bbb8a322eea184c2e506112136074884ca21b1b3488650f18a5643c27e7c03b1f9d36a624d8da899c707746714cd18b8e3342647c519191d27fe06789fea26f0bbc95148298a8a20a25dac1df17692c1e0678b06907b0b8441e482d81b220b2412c0d71049207e288881e90370b8c40d481980be2062090c1670241203e018880ea227171488950e18a124382823c039208d321e0698c86864b016c19247ff81921ffa888c3292221410e17a904293c701344f150558ce641527fdc2f31ff544d60278244a2630a84897c2f705d61aaa895c4310aed449e0808132a24b190439751238bf207e288ec1890b7a1b3c1f15119817602f4150802b09a9445e32688a8a22b149c17b80c4856b089c15a51138312439a888c3e707b9443e9418003001e2fba886c3df07ca) (q (ReplayFast.packedGroup 6 0x23062a491928cdb10e43174643906a1fac82940c188621362049c7eb106900661e480190126030480c43e18bae2ec2060c0c10dae172c2fa88c109b600ac014801f086e44aa00cc0930a9e17142de911322ee46b45c0809317c2444c2a785c50b7a1b5c380870b07a2131c8d483e10dce342400c84691186439200cc66d0aee00640268a7701890f8604985c522262f842a785bd22c21b5c380870b07a2131c258859322f6289436891710b8a285c8b0914d0dae30842a785970dea19b45c186f90406190c38f871707c22abc496822703de0e747744643a3121c645d58b5b0c862caa8c4cbbd170a2d845ee896708fe195c0f68f26a2f7186c00e866d22e313ac2d9516b8e3246ac5ad45b38b661a92684c69f1a1219328b0c5c50a9e119c31a8b830cd9454e014801f026542ae37786150da141161f1904507bd2ede1978aae8fdf176c5db46438dba180c34191ab08fe195c43187ef0c8541e6218805508e5395e38f89dc9cab183c11786308447095c30a822299cb089c5144b89865e103c1ee4b838b8a153c5b8c057159f014c2bb409381260afa512c6d30e020cbc37586d0943b105c1ee49f7865e0f92433c31505a51f362e790788e8f48dc5e5409397c21b4c04990ab142e17d63808ce4868f2e2438b8b82868b015c23a409381260f2215dc717143a27dc5128547063a1b7c30187470fea1ea441a91890cd1024e04982bb22f6230426d42bba1560aec5c0811f096217d438c8717229a2f84505822716e20d141a3831d0dd62a922fad0ab05762e0404984b10bea14f48a68c3b166e089c56787cd08862cc22fac19709622f8446084db005600a400f82450276047c8a68c3b044e395c72a85f516c2312c4334c3b9876285288ec9fb1436051447842bb81260aec26b83150d5142be37486d09207046448150ab8126406646084d6a01f054c2c74e7984fe22fa729c71911a133663b887f899471c7c59c47cd823e1f3463e4c3b8e3e28a25cac6e91425188e31187bd8f7a213a1e6c26b0d590e7e18c86ac8127024c15f4295863a0cfa049c3cd052a2e541cf8093142d2e6685586ac8b67454c356409387d6171c8d484c7031216cc2de86cb0d9e20341ef863305ea11ac1508093004631a2452c6cd10190e7e3808295079a171c8d48b95032e0e7c36a84c909622e045f083c90e16047c61d8b990e2e22942cd85550dd2312483283d107321b443078609005a2d6c23591ab0c6a218c1129160973330ec5c0811f032e2d84598859b189205cc09b8203173224b261dcb81023e065c38c871f170a166c6248173026e080c61d8966973307bc5cc4c3b83da2e668078e4b092639121cfc45d0a7a14148c6839e972b0f342e38b951732285e50b864b1351285e38c8a1697b304744694bd5863203125ccc70107d606248b54093812646925cac3c9052a0f345c085c70962417c8a68b37159e0f84113811f09622f845b88345063a2abc5c6c71715490f8638083bb07c2252473c9018959f1c6438f8a29044e219e38f87190c06047c43387bf0f361ea463e866908861a045674b718c061efc3d486690d021e6c63e844316e21c5c5138b2a868f284c1a34b718f7e1f043cd87d118fa31342218bab0b2a2cc259bcc4b17c12cd66518d06959f1a9429e8b8491730c6445c4a3183da23ea513c53d0d49283618e839b067d268618e839b044e0cfa4bdc3191b9d1c3602780a4879b0afc61d85b3079a1c3485789e68e1b46bc14a8c3b0b660f34506897b0962268451387191356180c1138445118243cc26a88490056007c2188797048a3d143868668944f26cc50bc71f13bd26864de8719134125ee4bd871912e928364c6871912fd16ce2e483eb22390f361e683c88b6310dc66c43cda35e0f321f0ca310e2e289a1e6cb81023e30ec14a84b122e228348d98717079a1c242d983e107c60fd418d86c30d9a0cbc50b80850b622f6456786df14260d043df87b90f521f148d5836d17aa091c3274a178e2e2e645ca8abb142e180c11386df0f7e1ee4398879b0a8a31f45c684430b2a2dc21e6c295170246cc50684b122e2047c0cb91b10e322cd411391a9052a1c0459b88c112921354015801f086e04ec12285bd1cae0f343888e52a36728342588b81145646c604285b1229928ae59c871f17352836258829518762e048b8811f1432283438485b307c60c6c3618a2b0e3239e638b8a0a945728c451584451cde284e1cc9064941b0a545c084b122e2286408f819723661c645068445142539be8d8834094271c648d482950e02284c460894909aa007c21b8431027616f473c83cd0e2239ba8d9d1a9052a286408f81970e0228c45158949088a285446084d5003e10dc218813b0b7a05cc1e68e6f0846403a50cca190e32281a8b8c71d0e2a45c459c808516ca16c611384450b6145c638a9170a3631ef43e051afa2f646b646084d4a35718143418668a34b04e40e6516b8b7a44f635c870aa15f1c5c4ed4a17a27a1c5c55d90af142d44f650c8ac1215f089c5cec31d06892e565ca8717173930ee14a88c109aa00ac1e3c3c70541230628e830f8a4a1a9214ac3e90e020aec460829517c225242d983e107c60cbc187841693d30db44378cb690a327a438e8c3a8f9b213c42887c30fa21f341a2430f8176030c18784d5059e1f9e00f809e8f9b1ac42b347bd8fa2) (ReplayFast.packedGroup 6 0x2a5c5564125824a0d62542c3f9150947a6019806ca3cf0a948eb8c32a3c73f8c6f48feaa3c3125c2518d90a3bf160c2c38216a2a31bc48a851d78cfe1a6c14f51d3824a00b20dac1b50e150cb6195832d0059288e19891d290ef014443b437586ea1b4250dca291446175450d51d3866600b28acc51f0a853ffe7ff86aca0f741ec05b4fff8a8614843534af180ba3ffa556caf107fe2ab25d3d159174d47460c385c097972e6c25b8bcaa39f2aac3418aa895170fe41fd8a8aa39b0fdc48d51c5925a04745a14ba7974e176c5d4494d929a25642ed894ea37b2574887c5d512ad3e067c0841b084a3c527c0cf81083a3bf2571c05f221d2a7e57183ff153d2a5e1fd83f9152d0e3e375838ea323040c08286d0a1e71bf4385438f86660e3a871c5c90b75405618f831d151d403e8d789490b92134a1d4c20f07513ade2ae85bc9d6b3adc6a984991d6939e60c485c09a2b02ec20b4d0d887644aa334c6030cd1336e13d8c7f04e932861778416992b155c66d843a968b151c2a28b449343471485345618dca46f44d0402380462f8219fc561067d261e80a900e8b5719a44c385aa98fb184c87142578c2a095c3274c3b88aa15da5dbc78f0f192eb6116823b00592c7e20b82fd05f219323fac31d0dbe1fd23dec4450f7a43ca506c9c70a5d249e18c85410d5522566508566909f1b9418e874c8ebb165c5be4643823a190a15dc31d073a2cd2011c023057645321d9cc21124d0aee6258bb71a2a22941e483b3192a1b1c25b875d1702008c2c982bf109e089c15d8c3a909f11148798a0d109d0ece8c883b28ac332e463e43b38eba34545db83eb07660f2415f88a50d8e151c25b8895065e158244ac60317021b1c44a8719168e2a942ed8b1e912b22545b04a0d8fa2429a3aec32907d639e4506875d141a1c641948d15176e0fac1d98bac941b0ca41f58e79176e34545ae832907d6343450651c5a2fe31f273cc12f1cf134360c48d0c9837306c2734bb7976e46462e683eb0e0225225dbd1c507660afc68a871f0e2e0fac5ab8a53125a46446108bb6a38b0ecc68a871f0e2e0fac19491909a2b0fac38091ae9a1b0ca41db8d0c876732541d94b1fa38a2c7a5d6cbcb173615845d648c1896e230244acbcb1452180c5698bbd112a29e2506cd15167d2256113831d0a921b9444a8a0ca37b0c7444a4d15969a15845994c9587d61b4c2aa81890dd2325419b832f065217248de80bb0b26081c68a51c9863a0e7408e8340a38b0c7437287f4a35f173c4a451ab825e0d628c8cb3916ae2db42b08b42929b175c2ec894c9763175c5d843b3985a1b3c2a783b2992b1c0464a9044985b17240c48c2d227f29c42e043b38b9206241f5880d227e1c941d98478a3131eec3b7513f87d6462482250fd803a009c09c4ff9930e19a273cc3b706b1308618e839d194929fe8e491b094ef12dc2734a6d844e0a52321c227068507360c481cc8ac312dc22290a7227e208c0b987a91cf20f8a1e6c5490baa190c53f40bf8d5a09b4257402397c2158453b8c2107d61c041e482bf129217243638547114a12dc01180bf02e63fe441b87a9227e10f48d28ccf22d502fe05f802307d646ac36191c520c902fe0118a77184229b42cd40238792158438083eb129217243638a77114a312c61082bf004646bc05f817303660f32452cb330e322e6a1e6c547096e3fe441a883710421ea45c0901921fa0f342b18609114943f68328e690dce229608e916b12cd02fe8c891ab0d860f34832402387d60ca487e88a5239a06140118025017d1cd62a38734a38b29dc61083eb232246ac318833718e208fc13586ad0d4e311c290854301da071268ac1c90396013409c48ad87d634522b0cc21057e22b453b91c50ac22f828e0c11d0d69158638f871717020f243a38b39096e158459885951756418c08e892ca2e31b842a28cbe879b18bc31884a7079922b661082bf22e21c7c38b8a7707921d1c4568b390ac22294598517187d60ca40c491aaa22302f42f850fda1fa0fac19483e305ea203439283b3082d30c60858156914b0fac19491cd22e222943178c310c61405629184d6986306146184d0d901a0d5a536c3eb0652473461091c1030a40545369111004602fe68680bea22311c4119863294db155c8e740bf805a29b405f84172221473e36a87010dd2405436851cd8256090c1ae51cba0ca1ba42cd51c9906a208485351c58e020fac5f091c38b9225228e0d191208a203400e802b08e218ca23cc3e308f20f7a8c4c01d004e462259ac11d166946f620b905ca377148c26a48a5a356229419a8337199946e621f8b2aa36f089431845618a8e10fc29684b70ac246ce27387a1104546c62a385a8a35b00740158470a35746444068630a35308fc31a51a5973610fc5c251718c1e18348b8519388ba18ba0f4c1e9080940560c281890c1e1834818901522e14646366860f2089462609c81cc94e3148c2f84a6da31245c23e6c0ed0f9929a65348a710baa29b2534c5d90bae29a280ac5ef2029462605f82a0839b0fac0e6517ba2560f7a8bbc5270bd545c61f5912b005a06148225161817a17aa895c335066e00b20e6c1c9238a0732872d1910a05406680c890f074a2a9280cc39b073a2492774c43109a930862e683eb0daa1c043854bb18bb22d12452c62f114a18d253bc6d50be9))) (q (ReplayFast.packedGroup 6 0x349e6938d4f1a6e34ec0af8d4aa62324e438b8934a61f4c3c598871f17094c3e38c8717165536b624c84911b592f5646186a50d322e645ea86ac9887310c23745af89e216bc8ee530d8b2617c2985cdbd09363f72984c25b04f54c1e2a381190ac53fe625b8ff90b4d4c1615782ad1c9d4c0e1db8cc2a6031b0c36686489f9b00c43318df70f221d0a769ceff02c23a8271bcedd0c7a3b4a6f6c49b1f9935ee31e8db69a6706746f84d319bda38da697cd311af634bc1558d329af70ab41578d7a8c131824373864f1fae098483252ff8b06166a884c6c322114bf66e486211ba9361e0cd81f89af315d423a44b3903212cc6714d319a6235e41588d86a5f700ac0148338a5f300b40c5917a9cbb0a5c1f48e5d25ef0b44070809e92170fb411a82ca91e70af48c648cd91e6242c08f88cca5eb16dc2f552f38416093a978c71d12454bbe589926aa5db0b643b452eb962601c2974d0bd0fd14b9e27c91e4a497035492552e5842649f2971c4e1112d4b8691d86a4a5bf150435651bd8d3e1a9a4a6c94d237a259a0f4c2e506d607a412845ab896e16aa96ec6d707e22d8a96dc4370b6a136a4ccc01d13314b6602680a4a5af08e4318523b8a4e48ea96ac55523d52d9e5078b67050a2bb2969c5f703f54b4602c80d305ae1f2a182c30523a948b6022922c988f013c62352c9a3da10c405b4cad8a9232b26f3d2c91bce067476350418562033482052cf820204142de52cd8b9a15da5fac69717e94b2e17b923ca593067c6f34de5833e06646f24f879f0e18f47a852c785ca0942962c63d253944965b48aed07fe2aa2765c519224937de064806e9bd737ac0ce81991bed37ae6f5819f1d9538de71b8dd69c5f38bc6e552c39c6a066c7214e379c8a066c71b4e2f9c5e066c71d4de79be606646f352c19c96377c0cd8e38a57f067c0ce8ecea57b0ffc64d52bb897621da95cc031010d4ade07e8148a56b03f40bf52b3992e0a7a958c5230b6e33aa957c5a323bb148c67550ad8b46063a182d1dd06093a160ea8e848a5342b429452ad885e144424352ab806201b2712c51d1dd1353600d92aa878b0c841e24d3782d234da69ece251a9a34f269bc1e51a4e34dc6a74369841a0aac1b452ab805211ca954c02b00520ce421a52a782b6058c6e8508980fe0b5c15590889ec30b5c1854f418f161d3a798cf310c7a3d043108fac93b3276446f81f513593cc679886211ec126de4dd89b90bae26da952cd0d07b94a860838154a53f011c09c529d9822121c94dc00f2533005442c49a58bb2235e4d281f503e6235a4d2c92303de269294bd29716c224b40f789b2a52f4a5c4ef81ed12cd4a5e0fa81f311c5284621891ba9413146c34a4a079412281c50892958996302268dc11d1a354a3e08f8cb6a5171424298528980ae0912943c3b7047a3102942c3e706b9470e37f91c2a507148c26952058c5e475c275920498833104832528189a216ea93fc7c3050149f602b91f2a1ff0b6487f429185360a44011527981da43e293bc0db0a6148be02c922ea4eb036c18385310f1e1eda938c03301ee0664068817f244201b2937c0e900c22ada936c2f3018949ae288842f090949a607b81d102fd499e0839094917b078445e5265895a03a48ac4efd81c61474277809f003e134a712c16702c2389277dcefd1df615ec74552638c1619ea873c5c521cd4986069806e9b2b416c0d0454b81ea152c2bf4d219d5234846ca41cd8b92073292fc5190416216a92dc67509a93a7e1b283631d3d495e0ae815b1aed486618f8730a1d70c6c398439780ca018c37792190d9a0e5a67ec2f7192e33f2344c20b0d1243aa682c50b1a0944ee16e913aa49b056c9264b6b8ba62daa73cc5c91cf139761f48e5c9f9f03347e74eb78b923ada8fac3e723e9495607f81548493017412450ed80b643b25f9c1d517e53f9602d8fe4a4a70b6c1d890e90645216e320885b19ed49360e991eea497127c01b806c97df05846828499206a2024009800517dd492618a823504f912960b084a4a48f07b43bf5245808e01e2921c3ed046a0d5a920c62f1caa333291fc11f032148f6076919a8eff151c08c85630efe41da91dc2f1254548e60288055038948d617e86a6a4671b043618110a46311ac8d4522d81ba0282915c60d08b218ba913c6350c6218342384c9d819232726a6c16702b63532911c46d23510e4636686bf07214886862873aa43f191c368521d87f22412902c60b1886481290dc51d0a854866377864ea42f153c2a981948463183c118863098e3073c0e5810118e1484e02a813896df149c3504add95ba2dba121c02d030a45ea092c243024935ae14282b29a9f349c6b58d4f1a7d48464a2866aa41f1aa405b52059866441a83fd07f040d480e37f920293e70fec1fc89f2a407288c35752018a3e17c275bc1871d6d1abe2aa86aea3ff0bac178867aa3fb0bac14f43c3850a0f0a8fdccf10d4d47e66788ffea3ef015c31749ff807a27fa8fac32906b147ce218802c994b0c7c65251f18bee39ca8f7c0f502912dae2898b6aa3db49ec05b51eb886e134a8c0c063021646040ab4d0d8d9e1b34686412587de0492592c2fd0d412b7659283f715b930ce3058c330cfe084c8eb4395864e0e541c64aad8b92438c2de84d5030e40c2354c6a909ad08ce07086ac824b08cc1968124952f) (q (ReplayFast.packedGroup 6 0x91e6e78dcd05be091c69480d31d96125417fcdd5054713ac71242478a3a373c6e68681048e018407480491bbe0a8c17f80c4854714643948ddd05462b568158dc68547035c0eb82a28e531474394902b1b8e074456e8dc50b6e135a464c50b24de376a394c2d7041e18f43b4879d0ff601fc54985190e522bac6ed8dd901ae147c6e38ad5091e124c434868f89d637522efc2d90c761a3c33287930ed21e743fd851b05461a4c2ef848b1bad1e4e16c8209002a083c6e682f505420aa418387b12236315c6eb468f8c760b6434788c9041e373417a879304a22c261b08416919318ec16c87690f3a45e43c887b1210e19823c9c79d0f221c5433042a38c760b64575807f00fa00346e68dc511921da41ec82f505521e7415187930cca1a42575c2d900ba21641d88e9d2206082410787731b920aa46e6869120863144828866507aa411256ec1e503a607446e18dc5020e16dc933819507d642e256acfd9191d2a5e6ef8a93952644ec16e80db0c72125c2858a97102a21ac29a87170d252a5e31c84970fca1c743304a938c72125c16e80db0a161ec43d687b722361f7c3c78c5709162eec34992770a6a10a421785d90cca13746ec91bb1bb90c8e6e782dd0a16036c24c8ecb1b96377c54982611ba22acc874830705520c2c1918a971ba52ace3fc8741244a315a54bcecb1b960be46e882110c721dc432e86610c3a0eac5f884151baa47d49444a939b9e377c31c84990a16036c6e4803500de1d043a187710f1e198438d85349523126c6ef4a5982a6041c0ac8dc503ba29362c48ddc94872fa46e24a0799ee375a501c641085614642464229841a0aac1148a7d13fb30d408d43cb87960fc4828409187e202440e749fb86321ab4074827c92170c5448549f39bce32ea4f6d12516420fdc56c49c795aa2d941fb8b1c938b271455383ff15d527161fd83f91521263689283fb07f22a4a4c4c98913ea27f41ff8a14931327cc4fd83f7140525de16791cd125925ce866827c859f0b3c4884903952e2b72476caa507fe2ba2472c0d122d122ce3dd894a8d631ac44598977023a25ca459c117023227b2358c8ed1196047c47246539eca05b40b28e908c8705840a6461f8856315a2d7c04d0275160e26f928a89f7271c29844bb98ca3f941d9c01309090d261cc8e9f19810d0e46f89c5023a2622167d21d120d09563698bd50dfa09546a5930d0e16166c25d91df044a13ec30f86a71e7e1a5c1d9834320ea16242c190650b5e0b3c33982970da20d2462588870c8609bc32946438732190a329c349044a0e6419c92fb003608e423a86b08b5f2f546a59065076e2f5437e86d304aa352c986859b0b12187c3538f3f09761a6c3298c4b23be089434b83b3068641d4832839904de16bc94486430d6304dc358914f0f751ac67258e411c8638ec7228e231a7612841b5863d156516be5ea86fd0da609546a5906509764c34385859b0b12187c353858304de0d0c09b91df044a13ec1d990750af20e6437a861d0c162bdc11f92050da216bc45983bb07b6190c358914f0f76371c7228d3b0ffb126c7e647bba2ae240c4c646b19aee392c7678e0118c23a62329cc4b082d12ee5ea8d4b0c3e1a9c79f84bb01d209da25dcbd50a3e1bf4369825509761c2a321d14f252d13ee07184fb22b1187e37e8bd504aa1b4c385851f01de12ee8ac85c70bdd129638f8ad287674c3415f43438a3e470c2f74255a61a0afc252919116122f5498690650b36190c2c483b7220a0d0c1cc852b0ba60ecc12a44a596122f5498690650b36160c46186fd0da6441c3058af7047e395411c826b0da21a9c9029155079e10c433f4255a29a09542528b810e3e4712252c967023a29e212ac2550ffa210c25d896717ba2e1432b84431c96129471644bb8bfa4c3c94b83f1262509563dd82550ac615a43588443068229621d9cb0917aa4c34832859b0b060edc625910506860e6438485d309761f84932827119ea09bc57b84dd0d4e334428184b121b219d40e282cd0e320eca2d3c5471856169a1d9c665226a0ecc30f8a07044e292230fc5470b4e20d441090a70886187c54d87f514850ece5538b4f07662932321c6970c22194a25dcb0920ca0edc1cc84bb04d60c54883930f0e321c5c50589251496190c5ac44bb96122f5498690650b360edc6259191220a0d0c1cc86fd0da61a9c13b8887044a477c25d83eb229f1c6489ac717124a292c4d48b2b02321ad421e844315ee2d6225dc22507321c2437e914f02e644d41f884bb0e321c5c5528ae9257a26a289ac7090dfa0fcc0e292bb15ee44d28a7c719229d2a3e1fc83fb151d453e38b8aa51496453c57451919612419479f82650d4d3cfe98686fd0d361a5c97f86d30436312c12e4351821a06321a1cc4b161241941a8930d026e0fac37e86d30686015490992a92322182c23a4ce581d249121a1caf7161241949868351026e0fac1f8811307323394029834299cb2bdc5849065261a0d4409b83eb07e2044c1cc8139004e09141a1d30f26263cfc15f914d17021c6467283429e7f104c5ac8b3f14962d845528a0b15d2110c11383ff1e7d4c4e15f914d17021c5c38f8343044e2852584cd4b17a92a161fd8a84960b2b1458283f716852b265848ac907ee2d2a986cbd50a3e4c328ffd1ff1a9f1a6c3534d4b8dd2480269bcc4b1569) (ReplayFast.packedGroup 6 0xa346e4479f80fe1e7a114c51f01d2018406282290622373a114cddf04520c04353422980c2147c07480c505aa1fc46e38ff31bae0bec17b8dcb1b9a17c431e8fed0af216241148dc29fcb3f9424251b7a126335a8ccc4a31bbd46063a190898f1e20b263bc0d501b248123b3c49115291c9e64b82a681a7035c0699204829b1fc46e384251b921c9c3b58767075e1bd42cf84ad091e12ac6eb8ddb1baa4bf4215814d0a1630aa61ac5191bad28ce2bd848a8f6b146c13382691b9e374416e80d7084a1ed466f43059a52374c20f82db01a228cc6e48035060a0aa41558dcd04321adc1508dd70c6e19d46028dd8983b0d9460cc2651ba1300e8df8dce9467374c12f82611b9e374420f8365120d283e31c849b25d6122a502c0d5245d22fe16b921d1b9d1f7e24d80b501520b54032842f0fbe18dc35b825d219a37340138dc905ae00d46e7806f0e7242f4242857902ae370c2bd921d143e37723efc0a9117e1f7c6e748bf893610bc05a84870ff61d0c0548c0f181a0b5c60291d91b9a00bc01a82190d6e3724323864504c237440b28dc319e646048cc489b815203bc93985210a3a375c6f08dd90c72099c69487df84be38ec6e447cf893618f4601477d84be3722349c0eb15b50a3628580350946379c3a1878f0e821dc439c87df217a03541468de10c72315c29a85310cba31dc85d842b1bb213a4291880b1bba1e5c2ec868d0d260b8c45f428d8a1600d42518de70e861e3c06a8527051a377238acdd5085630d22efc267152e373a0a6c21d1ba605346f0847d8c72377a0a6c50b029a372c95e850b0bbe1fc46e38061084a11f440b8a1f1bba377c2fb865b892e352a2efc7f11b8e039c6e7842508fa205c6ef84970bf6352a0a6ce9f04161fc46e380d902c6074c030824f0f3240d423e814d0bbe10942bd82e71b9e37746f080e7143d087610e8ddb0723017c3f88dc703a6058c28580d90722372c1b2841d08fa196c3b590f504b21d9c3c4914f075e0eb40fb840700fa1f2c16d92bc880f068c3be915b18321c54203465b8fe2371c0e9805f029a051c2bd800b1bba1f2c16d82e91b9e3784073889a88fb1fc46e380d902c6074c3aa85fb03f90e461b2820b05ca092c3cc9179206a44840058146843b0d943f88dc702c6074c256821d1b96082c172824b0f3240d40a682898af215ec9008ddc843b0d943f88dc7083a0fd4112813f0732099c6e7828908fa1b3410e839106b627d451982ab044e373455382f3220e0a82144c0d705b60d9420e822502c6074c15482cd051209fc3d887ad0f6643d43e787dd0eaa1c9c1d68405183a07da23ecddf06ca10740b191b708fa2a9c54d865b104a0ebc3ab87b288fb035c1b2841d03a6096c23e8dcd1ff60eec5fc91b50f66209223ec05f05564224502847d141d4af61338dce99b3336433052bb8c7a375a129c3c1030500460ef805b06d63494890916722f200441294d2580160034692528b85aa0bb41778dcb1ba6083c1b58ce184a6429467052779c4a07f2932c1d303aa48966e183851ba5318616b8c60a13f427c037521d81de376c9048dd701d6371c0738d2901de376c06380bd17de15ec906c5790be23772904c50b1bad3d864438de09c4b05845ebc1531b8529f616b82ab10f629f2521c5790af63892357c1e103ba290a0a5c2f9181e3034013810d02961b448a886ed04b9052e0798027027e15e417c8065181e3034322825d06c20ddc3578dd11b9a48240a5876b0eda43a43fd8dd717ae287c67880c7063219c46e78dd91ec249ac6e38c8f18f548266e1816302ca48166e387f11a511abe1bf82f904320f6415386730d5e45440ca51dfa17a436c8ef8361070a0ddc6e18dd102ca05328efc6b71bae18dc548848aa39b143490651c59ba209846e447518cca0a9a114c0610f2a1e648998751206a05340a4836706d6001407e8dd11ba609bc6348dc9018a373417782291b9d231e03088c6a3230eec8b4c1970319455e0ea82db0fc52c4e24d8487162647628a7c07f05c2448289dc4b51b9944d616c82df1b9e48246e651258a4217c285cc519210f232417e8de098bf10d462f507d80ca303c60691d500d637240178211006e00b421a8dd4a08b37441bd8dc29ec320946e98f61084a105c1bb8dd09fe7074c0e88ff2a05744840eb81d303a237747f9cdc31b8a3f6608391469ecb125c6ef4a439486370a79fc4871d3f18f46ef4e9181ca31ec6948c8f006a379a71dc035180938960ab8dc29193145c4648ddc9c4700441254de781aa01ba615cc2b090d352e06d8534997718f43b44c8f8932124469486fb1ba931861558306986b18e46ea92fd0926315c615ccd90cb9200e217881f1006446c62b8493093637543f08d289777148c96d4b1d80ba1d6c42c8175002a13122efc5df1a5210946e78b1d1b8a01f442c820b04da372258ec2ef0f263734575c3d908291e4e03f8ff28bbf01740b687930bbe01fc03e836115ab373442dcc131b891e4e3f188590e72001c83e469180fe02046e68dd90a3a31a22efc25110a6431c001901e848f0124074824707fb123c03c42478092091c06b8ad4848f377c17385190c822bac43586910cca1a4c3d880e900c20c0494e830b07fa374c2ef87931bba216c28f842f18d2091c6ec4aeb8c82146488d9179090e2b7600a8cf68e53036c17384991d95)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b4491c4db09aa171c2de486d80ba199433a83a987523732402c86d100a3772436cc0f181a375c2858ddb10da14446ec486d8a7e270c368858d0be11ece0f88803020e37140ed81511b96017403e814d0f9648240f881071b8a076c03e814d02a2372c02e88030f96008428380c5100a37743d98ddb18f62bec6018dc6900b145c6eb48038042031c63b80c50a42376a0f8c1071b8a076c1fa81511b9604240a680f30042009c6f08803018e31dc0628ddb0a3e14746eb8ddd1bb2190438985a503e221b44028a09103e178e33282e31b9907c663b8ddb0a3e377428e8dd90b4a02ac3bb875902fe178c0cb81f12076371a401cde1020e37140ed81511b96017403e814d186a448488d88030af2375c32092990919200e61a8dd702b205446e58641020e371403e814d03b640721c5cc350f250b8e1538cfb05410546171825b1bae0b8c1c28dd3020e3714085802102a2031c63b80c51bb61474290851f1bb2170c6f08ddd0b4a1c4c23e8bce82a3375c02f81071b8a0b8c1c28dd303b60dec6e881090216303c606838b0da20d8403e814d100637840a88ddb0a160ec412c8923083610746e78dc704be099c6478dc91a5200d4917492383b605340138733080a37341dd867324a105460838dc505c60d841c28dd306f637446eb88031bc2017c0ed815100fa0534010923d0a42371c062841d01d234a40b689291246120c23f90d49007017c0ed807d029a0084013851907621f2c12c90e90eb20c4c6ed8803018a31ec0778dc71b9e432420e8bf905521ccc1dd829f1b99200e6ed851903b6053428e851f1bb237742d2871308161c7c2f143138a32177c694849908fa447a171cdd7181a303c0858109004e09743228de10c6e041c6e2814d05c633cc6948803162607746ee85230a3e37646ed83130645200e28c80f3004e31dc6ed851d0a3e37646ee8ddf085e169424d848710061fcc6e690c51a02338c3a8c4c507761d42589cc0d181e19146798d291bc2146431b807d162533ce6f0851900be01f43f891bf04d2371c6e78dd103a2109406b83b121d2457a171cc0d181e042c084802704ba19146f08021018a0b8c69485df01d2376a171c021018a031c6068c0f02160424013825d0c8a378428c8637020e371403e814d05c62c4e548911e85c7008406281d11b8e31ec15cd2a30645053616a82b905c637840138f3f029a1a5c12e4149a11a48340a4489b917a48340a74757a54e09a469443af9bb631ec0748dc71a52058424d91d8829b0ccc1b082e31bc2375c15c8f3f016202a40798c0f181a0ebc6e782d705b637346e98673070a0e1c1bb91510da2370c6e8810f1b8a1d5c69487f104c6371c6ef92a702991d5e0b28147206a1cfc54891d8875f097c1338dc91a52377c200889b1bb50b8e6eb8f3f016a02a416a80270d020ba416e8dd31b9e0b8c6ec842f06260e141bb8dc31ba2099c6948ddf02ca18e458943139bae097412f8637237e37246948e3b1bbd0b8e1748dd305aa105c15c82e31b9a19dc16e8dcf05d2374c79f80a9181e30341b08333070a0e1c1bb86d11b8637440878dc504be099c6e48d29006a059443841bf806a06fc0a342b99e7e0b5401087571bc20b8c16e8dcd1b9e413c15c8dc90626099c6ef80c51a52226c1d78dda92f733f40a747579e7e0b54079802712f6148429385251bb6375c6ee8dd919e609741b08f650eae370c2bd88bd19fb40dc9354757804e3cfc16a8cf304ba303c606810702160e2c1c28dd319fa1d5a679c97b1bae14946ec842f0a4e37742908ddb1e7e02d40798029003600846078c0d0c6e377c24b84870fe6431467983bb2256338c322810f1b8933ce4bd86370a4a37642938ddd1bae3cfc16a80f3004e0a9c6e682e11ba61064679836117fa370a4bdc2d50042009c06290cf054e373416b897aa19f0b540108f3f0052006c6078c0d2256433c35086458c8a487a867c02907760b54079810b0aba043c2ac8dc309b637146ec86a10c6e375c25985f31bb93cfe16a8021004e372c16c82df1b9e373479f90cf062e0a82867cdcb05be37341728dd3219e0f640148021003644ac79f82e71bc2009c6078c0d0ce645a46ee85f10ab245542c68110a2d3372c16f8dcd05ce378433a8dd90cca0b946e990cf07b237141dd80b501e61694671877b02ea44d6262842f1bad433e6e582e51ba60b7c8688dcc9e7f372c1728dd305aa10541738de10a4a37646eb842f0a4e37740108c8d1bb60b7c6e682e51ba602d407983bb07b23714671877522363d9479f4c8d85ce3784290913486f30b542e98c0f181a433c1bc91871b8a056407981090ab215e42c58dd70da212646468dd924d61fcc86290df90f6338a646d18700520de40ac90cf21be373c6468de105ce09946e54c8d8a4a19c464650df85ba0b5c6f090df1b9929660f18a5906f2374a670c1d723992c46173857b0c823382200cddf075e10023abc2e11b99101e6e38dd103a62ed40a38dd306c234521d6c1df22da016c63b914f1b9a1ce485e800b0026001407e87e305ca0b6c6e58dcf04ce34a48b4825f0d6e09946e48ddf1ba20ebc1b09273075a03ac6e343af851a375a1d6c73f0eae1ce43ee81df02c2107458883af080e0eb28b4c6371002375a3bec0350ef907de1dd8dc522d207da90ec2f1118d4816178919aa37f099c3264ff39bbe) (ReplayFast.packedGroup 6 0x7640a6805b02e6052412d87cb206a375c079802705f609741b0833322ce22f408885791bba15748bb425b9bae054401080270a0e146428b8de11bba0bec12e80c5066604442ae855922c105260b98151100a096c6ed817310da0be444481511b8607646eb80f30042148491e8ddf018a371c1d780e90e7234a486d81610291096e12d817310da0be444481511b86076403e8dd7029a0c4c7b0488982a2200c402486d90da377a43ec1511b8601f40ec80f3029a016c86990c5157e0f040cb8bf30406371a436cdd302e6375c0a88dc30042201417d880310da141c28580c51bb631ec1d780ef01d2371c39c8dcf1a52436c42f816106c20c12436c15102e6201417d88030c6e370c0ec807d1bae016c0a680f30f9640d443688bd1bba149c44d486d82a2370c0ec807d1bae05341b28dd104d2481c6944805a4664c0432486cb02211ece17782f51b9e373406987928ee70dac3a8c8871ba51a560a88dc300422af40778dd324e60dac6e545f38e7e47622f1c3d91b99146e0a686b71b9a01fc9174369a4c2001c125428fa14a335a129c151183a370a0f8c77522f2083c0f5c36b049505466eb815103e2378417d8dcb03d60bdc6e6820f029a3a7c3b441eb82a207c46f082fb1b9601740838dc505fa374c17b8dcd0782083c1788dcf01a607ac061807d029a03cc014879522f244cc8629121051e060c288866504a507c61b4879502a207c46e782ed1b960bac6e6820f140d0da60838dc502a207c46e782ef1ba60bac6e683c105da372c10781eb0186053407980292266431414781830cca199c129c5a309b637620f8cdd703e2372c1298d2900b2041c6e2815105f2374c1798dcd01a607ac05d807d029a03cc28c83b1165e43a40cb8369083e07fc6e3436981a6457a129c1071b8a05440f88dcb05f2374c1798dcd0782374c3f88dc7083e034c1b482631b9107c606981f11bba146c129458d81a6190474e8dc9152e091c6ed425383d601740838dc500fa0534890911b0762424c6eb864119ee214c00a8361091a15e40ac41f1986a034c0f581071b8a01f40a68dd70c8216320f5c151018602ec0838dc5004207740e881db1bba371c6e98a1f0fe244dc17c8de11a52373c6e58dd70e5205e68828dda82a3375c1298dd902f2378401081eb018a031c0f88dd302a2372c02e81071b8a01f4085814d01e600a432085190be6371c0e887cb0762178c4298c1110b21ddc3b98ddd12460d8400a8665091a1a542ed887b030517ce06387f118f60ff66478ecb1a51094e6eb81791bc205446e5864107f905e601081eb018a031c0f88dd302a2372c02e81071b8a01f40858109029a303c60685f30cca1d446ec8253100a1b4433984171b9a0d8410784b50f2a45e48998d0122420a3c0bc8b1284a707c41298dd28ea319c412986d08be700840f580c5018e07c46e981511b9605340148b250c6e375c6ef83fd1bb2135426e853f110e376c1b0850b092e14c4444825087fb00840f580c5018e07c46e981511b96041c6e2814d01e614441fe8ddd0bc607446e387f118f6323c3978d288bc701f42c6c85306c222d21fec05d00fa077442987cb06c21ddc86f42538712105a0f5cdd70b1a376c0a88dcb03d6094c6e6850703e2374c02e81071b8a01f40a680f307fa378429385251bba37640ee87cb07621ddc8498ce310fa12d21fec20f0a0e041c6e2814d003633dc320879d0f261fec0ee83fd1bba10bc2918dd88b1b07ac1298dcd0a0e02f40f88dd302a2372c0838dc5029a12e428f8dd71bc2377432081dd0f2507ae0a88107021631dc4018ddb0a3e14742e181eb1a5203441d4d1051b8d07ae6e28c771bb614746ec851f1bba16946f087f1038a19343f88dc71b96375c32089d303d6256a129c50702a2372c0838dc5029a094c0ee81d11bba371c293851f0fe237846eb8ddb1a521904647872e84a7141c0a88dcb00ba041c6e2807d029a006c3e583b122421d6c3bb9093223605d41298de1075214746eb8ddb0c822b741fec507017a121c40083fc8753041c6e2807d029a141c0a88dcb00ba1f2c3bb875b02ea094c6f09121223602f4079801b004e37641d482a70776338c6ee851f1bae376c320842f2176121c1fec3fd1a510ea66f0850700fa053402e83b10ee6199458a8dd684a7141c07980270a4e14946eb8ddd1bb21694671842f0ea107c60a88dcb00ba041c6e2807d02120534079802707ea076c0f888030f661ddc12985070a4e14943ad8dd71bba37640ba85a519c610bc1e085e30989094e3d9877703e2200c0838dc503b60fd40a88dcb00fa042c084814d004e303c60682530c6e375c2c68dcd05c60ea433286751bba376428b85a5163916360ed814d01e600a410783c10f263fb40c185110f2a168c6ec913309b6199414743a985c619cc36886ed0be1094e01080c50f661ddc0f88803020e37140ed83f502a2372c085810901e600a4013880514120ea46ec886d05c640bc6e685a304a50ea60f88a091bae200c0838dc500fa05340ed81511b960174084810b00420314402875b02ea10bc350805d181e303433284c50b4616343688673075116362c685f2941307c440181071b8a01f40a681db02a2372c02e80290212042c01080c5100a1d6c0ba87b30eee0fd407980271bba28246ec85a519c60f046e682e31627199489a4a099b8a)) (q (ReplayFast.packedGroup 6 0x373c06981511b86016c17c8dd303be1d6c0ba8253224243d406180f30296371c12d8c6510121d5a12dc5790bd5094e0a48dc51bae168c2db881f1bb1052e3f88d29021e0bb417d8de1017606146ee81491b8a375c1008323030e402c6ed410f830a37740a48dc5021e04340a88dc3029a03cc0108027181e30340ff825b04a6378432283330a4e0974062836122ce077c6e9814b22c2062c20a425384b6094c0c28ddd03fe375c0a88dc3057234a45f78dc7057234a46eb80210646097c7f992a284b7094c0c28ddd03fe05246e28dd702a2370c0a6857904b6050c1d78de1051e37640408312875f05446e1825b028605140c28ddd03fe375c02d814d01e60ccc29387cb206a226a12dc253030a37740ff81491b8a043c08681511b8605340798027181e303412d8d290fe2371c0e982b91bc21914199825d06c243b215cc5df1bad096e6eb81511b8615e412981851bba07fc0a680f3004e0ebc12d81d31b8e4a342bc8dd708fa378401082b888fb149c2f843af830a37740a48dc501023764147c52325e9096e02d90ed0eb6130c1b087fb0012097431b880084a706146ee81ff029237146eb81511b86016c0a680211bb62ffc28f8dc7018a074c0748d2902c2094c2bc85eb0b6e376404087e30e720ebc6ef4253830a37740a48dc51bae05446e1814d01e631945718081092a37646ea85b7200d07fe01080c718ee031428f8dda830b05246e2810f021a375c0a88dc3004e303c606857b030a372c12982f904b60d8412e86451bc207fc0698dcf04ca097c1338dd11b92377c694803502ca283a0ffc1491b8a094c12d8361004e06146e582f904ba3034607810f021a19146098dcd00fe378431b81511b8607846eb857b00b60534079802118ca1d6c18987fb1bb628cc40c81ff1bb24a9c93c8dc684b706146e5825305f205446e181e11bae15ec0a48dc5021e04340a680f3004e303c60688bd0eda1fec12d916700fe02040078dcd1bb212341ec86371202097433b83870da1096e6eb880304b5094e0c28dcb1bae00846e98253051e031c63b80d31bb6373c90282ed04b7378423e825a851f374c1478dd701e605446e18253117a1db43fd90f5030a372c0f0857b02923714086805b029a009c8b3914f001e373424682f30c6e0ccc12e8de118721c4c45b428f84a6375c07981511b8622f43b687fb030a372c0f0857b029a09940ff8dcf090a034c007916684a706146e581511b8607846eb857b029a0d8412983651b9e3744069826904c207fc6948dc9006a01bc3a1851b245e1fec31b8ecc83ff09a46ef849b1a5106160c284db1b9e375c0ff8de10c820a3c0a88dc303c215ec0a680f304b634948b34185830a371c26d8dcf1bae07fc6f0864102a2370c0a683671ba212cc06887b2896707842bd81f0830b136c6e78dd703fe3784320828f02a2370c0c284b304b60d841b584111ba50a3e6eb81511b8603cc17582ef1b9a374c1b5828f117906160a48dc5030a136c9488dce83ff136c6e781511b8607846eb857b029237140a680f305e2200c1999167100a0d841b58dc71ba603ac208818503fd0cce0a48dc50052009c03f80811b9a0ccc6ec480589b6373c178880302a2370c0f08dd70af605340798c6502c24a9c3d9c2711a511dce33a92508b1b19040f844db81a612ce0a88dc303c2375c2bd814d07833a7c0f843338a4a19d4153818b09b507c6608929b091905260f883331bc205246e581511b86076403e8dd7029a03cc01082f110060f0406288c701d603bc6948dc71bb6058428590ed06c21dca1e0c3331bc205446e181d900fa375c02d814d0a0e149429385210eb637646ee8ddb0ff610bc2bd8f65090907c60a88dc30292372c1e0836b1ba60d846e781f1082d0f066e781f10292372c6eb81511b8600841e085070a1623240628c7b1a52201c6e343c19b9e034c1998de102a2370c0ec807d1bae053407991670af215ec6ee91250d5907c606983331bc205246e581511b8607646eb814d01e60bf417b8dd31b9a0dac1e081f110fa060c28b85a3232e3772199c1491b9605446e181d91bae05343208519066612cc6e780d3100a0dac3d98dd289670ccc0618dd70292372c32081511b86076407982eb05de37346e9820f25160f041b58b110af2206c6ee8795218a42640c143339bae05246e5864102a2370c0798021066616340638c7704b603146ed836b0a3e14746e98ddd1bb221ec259458d9bae14640a48dcb0c8205446e181d900fa016c0a683b10eb6424c3fd880510da373c2c68cf71a520054003848d028a435a436c1511b8605246e5880506ce37446eb851903b2053403e805b0762424c320826b19f23722402cdd70a3205446e181d9029a01f40a48dcb0c82214a199cdd70a3205246e5864102a2370c0ec807d029a0d84429825b9bae05446e180f30042031c63b80c51bb6147c28e8ddd17fa37620a4cdd702a2370c0798021004e052412d80c718ee034c6ed8dcf05da49cc9028afb04ba14746f08ddd06c237646ef863917f9096e0b9814904b605446e181d900fa375c0a688051bc20ccc17982f905da37346e98dcf10fa0d946e882691bbe34a431c9206866720146f0807d02a2370c0ec814d00b605cc0a4825b0f9640d46eb80f3004e09741b083330626459c45e81111bb615e46ee855d2045201603e81511b86) (q (ReplayFast.packedGroup 6 0x7dc463850704ce372c3f88dc700c207ec6f081490a4e376c6eb8ddd092e18f40eb929c83f7377c03b8dcf03ee231c28382671b9601741368dc90fe2371c31d8cf922f240ac6ef8dcb0c761a0488b41f780ee373c1338dcb1bbe1fc46e382d505e20bbc1758de11ba6373431d81d5071507a6128818c80ef01dc6ed80e901a61fc46e380610022375c0fb81e9043a378429080c505f60bdc17e8dcb1b9a374c03f820f1fda107c0ea8cff0f3245e428885170eaa1ec46ec8ddd03f643dc0cb8dc9212a09bc6e28ad71ba108766eb80771bb6377c10e87e10e29087603b8ddb04c6091c6e541e980ee376c6eb81f701a6377c3f88dc703d207d43f08dd5092610ac10e8de122be40f462b421d8fe2371c0fa81f701d2034c0308521018a0b5417d82f71b96373432c8fec83ef03a46ef80610c7a18e46e58de105f6466a0f4cdd703d2370c03b8ddb01d2018410e81f700fe02044548dcd1bb21474062926d05ee193210ec517045237720fbc7f11b8e07dc6e982db00be034c8ab87ad083107de02f80e901a61fc46e380610d2212e46f082dd0a3210643d787ad1a021f8c0eb81d11bba3714805851f21b2168c6348dd9103e37320f4c0771bb603a40698ddf0fe2371c03081d3043a09bc1348dc91b96082c646863d0ed21e643aa81e91ba61a4485c8cfe83d3074c0698011083e0c240fb81e8843b1fc46e38dd1084a0dd46e9838d04c608746e4438d9ba2374c1b2813f071a241a1bacdd10fe2371c0e980771bb603a406983011bbe018434883751b9609d4646863d06ce091c843885286eb018407486910fe2371c17c926f018a377429087b51bc101de6eb83fd1b9609a43f88dc706ea370c95381d31ba210941318dc901a6377c030849715260e446f08dd3083617dc6ee8a1f00ee247220dc4970a1607f4200cbb71a950dd63f88dc707fa372c6ef801106ea054c1c28dd3104a1edc6eb878f0a16196a1fecddf07fa370c1ba84011bad106606987f11b8e00441858825084a374c8c38dd088030b6428584970c7a352c40a911b22f228f21fec2d901a6377c3f88dc703a6375c285849725890ebe292921c86eb1fc46e380110bee451c6ee43338a161244449431383ae371a182cde10a4e377402f8c770a0e084410c8dc91b9a0b5c3cf86af057307840f1922484a707fc939425187762fe2102c16102da41120ffc0ef1bb6097c2008dc883e3431c85e8cf7002a315a0c3c60b0c6506160aa81530b0a162c1ba417b9a5205460688dc718ee05e20a7c41b22bd053624d8c568297075c645414981de4812010cdc71a52058405580b3016a00840328dcb0292374c44383612145052605580b300ca043e3288dca804300841788afa8043371c6948dcf0292372c0878dd3029a0d846e3841f1a5200840598507181e30342f885ef029615e437885a30aaa319c6e286430eca1dac862825921d2060c39983bb1b9a2174959414d9a5200840b083051bbd043e6e38d290292372c087814ba1b237642888dd6821f141c2f8857900420584055801118ce371408783bb1012106481a837f070e1cfc83e4149900e40941b08750821f02cc28385f1232e15e42d190cb1011008617d82fd1b9640946e940119bae05246e280110a2e14446ee90d91bb100460a88dc3029a03cc01081851bba052c008814f1bc20ccc29380c5021e376c63d8afb01d2371c6e78d2902c24242087c011030a37740ff814b021e372c6eb81511b8605340bd8dc703a60f020bdcdd7021e372c6478021029e37840c28ddd2476373c3f88d291d3e43fa0a7c011030a3774010814f1b9e2bec6ed8dd7021e372c32081ff029605446e1814d03e2074c6e387f107f9053e6eb810f1b9619040c28ddd002207fc0a581511b86053401081f103a6371c3f88bff1a521ca46ed40118296043c6e58dd702a2370c0a6817b029e061c6f086410022374c17782f51b9e373454b8fed1bb61e743fd8c91140637648038dd4829f030c0a5810f1b9606146ee8dd702a2370c07980a718ee034c6ed8dcf0d2a0bc4175814f1bc237343b58641236d061e0a5810f1b9605446e1814d01e60bf417b8dd31b9a077c1b590b282f7052c0878dcb030a37740a48dc502a2370c0a680f30b6e37640408187040a378417e8dd303be05ea102c187029237140c28ddd0b6e37642d1814b021e372c6eb81511b86053432080111926374c33382f51b99061e061814b030a37740a88dc301e6029c63b80d31bb6373c34a82f105d6053c6f08dcd0eca3404129414b821e372c0c28ddd1bae15e40a58c7701a607fc6ed8dcf01861a5417882eb0bd637846e6864119ae3dc4129414b9bae05446e18579021e372c0c28ddd029237140a680210296074c6e387f108fa34a46f0818717fe376c6478eca830f02ec06185eb030e08120a5c10f1b96052c1b082511ba6375c15c810f1b9605246e2814d0f26304c6e642b986c219047b0414b9bae15e4087814b1b9509466eb81511b8615e40878dcb06d6052e0a582511bc20ccc74f814d021e214c6e542518296043c6e58dd7029a190442981851bba05246e280210102376429185b722c203120a5c1851bba05246e280c30296020497a8dd88297043c6e581511b86016c0a6912122f2052c6f082f72275052e6eb814d0c820942087c1851bba043c1798dcd05f6378403f814d05da) (ReplayFast.packedGroup 6 0xdf411487410e8643a43c78531060e1374154820322323fec0e6867723d61b42114c06100ca34a210ec0611a521ce4032415186c2050c6e181df004a031c0308d2900b21f8c89087390f0a43d4102815100ca3752102c1431b86077c01280c700c234a402c80111bb631ec0778dc71b9e217c20f8bf31b8a464447241518286370c0ef80611a5200940638361017200446078c0d02a2373c8808dd106e60df40ff8dc9006a466491741ff8422317a0a8c1510049053e0a18dc31ba6077c01280c700c234a432883610286370c6e981df004a031c0308d2902c2371c63d80eb1b9e375c24c814f00060034587926082f317dc2f2415180c207fc6944143828608146e541439bae05e485e802502a203bc6ed81430af2018469484990a163a7c2454205804a018469481ff02a105e6012815101d6371c0778ddb018e018469480110e72375c24c81791c4a47620bcc02502a203bc6ed80eb1b8e050c2c48ddd0bee05e46e58785018e0184694838506f608149328dd31ba210740fe41798e7200940a880eb1b8e03bc6ed81430af2031c0308d290b12375c6ee84990a16075c8ec81fb02da0b946e883791ba505466eb821d0e72373c0bc8dcb05b2050c2bc8e9f0b1205446ee421d8022054c6e781791b96050c2bc8361149a0b640308d29004a145c0fd81d71b8e31ec64781f106d200245a9879c83f7009406383c082f3373c0a18579004a031c0308d2900b200440a986f1070a0e0c6e982db1bae05e439c907d228e08146ee8dc70a2e0ae463d8c8f242a000c0f841799bae01846948dcf0022054c1c28dd305b6050c2bc8025018e016485e8ddf0936451c6ee85170572442a0a8c517217a009406380611a520164245848d0932003c63d83130fc500960128dd6828700440aa4065806e127c6f3406383a6371a012c01100ca02cc0128a8100c505061b0801102822f5a069c0110af2050c0fd406580ca372c74f80611a52054416c80d30452377a031c02500c6087428885171bb205e46ee421d82a201946e582d901a60f020bcc21d1bb6147c0308d2921f205e424784950d1e150a0bcc15100ca372c16c80611a52034c7658de11bbe0bdc31e8dcd1fda1e7486387fb0e7212240049260804b08746ed815100ca372c16c80611a52034c6e180250c6e091c6f08ddf0452145c6ee8021043a05e2123c15100ca372c6e1821d1bb60b64069851905121632012cdc302a201946e582d900c234a40698059004a378432085190b1a22a442c88530fc6001c0a2901e804b370c10e8ddb02a201946e582d900c234a41808ddf0a4218f424d88a921fe212c4238dd91bba00840128dcd1fda431c39c8bf71baa129c2758542804b4b2c33a80251162222c8dd421d82a201946e582d900c234a406984990a163a7c397414f80b21f8c890922f242a1ce48bc800723b20514125406582a20c040308d2900ca0bec6f0814f1bb6083e1918dd6829f01941798dcd05f637840a880d300c234a46ef814f1b92120463086650cce1ec46ec916d05462fdc6ea414f82a201946ef80611a520be46e982fb1bc2034c1308dd11bae053c24d90e915650196032821d1bb643e46ec8dd7043a376c032820f156e3772107c0611a522a4410e8ddb00ca377c217815101a6018469480c50a42378431c82dd1566053442590e90ee21fec107915f0cc21d0c6e883ab23b10876032815101a6018469480591bbe128c0628507043a375c5498de1060a149c292825d1bba37641b082b90102091c6e1837b070a37449298dd2848f15ec4bd926b000a1fec3a181f0843b377c6eb863700c234a425181511526378429385251bba376485d911b102a20b41038dc6841f29640f08dc282a305446e741f18932379a0a8c1511bbd05ee7128dc682a30184694815102f6372c032825304be37246eb86391bc20524107417ba57605460308d2902f6018c0328dc302a2372c6eb849b043a091c44c836b06ce374c6e8826b1b9200d4037873903e23d82123c17b00c234a46eb849b043a01946e5806302a2370c1b082471b9209ac6e88165112108760308d2902f6375c24d80651b96018c0a89109043a0d84377839304d63724123d2f3006a427a10ec17b1a72018469480651b96375c03181511b8600446e9839705ca077c11486510a1638941d48dda82f70184694817b1b96094c12f8dc9043a375c0308d29006a30146ec851d041f0a346ed417b841e37840308d2905ce05ec6eb85190453126c397421d80c205ea107c0611a5205241788ddb018a31dc28385250a4e375c6ec8ddd217602043fc911b2126301401a8dc904be372c0308d2919121f3c5848dd283ef12742c1407785ba4482030c0771b9e09b46e482671b96377c03081f718ee376c0a48de10c7633e43cc91b5014e02a41388dd101ce1fc46e38011237e083c41988c71b9a0bbc1868dd306c610741268405081637141dd8713032a2d9c6ee85b70cf9083e6eb80771b9e09b46e482671b96377c03081f718ee376c0a48de10c7633e43ce87fb0022147428f8dd91bba324440c857903f705546e141f780ee373c1368dc904ce372c1058ddf0fe2371c030801103ee231c28381fb0162323417382e505be376c6f08dd31b9a0ebc29392bb1bae37646ee8497085e17dc24387f70ff21d64849824f06c2290c2f085a510b507ee6ef80771b9e)))) (q (q (ReplayFast.packedGroup 6 0x841328c67080d01960318361001a372c0a18dc300c234a40058dc702c2000c05a8025018e373c07882dd05ae37846e68dd71bbe1adc3ef86370c8e37645f88d0305fd018e0068dcb0286370c0308d290016371c0b08003004a031c00880631b9e0b5c16d8dcd1ba6375c6ef821909364764010873910fe3712031c0030286370c0128063117e3732031c0631ba600346e581431b860184694800b1b8e058401280c7002208640108dc50efa21c2031c02501de376c0068dcb0286370c0308d290016371c0b08003016a02c4063877d00d61ce41d68ebe80430f646418c51032a1724048400d8006009405d82e505be374c6e6800d15d63712006c1431b8600346e88003004a02e46468ddb00c234a40058dc702c2031c52090350e7e043a006c00305ca374c1738de1110e000c6ef81431b860184694800b1b8e058401280c7001a37248ea8739218e02d41b087cf1bad003600182d904d6373a005c003004a03ac6e782db1ba60b5c6e682dd1bc20b646e580b50162050c6e180611a52375c005873923be15e42bd847d1bb9002e0128c7b00c234a40758dcf1bae126400182d91b96050c6e180c723b23a440b291c48007000c6eb81431b860094030850b0a32145c6ed8c7b1bc200846ee400786524a12001c069000e372c00180611a52050c6e181651ba20ddc01281611b8e03ac63d8887041e3782001c1431b86002c031800b03d61d048748739217a050c6e181e11bba07646e28069000e372c001814f1b9e0044006837f070e375c0328dc9015a373410c8c8318a20f2c16940ad804a031c6304065804a31ec05c80611a5200446078c0d03fe375424f842b090a15e4191847d1bc100360128c7b001607ac3a087710e72460c0a18dc303b2371403480071b96000c0a78dcf017601846948c131b9a00346e48261219a374431b8ddf09461bdc330400d841a29f2005c069000e372c001814f1b9e050c6e18025018e0184694805921ae00bc0028037006a43b46ea8dc906c20732001c1431b86009406380bb00c234a403f807d015a000c0058dcd1b8a01ac1ec873921b622ec0a3400780c234a40038dc90416009406380bb00d2019439c90c704960d84006918302a2373c53e8dcd0ed2050c6e1817b182609240ec8dc4801b001c6e4820b00ca1ce4863824b00d2009406380611a5201640a0800d0fc501960038dc900c234a401a81431b860094063806b00de05846e3919918f5001e0a18dc3004a02e40308d29002206fc0b08dc718f606b439c80651baa001c3ce91790ff6034c03f80811b9a4b946ec40d380c234a401281431b8605846e38c7b018e016489080d31bae12644c781f0800f00940a18dc300c234a40df81611b8e31ec0d68739000e092c0a0814503f6375a003c0611a52001c0f441ad80d2018469481431b8606fc0b08dc7004a031c02c8011181e3034863800d0fc605040ec84b51b8a37346419043035a1c2a006c07f00fa00346e68dc5211e092a0dfc1511b9e01a40a18dc3004a02ec0308d2902f606fc0ec81d31b8a371c63d81eb0e72431c6eb87291bc2221c1b08415096a178a0f5c0250286370c0e98dc718f6031c0308d2923b2323c6eb41bf82a2373c0a18dc3004a031c0308d2900b21f8c89090d715e21ce48bc800723b21da423f8dd682f7050c6e18025018e0184694807f00fa02b46e68dc5211e428a0a8c0690286370c01280c700c234a40758dc703a6428c1b0814f00fe01f456a414f8286370c01280eb1b8e074c0778ddb018e018469480590fc61ce4087d19923b101a60a18dc3004a031c0308d291ba6077c0348dcf01d6371c0b0810f0286370c0308d29004a01a46e780eb1b8e05846e980c704be372401a883f00d6002c39c90db176a3062034c025018e018469480590286370c6e981df02a244848bc90f50fc61e1439c814f1b960dac3288369040a01a40f4414f829e050c6e18dd303be01846948059004a031c0a887e30e7205ec6ea81bf005e00d46e481cd8422009405d80b900c234a4008825d0c6e47cc6ec8dd71096377a0dfc14f0286370c6e981df00c234a402c8025018e05443f187390022435c7128dc7043a31ea0bdc0611a5200dc0bd4151829e374c0a18dc3004a02e40308d29002201fc0408003001600346e68dd902a23724109927d1baa05ec39c90db218e07ac6e582611ba205945da417b804a031c0308d29002201940358c7b02f505460128dd3029e05446e38c7b00c234a400180c71bbe128c39e806e82a30184694807d1b8a02046ec800b0006050c6e181df004a031c0088161083e10848ea81970e721cfc0c690950fba436c3aa83bb1bba202493b85d90811053e0a18dc31ba6077c01280c701720184694801106c2053c6e5815100fe02040058dcd1bb208640e68dd524fa37241148c7b1b8e05840df42298102376403e8dc50016000c1b081431b86087439c90db179a15e46eb88bd051e377210ec0611a5207a601280c7233201ba0e6c1510016000c1b081431b86077c01280c700c234a40e68dcf01de03ac6ed8dc7093e058464c806c839b054403e8dc50102376403f8dcd00160d840a18dc303be00940308d290022073463d8dc702c2107c0a389f10ed6065c12c81e8839b0c041b081431b86009406380bd00c234a46078c0d0a56127c078821d21b6051c0b28dd106e6) (q (ReplayFast.packedGroup 6 0xb34662839903221f043e88385261e10fc16183178e2e2ce2166c5950e321c7c8d28141074a259a161d1b91665025637483f107da0fa42ca859320ca0e6404a82bf17024c3c1618a1702820b268a287190e3e2c6a161c43d0886333c8a6409587da0fc42c9813707d2165437480950e1241941cc8a6111860b0c64f84b10b660c5c29f86a709d613bc3bc82cd18fe0afc5c083c9261e0b2438c8717228a24940d6916b128a0642164c203252e1eec7258e43094234ea161c6e90e120fa41f885df0b2a334c461809514c21554383870505860d4436885e3059218d427c83828bc708c42db87090a0618b42f146479c96495c74c46338c66191649686438e2e2492319c71f0e32259a161c35120ae063204ac5930dd215541f883e90e0e1c1494a84cb06a2063446186d10036182c5278cd1058602540f5867c8c4f110c0a045e3862e178a30fce631dfe056c75042e185ca0b847a643a987522d744ed81ed12c518664698605933e07d44dc45fd8d6e097417d92628bc70dec35345df8b122f1c62445ad938a271a2c6c3f9023515f636186bb0d921b3c393451b8212055a274c18d0b8110260e88408800f173400342ff83a20bfa273c5171465136e24b8dac898701fc96844b58a223572259c50b0ecd06fe37681be891b172c61d448981924aaa240c0311bed11d60cc926888ab17146114219836e0862212c1a7031d108607192e684870fac121441b80362212198c331215510665b98b7d0bb22de220ac0df2169102e029906e8813032c6c3440783b24ada202d0f522f2388c5c843fd855a4ae21d8c05b03be0ec21e5c3eb07e247f21e0c5b7205d0bde17b8675182d0ebe249861e875b3a347cc43ab825a049c63e43a9875207bc0fa89ae87532384495439787420fdc1c5439188ce48ac31786cb0c1e4b346149194871b0fc44a4438b864232aa1c3c2fb04f5069622285450232069217cc2f90d6e0f721c2c11f0ad1068608f81a087072f542d9437f9da636321bec3eb23850dee16982cd07d249421bcc709076e0dde83286c306b10dd697086ac837306e410142ef8aea0bba1b8c0551af10da60a2837086cb07bc0a2824e86873bb474d81611afd0be617c825c864b142c2984323807a11247a08088863703c43659294862717340e781c507d6485a186c3a70cfd0c26255846e860f142c5f7430583a607e217fc16724e1061e08b811d1345034e30580f1030e3344109804f0582034a179c45d0c690bbe02a918508e90b9e00e802702690b7e1a182df0232047c47f42df928e045c53142d1823e1ad2167c2e105ca3baa15ccee71be20abc775428d87ee0ffc59842898c4201c4719844c84b30b9450242538a2631ca126c1f10a16389a125c62f15ee1834872418f8202063a10cc0df0287013404f400797c2001c2c98093977a1c7c5a54007a0be092c2b985cb0b8a1c240498b9317462e6c2a485d5127e07bc6258ac1079a0514829817302ee093c3f58b0114b6211419480070bfa43bc92740938b8a093482f8093028612dc5f085490b2e2e1449c85d51fe220d43f590531a6d050e3ae8bd2812709342bc824b0b8a15ac2e58709091e050c049859f04321d1a127c117073a05bc8c48cb6843312dc2a4824f0baa2f74302847f0dc2094c2d6817302ee2c6c10c8ad3028a160441587d310c219bc13f83e306361d3210cca25252e080c10c8f2084a71b8423f88350fd616040a2825198962b4a127c549195a20d43e487eb108615f45ee852d03de17f2049c57912ba25344b78549195a024c2be41438af2093412585710b96171412789670a5a333c4ae894d12d611040a1424f891e15e42cf8ccf049e2f2c5ed844104a2139c274852b01061a94101869d09ae4a5c5f642518dce202c3cb86690d02419435382650c99093e29681ef246e12dc2ea88411fe1093682f824b0ae2172c2e28bdf17422f445f385970b262e1c4b885ed178214b40f785d50a9217f442287eb0afa2f946678be30406110478e424b93ce21442e589bd0b8a275425b89df0ae2165c2c989bb139e14b42a485d51fe2050c41a84410fd62784667857d13c909265458aa0848f149467742378c3203c2114c03d0196066c636817e843b0a5c1f482d0843310e426c420f8b962522102d10700ae2bda0ffc23710cd07ee9208e55184a33348d441eb8d362a320f4c469216d07261f881c8839b32e431341bf8c2619220d6c119023a26120bdc17b137e045c52e417b823204744c141758a460312010c0211c1e38141558e0a82a305447158ea702d6355a0a8c1511a8a0594735415182be05746c9414f976617645e241479a42051c74b81651ae9051e0b681631ab1050e25b8c1b1959050608f810f9a1e15a2078c4cb0cfd034e04e80bb01c6413415040b9805a3fdc22a92cc816b038c04e40b187d61c0436b8b62815b08e47eb40918a1a078c3f1407789e60302034c0d700ed0196167897707f60ffc489406381ea0dac344406186d60c9485292c6804b143406784e10b4a05fc3bd877702ea1d2c25f8009011100860108f75055e3ce2010c2b1055a3cd2008c0d9161900362c2858b0435002e02891f28007050c6e18003001a372c031800b1ba60b6c1b28c191b9d002e0068dcb0286370c0308d290016371c0b08003004a031c008806504be372401a88bf00d6373439c821921b6) (ReplayFast.packedGroup 6 0x79a404c2d71e99201e09791f4900b4aa4239480384f209d4073807890031ca45ec435d85ce0d7238ac8c30e291ffe46191148ddb230c37646af91861aba1c2c8c30709102e461840a8237230c08d43ab91860eaa1bac8c306e90e4646183908fef230c45c430d91860c320bac8c302e91fbe4618c7c83d7230c0f547eb918643e2005c8c300151f7e4618c5e8fbb230c93e4149918605223ecc8c3110502e646180b88fa7230c61247cf918645523e4c8c325491f06461923a83f7230c0fd42439186090a3ddc8c31a191ede4619202824b230c092432d91860cb23dac8c314451ece4618bac8f5f230c89547ad918645ea3cfc8c319991e7646188328f33230c9514797918631a23c9c8c3226d1e0e4618c0a8efb230c50f477b91862bea3bcc8c3204d031646180c4805b230c016474d91863fda394c11f023223da235c38102a50f3e2a286e10c0232fa1e2cca90e990d1e36c83ef21e50a7638f8b7e82ef0d1c38e871b165503c60bb93070fb20f12069c6d501e21b0406940f19186132c305867f053a4a5407883cf07a611ac22b92f8879f230c265904d0a7e1ca40f5829b0cf903c64619295031630bc26583d9061a19f450f853f011e419a069c8c3115a182c83480d301e211ac14e83cf0dd91dae46186af250200b23b4c3eb18791d9e19b832902650e9e46183a6810f00ec157820d010e262c41e475d918604ac8e9475b9ab605b474c475982ca058c6bb47578856112215bc085056d1d462e28c3e8e8b142c24247418b46134a39ec3f101360b4a39ac12f07de4b3436783588ca7194c6c747338ca6354c397c1631add15f636883db2565136e26d8dbf1fa63f7a17ac2f50af9136e87884db1b690c86190831f146d1ca629c925c8bcb13843ff44bb94d21794537444b89ca00f4248842b06664ba4225400f8976003c7f245b58b6a148c8f547279e12385c0cd8eda8a33146424547159fee15da37bc7f30ea61132377c54916791bb637f86d10d5f15742ad802c870b1b2c1c2450f8a1e14d2348c47f1a61196e23a922100d5196632c81d903a6077c76446598cb207440ed8e8e8cb33a14741406f80de120401980028c4f149492d41f781b607da311c07d10e50d461eb83508587196c161899c8bcb29e42ed8a6a8bbf1fbc5ed45a98bae17545bb458d8dae227a2b3c01908a915560eb81e11d31151e98280028847104c7c543a5a06e101a035c03301a2059c03542cd80fe0b5c890424181a203246fc41e7896a430493541a18d5a140407080ac823709041188ccc815b140486184fc812b0fc482f80ad0342395c82f8095034202b432c83e903ce2c6408d83a512c9046e08d811712c9046e5e4817703221ee43e0915b0f02046c211907683cf1c7c05641a1815a1c7c04a83f107d20fb42c986e9015a196415481a113a22ea4585859516f225641d286270d5e2f0a0d0c5930342266c581811f040604dc48b83a503da38fc1da90150e6906860d089c122ca236c1d285de834305dc0d081e7022e250a0f3c943074a15520d0c1770af2151c08f8623034248fc0f387b90f8220c48ad87810fa230542d4858d183e159c28984e3007a0b342f288390e89188e6259018815b196482f809507e20fa40568ae9169a26a45af86e90b262cfc08f85e38bc64192056c09507e21964056905f0d222d544d38b510b262cf43768b4f0c46165459446238c02047c32b84430c451bb6348809507d20fc482f8b550b262cf43748ae7134e1964357d173087a41941cc81408d232f843488593057d1a4632c905f07e20fa415486911362265c5ca8a750bbd1a4608f906b103a209c41887830d22405c4898c2118962a0a348c17720ee17e48d8465987e20fb432c8691149628c44c246918dda07bc0fa897e8cb31a4404a83ed07e20fa42c986590e3e28fc4c286af14dd19664bf865914751bb638f88f48d5f297c3bf88fa815b2f8437b86af0dde02b438a86ed023e045c39446ed8dda1c9c2c990650bc62cfa393c7270bbe06443e0878120ee07bc394c59312411c9e3768a128e2b02b437786f70d5e0fc438a86ed20ca0e640c881770f721f048ad87810b1a4a5c83b47158dde1abc08f81170b261c4e38f89428def0fa416446af87da0fa43578a3f0e3e28ea357c6ef012a0fb43578a4b0b2623d40f786588d5f0fb437780ad0b261c7c47d924714bd02b62ca86ef0dda02541f683e9015a164c83283990d5e1bdc389871f16151c4e38987150c4e1c7c5bc47158e3e2f0a389c71f17511abe1f683e915ce292459486af0c4e2cf237bc71f14dd1bbe04a83f10dde269c38f89d08ddf417c1f886ef0dee312c4ee46ef87d20fb41f8905f0dde1c7c4cd898513ba406446d8593194a270237bc3ed07e2417c38f86ef9362312c4c8897f11a230842c989a28d5f02b45a74695950a2be2348c3ed14a11a3e0bd89828d134afc70081991bdd19de0668c548ccf401c33c437b84720c5431a86a70462441c356842106f50906120862e8cc31eec45989c9022e299a0d0c177247e416c0d04241984a090431a465b922a0b0e16189b307fe26420bdc17b1282047c47c4659949223d43bf8a468ca3123c03745e38732177e687906a8aab06440f68d94812b02545f04385822231f2166c0cb01150b0e1fc83f7132902561f483ed07e202542c982bf1702285c164811f0b2a))) (q (ReplayFast.packedGroup 6 0xb0c2098595040616a40a3872704da098c7c08349111611345518aab155e2a748e78ff88b53080c1e482c90e220a1494b8ac90efe051474442d385da08ec25e82d30b51185650d82b30f4e20842b482be8bcf2e9c0a785690c0221420d2cbbf13ca28b45cf81a5175d16a65f080a505da08d411690650d7e47fc14f867b0d3221fa1aed30317c10d5e397875885db12f4052835706ba22f417685a88a53245c38b891a85db01d4366827d04f20bb412e85290bcd184e31088c28bcf1b0c2eed0650b3914a68d086a3095d12f605283798b2e2f82169c329108e47d2052c2d301490d1e209820300ca326c12cc8db0e2e238a052c5a106f2029419483dd0e4a02ec4428311045a185417c827a814b02944c28358814b261c116823b103e00a41018575068e4634052809d0a7e054c12c43478ae6080c36c834719ca1c2c20984bd0a52179c2ee819b05850d1e4c3822d0476207c1bc898d068e09b413186ab19e2184c1dc864e931b15d40148203131a096612c88be92a301944a88758931b055c4c5c59317c1261e1ab89858d86260e8328be093033e2c75681631e251856380861507731b9c1dc48bf8826080c146837f26210b4e11a82d324910dfe1bf88bf02da058c6a848bf9d1e05946b6441d883a22fa30cc2030c310b4e1a38cf501ce0b4a1bcc3790b43166c66285a092a322dc32b85ac84b3104c4a8825900c918664db86191e290de637e8be1129215cc1bc497fa3ae19e249ec871125124ee7588f1702c63e3a49ac4ab04f5244689f85bc920f17540a347598eb2365c78581611d5523960a78bcf0baa2efa470c14f17b91cbe47c8907122503c60a78b21175e2b645e780f113c90d7e477871711e10d1e63f8079008e0d7a0ddd1f5004606ec1a3425984b2238439747038e061bfc37e80b7259223923bfca99132a2b34488877f15891c6e49d871b127924ce49989390bae24d226cc987005213624bdcd491b7e34d46b18d2b1b76009607b802492ef16946dd49739e56126479346478c8e059c0b08e2c92d71ab4353853f0a721f624b1c6ff241d25464b18951092a127c7dc4965a14247ba4b1cfaf1b3612647d6495f9a6234ac24a8deb0006257c0cd8e3492bf390c24a8e4492b7495c6ad49519b3a12446cf48ff91fe35fa4a3c15d1d491cbe81f872f02c640a46aa481f865a207a4a2c5cb0a052456502922f01923852489c9130c7618f47cf49139eaa18e47af48f991f2360431c8d84920f1d640b681651d2618f474344ed8d4a13b433c48ff9eaa12647ac43a7874e19ea276c4ed243523e631d8d7a91ef13b48d3475b86923304754836b1eb51d663ac875a91cb141426b46958052007c09a45a995720d7a20cc695083216a45c24887806600c400141fd81a207f226dc88709b523860b288e11d691cbe3978eb491c3127c24a8eb8910b31fc03c813106bd0eb644288e084b30eb44728f1b1b25082e105825925d9185636c861491c3365c7d284991f39185619491f511c2184e36686130c2a207e40f835891cf12dc8d948e59c6212446c7437180aa0dc4014813491c315bc36848bd917a0d7a396c7f70d5908ae396822a91a314943fb444d968a1132464c1ef141520068178018830f29d40c38920825b04b409387d2849b10ac12647298e5220044c048c785da0972171c2e307c9230e461895f225e2d62456c7011159143e06d850e87fb03241fe41798a1a05e242fc0d9118d0c1e06883068ed317243b4451b8c1a217a17ac3d505e912361c0851a85b31544246425985b24102031c03504b1017602e80628f9f1c043e74289806a0a22126c499049900460eb801082f3075c0bc402583ba0092463c1d725a504ae93d900e824b049409548c3935623740fa89d6917f07bc55248bd80aa2ae2423c135020211e2421cfbd1b4612547d9413d9086135409e88468f17494432646ef8d9e154c2a887b306b50e2e1ff838a889b1bbc59d42c5858a313a00bc0170f16113245dc4ad04f5177e18a86a687c30f842ef465b9dae3e246c68f8d1dfe398c2d2865a917314f491448b7931a27b2459c97304f5195632a8950916338bc6f28d331d8522a629e84ae829f053c2eb9002913f33c44934451825e0fbc39a835908c61144196489b825608ec116889a82570fbc3b1835f02560cb244dc3ef0eba0cb41ac48998e2e24b2449c8e712110f7620b832907ce1c9460b83dc86bb0cac1ae4891888a2ce204bc3f1012d222608f8e6e812f1cf41698097244d221e6f68da91b4e12746d84885a3c2364c24d8f9891071c5c558462d8daa18b4436487f818a21f618c92de90f7119c3174873847e08bc016487193b207b40f9896090db15b43684867a3760062430c02d0fa6217e22b862e90bb17545ee485b8d5a216629f8539018917be2f7919715fd214e88880ac90a345fc314484b8d5e170a2efc5df1785211e87385231085211625385769087153c2e2884189d204042e04541817a17ba29dc53b0a82031241fccd5095d103e20780c4907b2bcc6898b42903f04c440f48339d4e05846c946d78a9e1b5a40fc12900591b5e36b86ff170622721c9c0ff0725203640691f51037040409a46958832175c2ed8b74851b1a5454d8695051a2b7a34ac69507ee2a1455a4819992e0a92127c1ed049d1c566a68714853b0a74596480b822207a401641e78b4a) (q (ReplayFast.packedGroup 6 0x28e006816317c24194361835b017e12b40b180a50e120fbc1f6835d034a2f841f38595001a4194361835b201a104c09882250376028c0df82a505ce097c184812f142d0c261018f87127a3bfa173c6a7070e22ca097c4130406326c5e3825f025e0b4c94b412f9bea04bc44942a5814a0fbc1f38413001a058c1f6870906ba06940518be10b2a04c4832900d0d860d6c11281bb0406057c5f48c9b142d06fe1018e7709b2386c78b9297033e394a0ddc2c3083601942d681190aca11140dd8734834b14f444585050632463448c809d003a09e2051c70d13f6028a0b1c00d014a1c245f090650d8215dc8e54135826a366c24d8fac826b12842498d9c826300340528709037d0036052800d02620c245f04131801a0154052835506ba0fbc094857506e104a672a89fb00f209e2006c0a507de0034173869506aa18d4089835d07ce104c1f687090406168413c918d00ea406c40d8135020a06941528be10b2a12b45cc850504ba058c098898900ca16a409441a584f227ec256817783d61a92098c3c50c66080c4c081311e6205dc38b871916b505de94b81a48263080c4618f0d1bea3bbc787863d089504a610182c308360194124882906ee0b241de83bf1daa1074762400d86f20df482f80a506aa27ec1f78203026204a431a835d07ce104c38286d9100601e413e8279001a164c0ab88bf09b62544351837f10861af40bb83a9252e1a0c49e41779e1a12846b6400d882605dc481859f001a0dfc421896d0cae25a21bec0a507de04c41f6835513f60274094835d07ce1c241bc880300f21adc13e8279074e0c34351802b0d32141426d84d3052622fa1b3c04b00f10d6602587e1073e01e2184c59726060fbc1aa82e7095609e20b1d2cf237621020afc61f02be05a40b18e2882bf39040af8e8e85f339d478a8edf02423682149cbe9116a439a0dfc6ef0aed06ee0dd83ff07f62b820ddca8707f22a720b2c4cb185e480442941479ce239cc24c8d40825f3a3c1b38eee814b02940978329100e1c948fa889b248608b408980230746185c0b282930cf212c485f81bf05f20c2435381bb04da051c4a683590e2e255c4a5906312b90d664a185a712b1051e1ab8711028d0c260978329014a226c92180230c2e1b6438081b317c106fe0df916f0b390a4e0c485c90ab613442e042358186105a0d9c557215d0596052812f11360ca492180230c2e47d41d181130e4a08f41168225100e1c043148be10b2a0f748d7906505f20df44a481bb0d8240b40d983e304fe0bdc11a843b087a0c2449a8165060218540a382ec846b10ec21e8309046a179c1f04235828e0b4a0b2c5ed125a2d2c5ab890716c104be052889b025e0a4c0b28235062a242c480827482cb18a432180a5025e0a4c2288927003e00a40158413054a11f45f08a2720ca165405086c30dce055c3b1835902261e9c7c88f7d1c3a3acc33481650862129c7e184e11f8d1e9e11282bf0f4e45343de83c88f4f1e9c1e4868314551e9e5cb8717173d19a611284131f223ed47be8e1d1d660594271866882cb28641568f8504da097c6d28f6902ca0d9c484464388a6403223ec0a5025e18a4149905f08a2240c20d9287144e41942ca85ad0d821b0c35f86e70ec60d6445b8225022611f421e8445079210ec25886430d061cd665183f68527007c014802b074e1cd49218235062a0a4c980825d04e91cd68fe86a68c5302943148be08d7b3f2c7df849b1b4918a683285a10d8646aa23ec5ad083622dc12485650c0218a42a286e1022621248758358886f18ec31c8f62878b24ec7bd8349196a23aa1bbc5ad083622dc12486010a8a1b841e243499c363f142728fb2825f04bc0528be1235e1af4832412f8826029421b8be1250e419436086c30d7e1ba437392430ec60d641bb8225045a044c097897f0b420a94678889b087610f4255856508fa0d24103837e869314a41a4835e88fb11f487143498dd240b44a683491ef20a144b845658b5a106c45b82490a8a1804428856487ef2c6c5b083f715a51cbe360906489b3368c7c7816d1e2d10de052889b08621cd429289c30db21cbc3b18359047a044c26b8437044a00ac21884b10d02166c2ce86e709b219a61a4914d07920afc33487bd10c62e3c4108c4c8c8716b420d8249189a208c3d48669079109261248ac889b31a6c05f825d0d4622ea21bc6d91386029444d872f086e2f8226bc01f005616c437686fd09ad10de21b84310c861ba437e86ff09b11dfe33a82a48e5f1b0c052889b08621cd439785dc849309241ff8a8b15c91cbe052889b08621cd42d087278b2a2f82388c8e511c11a7e98584a31bd236ca33dc6e917c10f7634b869f07b9190e3748c94897b368c7e284991f790b2e97b82ca88372c1454f83f907f62a2213cc27d118e09e21bbc41b02ad0296052863285db1c7c4b342d38e32190a131c0650826080c2f6894d06be3c547bc828507510296176823b046a12f416980a506522032052c2d306ba2f8405282ed097a0ddc11a822d054a104c2ca823b047a08941018113026a1a5453d881b020a227c04e826306fe09b44458349252e3be47478df51de60ab488e4349a29a0f2415f87190e2e1ef459942638b2a080c4c485ad116e1804131834924021ab21a4c26d04be0c445b7835684c7098c187c5bd0b8623dc187892284c7) (ReplayFast.packedGroup 6 0x365a2a0c5a30bd914ee833854089ff41b40c8447d964e1c7c5ba445f850a48440c844338c2245ba1dec6c10406173494685510a9e1b2c2b685970c9e0ef4872886920ca099435643bd8d2e19221dcc88700d90eb64b98d76869f05543db815285f31ebc1f2421184221ab446886a4842308441d68432842310cc57b910700ae10c428e8ceb077a182c37e86d51886153c873845f069e084417c83b90bf90be636a82f90f6e167a1a7c433220e0ef428e8af719d6182c621834f0daa1bf42a790e708be1bac5f0434f88662bdc28e86d50dfa182c8838ceb1886153c1de90e708be425c2a180ef01d20fb41a786f30df222ca1a7c6d508661bf43058af7220e14746758c430a9e0ef4873845f0dd2150c07780e90b8a09ec88386fd069e3af222fc6d1042e04343ee4433a34e0a8c33643bd875a09545f043ad8c1647fc29d43718c5e183430591a7095d0bde02f80810a2244820e7c3712425072e0e781cb02024a7a159c9d910e207bc5ad429b87564b32148c2130a7a0a4422d845f009e13fc17b86a4852314f414d4099842603b4148853d0132116c14dd1930c1644c2148c0ed0566116c14d82910092015c29d84ae856703b42198af7094e03b42198af704260acc1658c81075a1aaa159c43301da084c57b8453087a0ef4112827f18a2414435286990d5a0c041318793038a044c3ae887d081e2e0415f85690d6a208c80c81c70e2e1c7c1598a1481db03b45f0443380461d7a076c0ed05361b4c01185f50162182c57b904904aa1c04219446195a60e6c5b0443388661b4c8e5859b0df206142c740ed81da0a6e109829f1902353c3af40ed88c20034625845b009e014c0248057003e006c3698023053602c42fa8769200a2fd40a991cb04d63ffc20b80ed08fa029405a930f0146151c20f8405880a124c2508d708a8f2e042a38aa7169e30845a045478cae13a65ad84d38e2e2da223ed3110146112c38f889888c31ab4640826b0162472a22dc213001a091222cc22f047e1abc2e1818b0fa502de20980b6859b033416644518a12137c417432589220c92227c0db2206060415484dd24590ece86d90bd0af6145c1d9908c8897259c48783fb124910ee5de8719168d107646b894e880b3c6424d8d6e87f3128c24b8d9c87ef195c01043efa51a21a21f6c0bb158d0f9e7238d7302ba3a520f6c60503de07b459543e180b2017c6c843dd927225bc23f89568727454c09987b507250f1631e8c9c877f3d5428b8f5a877b1184096862e876f39549188860875b3ff4339877f23cd0e9e34f91e2855f0abc7b9439f8ba63adc25d438783da27321c2c24525122b3a17cc6eb0da60be21bec0030a8e0ac472d437787321cca16cd15305b10dd695085c506e9057e2e5815f12890dd62a7891086e30c9c5918c368133173c04c87d486d7173c04c859886b3173c37e83eb227a0d621aec5c91d6e1daa1adccf50a050d662658e7886ab3ef43208f66869702541f942a5854a28ba0d9c6d303650b961b582e4868f003444e40d38dfa034a02ec7230af900fe01f805c867b0364670417b832e05ea172c2e508090a26250828884530744114433b997218aa186d2fb0b610c260ae8e9285f311b422c87b510d90a9602682a485cf151490c412d8d9604b496642cb88ca114c12142c5823e2254947413da2a604f2153c249051a11fc45b42a58596050c05d82a685271f4c3764279923a1c7449b4263809e0b1212fc6cd070908f60778542847741d41ba422d8e6e0e5a10ec7f710b504c61ac8276801b04c45f08c4b001907c66f592c3000506fe68c8d228377000c696815d1bc5069672e804d043902d669e8e3d1ad20574745409da1ca013405a809d09fa02f48be416d894e16ca0b5c03503e105a62a38e4c82cb097c3534163805a1344186414783ea051a0afc0b509f9051e0f68978826b0fdc54788ec82630edc5f0412992021e2a078c1611d610296323895b1a91028e09a8842801b02941f3841307da0fbc384833b06ba0034051843d026204a40a3848f0a7a222c22f844f08b61a945cc8319015a149419685b306b6132c11290cd04da2f842ca9065205a080c0b1863302be13645f482f901e23e1c0b58d4102da39020b1c2c30836019408c8564828f168400681310252028c1ae80a507ce104c1f683ef05b22f8483286e906b2080c173816306220c6448c825f190208b43d981a5028e059445f88d317d2326a0b2c41309ba157c10180f303761afc36186e90ada0b640b4880b02ca40b486c877b20cd0596209816509d619fc22a8263129a1d6c48241658e121a94056869f0a4a25340b285b2837739dc70d87611e2d05a65f488b50526326c4a688df11ba195c7e441478406057c26c8be9116a0a4c64d8619028e13ac32d81bb1cea05a478a41bb8e22195c1f089e0828f051c0b583ac834b0b0c14688b712a209245f4869082d705ac0b48d6c826308f431886cd06b504a609480a507da0fbc0518ccb001a0f9c098833d17c2165410181570956349c0c6834682c70d6c195827882630de4094412f88aa2532094c0a306ba0d64094846f235a08f413c4129814a0d74051835905ce0fb41f78ccb001a0f9c20987090e0a1b6409489991a9a1bbc13c91fd04760d2c3ee87df09d206341868be10dd2055c10188bf1a4e25441318c9b119d04a611e92230251))))) (q (q (q (ReplayFast.packedGroup 6 0xaa42f28f5681bf02ec05e87831c0e01ec0728d7f006203ac7a780ef1eb2077c7ad850d0c82031c7978481122a0ac439d82dd05ae45047af8f4d0bca022c2058f5680ff168c073807f1da2037c703819b033a3bb472c80e501d6040c0298272820705e42d180e700fe3b4406f8e07033a396408181df21ce04ea06fc1df02f21b3c2d1807f0b7a171c38490e70b863b44073819701be3bb40cc8e590206013496c85af069a0ca4196832b09a20a9203fc0e7032e03bc7ac81df1eb614340bc810d06a206347a883db065e078c7a6807f1c0e037407080df1afe3d3c77684c30bee107c3aa85fd03f901fe0bc80e7032e04340c683db1e9a01fc1a88f5105c2077c7ad81e3082235fc0728eed033e0a2c72c441181de3d640ef8f5b0a1a19040188a0481cf039c0ef825281cf039c77680e50852381c0ef8f5b0c863d540b5c16b1ead039e2148e0701de3d640ef8f5b0a1a05e432080c70bee075c0738f5108223a6c10b8f5308d6178441d90f5249a139a235c1df1eb615ec7aa421789ca28344ff40e783be3d6c0778f590bee10a4703846b10be107c7a780e71afe085c7aa446b83be3d6c0778f590c8242243c6442981de3d640ef8f5b0a1a05e406380dd01c2037c6bf8f4f1dda01642fb81d707ae10447a8841f05b6217c3c288390c461784768857925411046084846a87af03bc7ac81df1eb6037c77685f701ba031c74d8343060a1e248b683d68517011c3b3424d83aa074c7a8848d1d35077e0ef911080bb05e436686c30d9e02ec65882a9055a01720efc24d1eaa077c7a980dd1c0e00f40778f5909ca15e425987f31a024504145424d8af2077c7a980ef1eb235fc7aa80370499077e0778f5903be142c7aa405d80ba3d321ebcd7f0c82476a0efc57902f203bc7ac81df0b123d5474d8411085235fc19e8d051dda40d42038ed107ae41fa214c4111eaa05e432080c701ce03947a78eed03a6003c16b8f4d07aa4342208c179082203942848eec882305e405d8d7f02ba396408180550aea04e41948327082104ee0cb800d0275077e7a880bd017612d477687991e9e0b6c2148e0701ca35fc018807b0c82031c2c48e9b03be48ba25acf510af205e432080c703aa12d46bf80e71e9e0b6c2c48f551d36003c284c15b09cf396400681030ab512d6077833d1eb110a60778f5901ba037c6bf8eed067b0cf47aa434f8a123d5a145c0dd1c0e039477690471cb2031c0448429032e066c2d1818f831e3b420bcc17901ce03bc3564179869e381c7aa8d7f02f203bc7ac850b0c820a2a0e7c579096505e61a78d7f1c0e190433484dd02f20d3c70380ef1eb213847ab84e51ea610c42be8ed1142216d405e80bb1eaa073c77687991e9e142c02f85f1196232cc2c385890da23a6c33881d919d23d7a0e7ce071afe03bc7ac850b0c82031c0f281cf059a1e2440a83d91ea612d4297840909ba138476892b11ead12d607785fb1eb110a60639047011212d431443d98a161394298434f81de3d640bc8f5501ba35fc06f8eed22220cf62bc8589060e3a6a166ceed0c3235fa145c0c718d612020bcc17904a703bc7ac8f5b0bee3bb407280eb04f505e67ad8f550cda381c1298eed01ca05ac3218f5682d703946bf803102f203bc7ac850d0c82225c0758f4f01ca35fc03d805f01de3d642868641018e02f465884dd09ca102c4e18f531e9a10c467582d709aa199414587a322661e948b690d319be05ac0ee8e9b00ae3b44083834e85170ab416b805f0516316c1048f2f0fba19a416681dd03c23b440838e9a84a701ec02f80ef1eb2190419e817901de3d642868641042e35fc0738f4f05b60b5c7a88f4d0c8e2054409911b1a0245042148f57085e13849358253097e15ec76885a31d360f64845442981de3d6406380bb0cea102c7e78f2f0426305c3b982a907b2196c046440b89ba139431384311ea5085e0778f590a1a190406381cf102a14d20e7c06703ca19040778f59196232cc88d916d09120d0c0b385fd1cb203fc92a85790de2161425987451ea610a402a85750816073a0bccf5f042e3d3c0738d7f01d63bb402f864101de3d64287882d102a20448b684e71072122434581790686059c2bc861489cf190488d916d0a32139c24485791d36059c30a450f9dda01ec0778f590c820cf210bc07b00be03bc7ac850d0c82031c05e8cb119660b74287833d102a204c4088eed22da45043f180910c4603940b581e11ea23b446bf86431d3600c47ab81070c2e1374272815325423d4c1c492d5042e1f72336c0e101ba09ea0b5cd7f02d63cba334d16d0901196e0cd8ed08c8f19040778f59018e14d2321cd7f006203bc7ac850d0c824b8a314ce590c523d5a320c0ef1eb23d5424b8f5c8c673b447ec8e9a8c57126c7ae4629832e066c7688101212903be07780e904f5187e0eb81d31eb63a6c2c491248c330d0c0b385890c29185e0458089055a065c6418f4c8c2b495472c46058b123a6a2feceed1afe0d0c0b383a31cb1179e4a181f311a916c635791d100590d661ac80228b531ca449889b5022e29522ccc2b31279058e0c581628afb16dc94145698196448a2b2c6cb0d9a04422adc57524250df635684a70c6905a61be81688aaf01fc56543ad875a155c24d84971ae5155e79184a31ae1151e2a3826704da244c79e8f5d24be3eaa2a3cd990c72) (ReplayFast.packedGroup 6 0x3bb4044812501fa3a6a092c1491eaa12ac6bf80d9091e004418385790af63d6c2f985ed0b46074c0cb804300221ddc95a8ed1020206248399213072a01947a84089808600ea01ecf590292123c000803d1ea612ac1008f591afe03547aa8011032e06dc0d38e071da200c424487390e7604548a0808918ea13747ab843119aa04942ad80ef01e63a6c0ec83b302fe4abc7ad403d8292123c0218f55001a142c09b8197036e381c01e84e5011505262d0804382ba3d642af8cb1196615d42b98f5302d6010c26e81491afe14140c78275058e1c2a0c7c15d0aea02fc0b5418d88561fcc88d8753102a05e686e8f2f04da3d3c06d832482930174008814882d705747ac818d09ba05ac2c98178831b05747ac85751ea601742af8011000249146bf8149806e052492541798aea3d4c00884e51c0e33d46bf849f04f1010e02180110b22165c9788954808705747ac80110af205ac2cb871b0aea3d4c7aa850b00be165c2478011000213947038219009a050c0508eed032e06bc0938ed100fa07440bc8d7f00863d7408d826d1e5e188482f896882f3074406c801124961cfc3aa85fb03f105ae7aa85751ea615cc0ae8f59092200440008cb3125e167c2728e07009a050c1c680a082bb0044000815d0aea05ac0bc91591eb611544268cc9126505e60b5859102f2480422a416b8aea057400880010a3a150c42685910b2e0dc47ae8f55031a40148d3909702d60dd474d857b0be23d6a0c6c84d1afe00442af85751ea60574000851d0a863d747aa842b05123cbc1b885730ade32cc015800d22a64b741c24179802217b44a68f5a82bb13742af8cb30aea05740dc858c82bb3d4c4268d7f1dda331c0ae416b92a619544aa415d81a200dc008806d02933d5439d87530ead04ee2d090650d824b32008c011021b3bb4000820682173d54935848b1eae091c489410385e2149456d40fd801a03be07f855a8117033c27d808880bb12747ae4011800200446bf805d1d36056c72c807f008e21347aa8f531eb210ac248850b001a03647ae808d1da203f40818e070336139410b89ff011608a407785f70e9e169c7a7878f03ed040e02e8e9b02b639640088d7f008e000403f8f53109a3d647aa842b0922003406c808d1da203f403e850b03a6016c00b80ef01ba010c43a40ef80ba3a6c0ad8e59002235fc000807f1ea621347ac8f550856124406c8f5d0a1609b479790dd0fda20542fd852e802f3d7400084dd01420aa4021826d190a005c7978f4d088a111c106822a80873d3c13a844f0582202200bc26d190a3cbc7a680430c42083400b40dd80fa3d3c13a844f0a620b6c16b88131ea23d34862821305822284828408d820204cc09c8197035e157c703808b89ca0c8a02ecf5d00ba4a842bc80111afe000482f807f1fb2022c7aa8f53077e3d642498a95095a1fe463f8cdb0ee23cbc0a486211226197a045d2a10af2000403f8fd91eaa3d4c7ad8493011901760088d7f00023b4402e8e59033203dc03f8f530116006c03c848f095a3d647ae8f5501b210ac0758f5b01ba037a075cf5500be142c000905f01ce1df43ff8f51165e3d32073cf551ebe244c66c8c5681bf0004045801b00f23d5402f84ad1eb2142c06c848f021600a4013807f1ea63b4472c80f70332074403e8cb119663d6c2fb82171c0e037c7a88159071228840738f4f04ea113c16b82dd1e9a3d7c160905481cf000400d80791eba003403f8f531cb209b4797862101ce2fac85b82f311f9039e96685dc81bf01f41fa9011165e3d3c7a682eb057a23cc121829e8117000403f8f53228e3d6c04584ad1eb23d540aa80dd891e15e4046c4b322362054416408b9cb2000403f81e518fe33d400681c51eba3cbc8a38f530c42055402085791eaa0efc2158493152a1ca437b407f8956012c401826d19b501760088d7f0002011c07f800d00f22bd494f403b801a04da008c06703ca0b341df8f5502ce39641a180ff01a205542bc800d0ab63d4c664803718022a52000c1790d86017477680011c0e03746bf8011032e00ec0b385fd1cb20c9c02683928077000470380dd1afe077c7ad805d1dda03bc7ac86412302476a008c0011c0e03847a781df1eb6017477680ef1eb217dc28686410802000470383d701c23d3c06e81df1eb6017477681d701de3d642fb8179018e217c0fc841f1ea20e042fe400183be3d6c02e8eed01de3d642fb850d0c82031c03d808b0a5e204c408881722821d5403f885f0112000401d803100223cbc6bf826d1e9e0c0c046407f81be396402e8eed00fe065c0cd818e811703bc7ac84e501163d4a06fc0ef1eb2077c7ad805d1dda17dc2868641018e00e40cf82171ea6022c5068088811701fc0778f59017a13742708ceb1ead01760ef8f5b02f202f405d878301d6381c7a780df1cb2039c3ba808b05520ab402e8f4d1da2077410f829f033a03dc450408b81ce1d2405d80bd0f06381c0728d7f006201fc0778f59018e2e2c2f2808b1ea63d5c26e8cea81cf037c72c80bb017a1e0c70380e51afe077c7ad81790c82446c8b6848902ba3a6c08481550af23d54129926b02d5037e03f81df1eb6109476881dd02f2037c10a80bb017a1e0c703807b01ca35fc01880eb1e9e03bc7ac81df1eb614343208481122a1cec16d82dd05ae45047a88f5f1e9a0bd41ea829f0cea)) (q (ReplayFast.packedGroup 6 0x1ce486d916d01aa0164000908d1eb60a3c0ba8ed105aa01f40ec9120811700f40608e58802f0224703800b1ea600040228079091e3d547ae805f0856142c00b818d0116121c48985250fb2027c7a890db014e3d3c06d82db24ea0aa466e918d1da2065c0ed80dc814f004400081030f823a6c8468f5a813f10ac3f4881102f1005e00080891c0e011403c8f550a16002c7a9842b00be3d74247803d1cb2137404f8415032e3b4403e80f7002e029c0ee80eb1eb502360058f530022042c39c924b011a35fa085c57900163d4c85e84b31ea902362bc80891c0e002c7a9803d1cb200440228cf5091e3d547ae805f085612cc285818d09ba1054768807d01ee057400b8e9b03ba16247ad4089801600f4044808d021600e40cb90208217147425688690a9a1682046c089010635fc0648d7f0af2002c7a9803d1cb200447aa8cc907721ce485e90db152a02cc1df91ef0c090226005803d1cb20234768819d0072042c664803d001639640468ed1033a00e40858d7f1ea601040088089101e1374154814c821712b42cf813b040502360058f53007a396400892a11d3603d41478f5b1eaa0efc846857b0eda1fec54a807b89263d72009d08d0af61db43fd8a94801700f472c80110016381c0098f5500f63d6401c80cf033e06747768ed10df635fc47f83b90e724a8474d83b3051e3d6a03dc51d094e069a005c431007a3964008800100f613cc028809f032e02346bf803302fa123c2538f5901aa01b439d909d001611dc2af8123018303d407b8e9b25423b42005c051000213cc04f91290462002c0608cef0b92042a060c17d091e129c7ac808d00f63d546bf80d5008621ac2858f5d00a20004279809f0a4614947ad8eb71ebe244c32680c1029e1994346410b800213cc8948051013e10c408584d482fb014400084f3013e44a42188cb325ba11c2085c3f1196243ca04cc3f121e50246977806c811700f472c80f501ee3a6c76892a1039e3d5201ccf551eb200f472c80390a1602447a984e50922022a048c08d1eb200f472c8039002235fc5838f5311fe122404487390e86137427081150f1e3d5c00980911eb60a3c8ee8ed10b4611d404c8eec812320b4086407b80f6262c622407b9eaa0144279800123ca44a42188579007a3964008848f0956129c2c88d7f1eb23d7423b803301aa142c118806d0086002c39c881501e642f40e1810b1d36162475b4013886215e4008800100f605f424784ab094e3d546bf83e11eb23d7406a84890a16010c39c8815217a121424580131226070c2928e9b0b123d6c0488ada82fb05f47ac851d034f13ac03388691dd905f60be81a71afd05f62bc84311eaa05f40678011007a396401c806d0e861e3c2858739217a121400981c31d3616247ad805f00f600040f18525018a02463ec82d501223d420f1cf550a1615e4008803d1cb200e4067806d0e7242f424581df92263d720e1c0111a0a40d42858407211a3b447ad92930af9069e000836682fb14ac000807f11fd026601e8e59033a03dc39c873b022a450404c817e829b00f472c8ed1033a35fc019805901ee01f40088f53160e3d647aa8cc90856203c2448f5d0e721cec85e81150e4245040a6820901323d7c0bf817d13861a8c2d183bb05061aa48ff829f1e99026601e8e59033a00040ee81db1eb63d4429187970f2602620c7c1d3007a39640cf8011000249343b290f522821e2482384dd09c63d4c25491590ad23d6a0a1c4ef034e381c3a4874b228201ec06590f50eaa063c0a18ed0831f032c01e8e59033e00440e889f90811050e01e8e59028616dc81185790b12493474d41439eaa017c0008f5b077e075c0a190d280cf14740008067038635fa033c1df1eaa147401e8e5900220004033806b0e721cfc85e8755031e065c0cf8e07013e3bf421090fb003e16dc7a98cc909aa3d6c1df842b0766121474d8579178e314c3f5829707d22e220c7c00103c63d4c7ae83af1ebe187c0c787ea83c7147400084a70a8501ae01e806b1cb1077e01e8e5900223b4407b819903a2077c6bf803301a2078c3c4878722da4314036817f02d633220f1c1df1afe034401e8e591da207440cc801113dd077e28e8001038712b42a141a7807a396426e84ef0337411c703418f80220bc417e8f4f02923d420b5c5a3200d052606b8c2682870b543f541258af215ec9508e9a820b492c905845081ff1374279834f0a5d02667a683fd1e9d0236000807e811312240648afc807b3d7401e80ff1c0e02240cb808d1ea6052424780111eaa10ac4268d7f0912203c39c82a9217a315c7af86a31e9e0ac41568f2f01323d3207fc089007a278c6588cb313d503f63f180e785aa0312046c03d094e0522034c0d9002221e440a4047800201a416d8f5f0efa3d42021cd7f002221e201ecf590292123c0218011000200f477680d901fa3d4c0928d7f008e3d547ae800d085604dc94f808d032e041407f8ed11d36050c7ad815d0af2167437a80e70bda1df46168f51071e01920aec3a50965050e06c85f707661e14182412581fa3bb409280111ea6492c3a1878f01b20524247800102ba381c0a185fb09ba14da0aec01124961d0c3c780d9091e0f647aa4125802203f47a9924b0e7e1d5477680d9008632cc0cb8b071c0e07040d781c31da207440fc85f71eb60cf44a4859c81fb) (q (ReplayFast.packedGroup 6 0x7e40058788802f010c005c017002600e47038f55001633d447f400b80163d5c217916d2236004c7ac80d9007a39640088745008e47a46bf40438026003c7ac85f701b2002c7ab88150a6500b600b8013001e3d642fb800b1eae144c0eb803d1cb2004421684df00ba003402080d90a5e205440b87ed0eaa11240fc811f14ad005e7aa848f005a005c7a9402d80163d5c217800f00263d642fb80d90a26004426f81050a5e35fc40a804722361d1200bc48f002600e4703800f1eb217dc06c81d70022000425580430f12205400b81f8802700b47a9800b1eae00f472c80131c0e138c823914100b23d52009c02d1eaa004c2138cc88027004c01e8e59005a3d4c020800f03ae002c7ab8011008a0bdc88d916d00da49ac0238d7e80b3004c0058f57001e144c0eb808100be434c022c0cb01a2381c2138d7e802701146bf80131eaa011e2bc800f0ba600f4092857b011901160168f53198e00b47a9800f1eaa004401e8e59008202a4036873900163d5c2898bf107663a6c0228f4f0d46077a009c0a9007a39640168f530082002c7ab8011002635fc7aa8cc90121004e0098e9b008a3d3c0168f5300163d5c01e8e590d463d7c7aa84271c0e138c7ae9047180e0eba022c00105b60b747a884b91ebd004e05782d500163d5c0168f53085a00f472c8041001e144c0eb8081002203d4926872b0eca34040238d7f031e381c00980451e9e0b5c7a68275058203b48c64045808a08240058f5704da3cbc1068f4d057a321415084dd0cca1302009c03d1cb203d40058f570a26004424780131ea9011e81a873f00d500b601687e11afe3d7424d8f54805b00b4023800b1eae003c28981d7007a3964008800100b200cc068806d0e721cfc85e87db02961d5416a81f9018a14847af8f55085e49ac95685d50d0a1312023c7e11afd00b601e8e59032e067c2108e06802f065c07f91e4801f003c7aa801700f63d4a00bc001001e3d5403f862b1afd003e7ad800f007a3964008800100ce01a46bf803301a201b439d9141002e147c2a184dd09f2066a00bc011007a39647ad80691afe00cc068806d0e861e3c39c916d00ce3d547ac80391c0e014400b8e9b03a6011a00bcf5b00ce00e470380511eb2003c00b847d1eaa002c7ab8511085e004401e8e5900d235fc01980d100da1ce485e84870dc21d0c3c7916d00be02040008cb11966011c0e8824d03aa3b447a8810718a61df41c48f5f086a18fc01682090e4203e407d88810a95011e0058f570a22017c04080010fc60b5402380c51e9e149c7af85571e9a027c2984039807a39640cf803880d3000403f806780163d5c7aa842f0a223d4c03484870112019c06880d71e9e1a8c2a340678112147c0058f571eaa1444217800f002e3d4c033805f0102000403e80e721a502260058f571eaa1444217800f002e3d4c03388131eb203642c1407d83a2074c3194069802e003c0058f571eaa10bc28887f300cf34040058f570002019c7ac851f0a8613742a084be80cf34042a090e0802f3d540058f57007a019c72c400f9eaa002c7ab803d1cb2123c00b800f00cf15e42c4926b01b63a6a00bc48f00163d5c7aa842f0a22017c01e8e590022000425384ab1eb235fc7ae80d9006601b40218739217a121c489877d1ea207548a787ff1e99003e0058f571eaa144402f8081002200047a9800f0a3e12b46bf8f5d01a22fc48e389130e72187c07e400f9ea6002c7ab8f5909be03647aa8f5d064a2054409911b1a020ccc87089130b4645da005c00b1c0e005c776803d1cb2067c01c814300cd002e7aa80171dda003c76881d100fa022403484ef1eb213740058f530002039c248850b00be03640c0400f80d213d46588cb3036a0224000808b018a0b542db806909de3d640058f530922142c00b8eed01b200449338e9b03a6096c007408b80d213bc7ac800b1ea6124428580171dda036426e803d1cb200447ad80a703ae17dc0fc852f03322054768911b024a12ca044c06909de3d640058f530922142c00b8eed01b2137401e8e590022148c2638f5b014e075c2fb81f90a5e065c0cc88111da20ecc8ba8e9a80d3005c776800b1ea600440448f5901b2022c2918068811702247ac80171dda002c7a9803d1cb2030404585790b123d5474d850b09222a5406dd0372499022e7aa808b1afe48b45f580c1002e00f414781c90b9217aa045c0891eb2142c0058f530856017c04580c10ba6005c77680d9007a396402084b10022492c5f88739217a045425986e1051e3b4403e80f703a20664090817f08061c847f78549063e181c83040c1802e3bb40448f5901b2002c7a9801100d33d6c0eb85f7014e07e40cb8beb1afe127c034882c814f3d543c2810b011600440058f530f1245b49258d7f22363d6c00b8eed007a12cc09283b3011b037c74d408b801601747a94089802e019c7764017807a39640058f53008200046588cb30112381c00b851d09de21a47aa848f095a3d740468f5f01160eba046c4ef0a3a07ac0de87e709a9022e6bf801125d5005e7ac8f550022002c7a980171afe492c3a1878f22da035402c808d0112381c0458e9b02aa4a8400d8ed100fa029c0ee8a711eb5029e285800b1ea6000489082d5018a14947af855705ba3d341928f4f013f1374642408b8a160234045801100163d4c00b8d7f2496) (ReplayFast.packedGroup 6 0x2db455583ff15dd051e5f486f50c3a44e4432824b0e120f8c25c8147051a257c1614147814605ec64d89b6815f2bdc30480ae82131ab42538e550d4e024400886f920f604243059107040a30cc0a981470b35054e37c86d50f9e00a40d981852011042635691050211004613d801104f9042635684a70d4e148408483ed0d41042635684a708ce166c37484f71292024443b8c4b001a1a9c36a818107462fa40a98119038a04244b586d1221a0d2a0c0c6ad094e119c2cd86e908ae163c365855910e618c2029c0531bf249ac6fd417d8cc61f943d88fcd02fa359c6b48c87081905f63d881d5104a032c6c582f71b11041620c810482f738646d08fcd1f9105e608e845e82d31c7c5d882bf15e6344c5a541658dc20b9a0b1c08f162e0c7c00b810f22e2253a0aec21108a901162f892010089024611c86310d8a02420a7c9290e3e25820a6c18b1095052e274871f0e322f720a4cb490e3e2ee209dc43706a902562ca83152346025492c8ffe814f09a405340d383aa0b6c06987550275043e00b8b17011e047408740e184c60384894863480d703f405283ad0946125c0358d42828f11b491587af0c590416101847d262207b46ba8f2d1f9a014a020c1050081050e08283b080c70414031403f820a00fa09ec105191104ee08287ca802b18f432e8c2b10aa00548638cba826302f48588702824b2d944488b42824708d42f841218e8e1c5c36340f78d1e05ec02380f713960aec46c40f792822b0c4df80f7174904662c28c30822f0ab41588f32822b162c0ac410d9f5218f47cd409d827a04da044c4670c6a18bc57b83910a36022404e410b8e3e2c5a083c11d002d041645788a70e322312081c059073a458c02e40b78e0202da012c9f31c7e3c1c7848df31d8e009478240ff8e2e4a5a07ec1bf07cd03ee2d282fe81f32c5c140808e81ef0d9415d801681e30cec53640ed807213fc2944047919a011c4c9811d12f903ae38b8ad081ab035446588e903e623ba06ac147119225d2067c0eb01aa033c69640eb9ae603246fe40e780a63bec1568ef51dee15ec74440df8bce248206ec3770ca5036e18e89e881b31f44427408d880a0232045c08b10cd034e0ea8148819b2cdc80c40c183b24ad205fc35d155902be8fc86a6815b220c55a409186f608e496e8090815315c42374097812e0bca053c6e71a1501061138603063e0a141409143067e1efc3dc8041038e1ea48ad82b51ad619ac3378a01019a067427182e90a2a076c896409f863e089c14087bf0f721ea48ad8caf0e1e0f0a047c08f15d1025e22e853d017d02461bd831506fa025a047c719163502367938f1f092a35da045c00b100102262a785bd0ea22e0c893407f8d2e10ca03ec7e118fe18d203dc6350c5e1834439401198960042036cd7100d7056c6aa406982ce0c22029cdff00a637e202bc24101a203246ff80538af6378a027c7131241012648f8719127d00be8fb86308057104c23e8249008500760018e6d1ca239a41e28e66801746741ac800b0dfe171c03d919d005e132c00e80d308b60a440158b8300fd00be03e80691776002c8ce86ff0b8e01ec017802b0782131c040806b047601b41a38053009e015c02488a9261e257c50b4085881e27da040c213078d01a603e919d005e002c37f85c700f600ac0d0853900d21b5c33d85f080ff01a41a284fc80fb002c8ce86ff0b8e01ec017802b0032159c0d080698a7a0d1489c8502805f4674005822f078e08fc357851b001608fc3d783b7031630241f284c70fee48d410e400b80161b5406986310c6a48c436586cd0d7e183c149818b1812131c151872c801701a4005801d8b8e132c18d82370cfe19f40b186cb0d3607ac42c85bb011e14ea005c00b233a008c2e3801d06320c4442c80ac803b467401185c70016222c35386ad10b20bec13b918d0262140a005c0690dfe171c03d84c7099200642db806d005e007419a822305f2002c3fb86a680db006436183e50fee01b400586a6805f171c03486ff00f600642db806b098e00bc036c21d0fee46f2035c7070d760f8a017c61b0dfe171c03d8019177613242638069233a137445686d10f5e00bc11d85b30a7a13bc2758be12402164c10e87f7026e0b5403582df0b5223f41fb86b080d7000c0b486771cc238f472786131cbd01a62e38069099601b4035407b8db2345a036c6ff07a616dc38586d9003101ae8ce80690996171c264806b17760f1c110904f098e01b42d99033122101b68ce806909960f1c14c885880d71bfc18780190d72345a034c5c70dfe01a438583d300d601b4833406b8b8e467403488ad0dfe1c2c1e9806b015a01b629c85c70b7e1bfc143406b81c214fc35640698b8e1ae42dd806900d6419a034c6b90b8e16ec034806b8a7214fc3ce87ff0d4d01a635c8e79233a171c11980ac80cf021415b81a30f021eaa02fca7b186242da02ecb372032003402c88fb0742292a02ccb3700b240640068a3680b31c7c026cb370e2e2aba023c119022e28d2022c0bd0ef1010e25e83f91f72126c6cf403d809a04040d78132807323d438f88fa805700ac00f8244805b368c0788f16802f29cc59f4013872e1f5c7fa4011a19a0bec0b2400f9f0e3e3a000c0010219002e2938b2480030044000800f03ae004c7ac803901b217dc703802d1ea6005c26e91e5032e)))) (q (q (ReplayFast.packedGroup 6 0x18d40778265004a003c43b80770b66141c00e803f1e1e3b740218e711b3a03ec7db403f80ca0a3409a8061075a17dc0b38db0803b3dac6d98fdd1e8e3b8c7dd83a703b6018a00ad28d15b5003e00880030b2a164c8e590850d9a024472a826b220e0f1c62586e90d9618342c78be90622105c1f2830f001a18d407786c5004a34c40e2800f05863eea007c417136e0f941a582c31292010c27b85d08007004462583111caa024437a861d0c1209740018015091e025c070803f0c6218d425584a70d4a00744e18b6b001e08d4946815900923f7c7de8db51eda15540318f488093198c3f28815009235c44168db08093198c3c887431f9a09045bd8e02807f00440488015012e03842478003001a1bd430e826b04da419435f862f094e007401f894d020636447ce8fcd1c2500fe00a801104d6419435f862f03f6114c360826d047e089404b85971caa00341808091017e080c1088048802b003404886d5002a1bfc01f800b20d20edc75b83f2807f00540ae859a804b09b41388c40802b312c0088ca1002900761d38fe31b663f3470f4015803a312c30480031caa0044188825d063202442cd922300f20094351803f02b21b5400a894d00ca112c6d98ebb1e4a3dac67380b111ae015c8404015805e1c441ab8c7904d618d42ba80a5002a01a4809402f9b663aec0b08f24804b004418c859b244601e46258003005e09ac31a857502b20094988847d015a10640a28eba805f312c00883190b36488c03c90650d7e18bc2ba81591a4e0094988401d805e004418c801d04d6419435f862f00a605da030cfe91cf5014e3518666805f004418c8609003a09ac83286bf005d00fe7df8fbb02761c42017d28d0b3616cc43d8542803b18248838635251a166c84d85b280070044532800318963284008400fa20e05b431a40039caa00441888c4b0c12097418c800d01221bd430e800f073209ac8428271220e18d436585ff0c1a0f1c21e801d091e0bcc2cb84a708ca028410886a50b66141c818800321c6053404e802f007e058c0a5403f989618240ac85b30a0e165c247800d0dea187401f803904b214a40a082be807f03f405285f70cc6033c0dd87e51f9a35b409e8d6480070564340848f087a00342ff86f50c3a000c886802f129a12ec0b4810e805f05ec124813500ca1c5c38f883d14a5000e179848f087a003437a861d02e6040400182cb005e05ec20d81350e2e29fc3a3402f929a1c4407e80a5021e18f433185f70ee2033c7438eef059e050a001c6f5005e198c42b88550fca450485e88150006253438880fd0c7a20b47788d6500a60ae42f240038dea05ec01f80031f9a351a01fc00d0cc203dc455804707f616ac15f8a75148900be052894d04b23a04796819f1c4100760488e550022003c1359107078e4214366863504e20c44625860904ba0c6437a861d0b36488c2ba84670142084422a801d054e02c41f28c53020a0094351802f1a3e052423d80611e963b04740803f1edd018624d8014805f253438880a5093623e2012c3a700d6253200ac8f90e22351c6c18d7500c23562007ce5520ca1afc3178015001e009200ec02f00861a8c35e813b0e220072017c41902f500963cf859a802b004483286bf0c6209b4317802f1896182418c80910dea18742cb857510f602841088455002a00940ac8d26804b112c38b83dc802b0054988894d003b368424d8fc8802b003408184d91b1a1ff4708400fa0ca1afc317843d002218c41368225005e1b0c3608e550622312c304825d0632003418080910dea18742cd848f012e129c05082110d4a012400a82cb003a05ec4a687110206003a00ec13700ce4a84037825902060004012801d0566059c086863d12f501be45889f306c60162033c1111a4e05cc027894d0eb629fc48640158022419435f863104da39541888c4b0c12097400680910dea18748fe8c330d420564283806700ca040c3ac800105c20052033c37f129a05ea024d0e30b86053409b8173178e349c01c804f0092096408f806706bd00463568011095a03a403e401180220844008806f0d5a13ac03d80af0b3501ee72a800d0122488c3a685cb011242da037c6ad1116129c1b840119caa312c30480110732003435686a70a42024437a861d021218d43178af72352089436585ff0c1a4414096848f1116165c2ca8c4700de008c05f8b2500f60afc0408113038a05cc05a817b073e04744a640b58492019409a87170e8e0f3408e8a3881030034040871f162e03e4047814b0f72059421d4081889a158c41382c924fe2e02037c12d0b2e0afc62586090022042457b8635044a1a9c3569105025a123c2cb85950122222c6238521164a01ec0ac86a105aa18bc365800d026e1b34088806f01021bd430e80b5014a05f400181bb01fe06b205ac00d0b2e04dc2ca8c4b00ca112c22c80ff0e2e25343308e4880df05cc006813707321bd430e817b057e01bc01c915d129a062c294406f816a029464386630fca1e443d88743061601bc38f8d4122ca2c5a096c609021246a457b862f0d4e0244057859b19e204b40af8ffe815f1a9c3568c4b0c12004457b91050c5e183436685ff0d96024431a8081001a1be41cc86810b26163c5f4830f015e14fc0a38023097205e4051930e82f30194146841b026a262404681f502a60b240bc8b8082a7) (q (ReplayFast.packedGroup 6 0x43600681030fe2041c0318e6b03b6166c2ba8f951f4a05e47cc410797c233145f08c4b02b103fe05e80c30a3e075a07dc71f0025017e2e6898b019e050c07b8a7102c5004e5f08b6100062f6c02f80e117ba330c03f8c4b001a0e645ef8ad3162e259c301831d01fe262c5de8145049e277c058808f002603ec5148549038503fe00b8011020d017e5f0800317b603fc0868b9b087a07944c58bbd001a2c5c5b0896718962b4c02f814518c6093c10789df07d604d42098eb081ff2f840f2800d162e09445f0896713162ef407f800317b62d841b080f1028a28a412789df25ba02c409a841302b231620f2cbe100062f6c00b8011001a2c5c07f8c4b15a60c744b38107802e041c58b41e383e234c40bc81df8d124b020bac1750a8204ec0a183df0d9e058a083c1071cdd077618f831d153106be04281dd031a06ba0eecdb31b5e16946af41db998a2f82083c107162d0766064865083af1fac0d041d3931629ec6188576835f06bc6b040b9817206040bd8daa817336f40bb8fd080b302e43f780590c9d07460cd8f9d03023e620e7c3e907d603520e3c1c7221e259a0e3c5db038d07266618be0838f175c4a741c580062f820e1c11725b905d68388174837b15047d141a1819e06820ddc5cf231506d62a286dd0e61028605090a6836706244a38e66835b06cc0d641498292176c42e419b833605f40c68d928337066c6cb41b38366363c0c48f928367063c0c28d90835f36e42d28dbc835b3e546c9818b1f31069e292874080a301447d0419f9cfe3a042d28e388297046409040eb9cda03ac7328e6702fa063469f8e6b01d20d9a075c1791ccd027600883ce810b37044bb8d6280e701cc7918f2b02fa35ca039c073031206346bb40739ae20604793406d8302063403640639d4e056c78340519f46169476c404397c2000c5f08c4b008601442b685cd0296018c3f783ab108a018404e406397c2010c028814b0dce1924006819f0b2e018423940579a5e05f407540559b4205f47dd4043894e2f840a5859300fe15b4151804324020682021c14b008642b40308d4c80872f840a585930dce15043f0807f054601cc661800d00a2015403084730102010c02b40619a12216202acbe10296164c37385410fc201fc1518073040615c42ba856d084201448cf805502b2097c0298337034d0156031806108e614e429f83c7010901465f08463029611a42b680550b26480403f82a303420144025801b07de069c91c80b102d1069e8568a17034734ac0be8d30834304b4056419f8d2e0a8c05880b700d50676365864e82972f842538003229a03840a5419b83123e920cac70907a6058a0afc15f003101c6247807081e7123c0794193891e121a0c7c491261d063624b930e83171254987418989324c3a0c2c49f261d0606251930e82fb126c987417b893a4c3a0bcc493261d05de250930e82db11fc98741698b4606520b2c5a3032504862de812082c71704090415f899604820aec4cf024105362668120828f062c0904143831204820a0c55d024104ee2e48120825b171409041178dfe048200acc6f002900b6081802c81ff2cdc230407b887201ea075c0ff01d638241558e0c81d7045c157401f8af2312c07487e1003e1a8c138826720ca1b0435f84ad248a15dc85b8159047a1d442769159046a048400385db1a3e1d6c075401f8fc203a4256924500f233d43a8801f022215ac7ff90e503d61a9a088c1e91ffd0436220930e811b02349874109a48a15dc2cd41058e3e2eaa07fcf331c060ab479b40fb8dca08b207cc52d261d03de889812081e7417c32f40e18cae4c3a06ccee11f9216947e040d79d6e0482069c3150e79033e2a78120817f035c06940b58ea20482057c29b00a502b62dd81208147439c09040a1887e4c3a04ec0270e29026668e8120812f0fc4638409189b64c3a044d149061902068a4880480fb452404c407ba292135a03bd149103101be8a490f280d745249544069a2924002033d1490379018e8a48c5c80c345241984059a292086a02bd1490869014e8a486d080931b941b440459d5e3c540b08da080870dcc884403fa2922dc41a3402d80720e6c02c40258a8a0364683401da29217d2008c443261d002e9268bfb208d000e0068003008a007437f85a31896182472a800301221bd436a861d0b2a164c2f4825500220e0c45a91cb220a146c91890690016171c29f839900f20d2c20980c5032e16c43fb83b70b6e13ac35380f30cb218bc34082fb0bfe05e40519311053a00b471b866302fe431442b401d8bde000a008c003070609542a1823d23f5003e38f8bbc80070044048800d1caa0c641888c4b000615e42ca85930dd200948e5839904d6421488386350d961b14366860d078e10f42c780ef17d20c3c20b83e5002a003c01f81c5069625242e884f109ba13dc00e403f801e004418c831100061ba42ca859323964214365826b0c1a163c6258417002a1b340488e55220e0f1c5f483e5061e003431a80ef087a0e64012857910ee038403b84dd003b00741d39311051a3c546d081671ce9007600e828d026a17e41d6401d80864c44087803f0bee00746cf403f9e22079c764401d82ce47c2007c01106320c4400186e90b2a164c8e590850d9609ac7eb860d0b1e312c20b80150d9a024472a9107078e2fa41f2830f001a) (ReplayFast.packedGroup 6 0x6340c08d42807700ec6a440218042080a01dc1891cf900ce019817b02f23ee2019cfaf031a3eb2015cf671c363d0c1058f82805300a4015817b030a368a015cd9f02ee3f12014cfaf1b3606047d940238e322492010c021004600a44c581c508de31bc532885a8053441401187f1012100960c6817d1b790086000802300420fbc2cd85cd008e4a3401481c5016217c401986fb1dd235342b680ad005601740b481af004a3fac0be8fdc8067166c019809101ca01440844021a51a31bc01087cd01890086000928d0be200a4038801d0046166c2e68159008e00340e280150aea4b24035856d08d2019c8c58069007e01dc02c81ab01ae1594491803b197a1a8c02180d90042262202bc057004100ce67a80908047011c01985cf038a0de4393807b0046025a03dd105234500ce000807b014e01f4014807100660c544b140a7814e01a203dc07b0002029c014872702b200540dd888b0a7a0dac0dc81ab04ca097c32740a780024a3463780150d8a42a48f6864f04d222e203dc001251a31bc014801501561b2405b90a900f647b204bc097057e000404a8029001a029c5c040aba3160fac0008095001a07141bc87270052011c04b8b81057e029e38b871f03ba24b459a8baa812f000400683790052025c58b9015012a023c58b914d07922294222810f1cde23bc4478040813702548e0409786f2005a04ac39900032cdc00040759756107446b83868073068c0ef4001800204544c14025835e06240c08fdb1fc616947724001838a0002007c13b006500060ed8001001e07240068039012a01d45d582bf0e2e2c5c5ad8b590c02009204ac00f171a01d638c800e80730b4c0074001a29a00041bc800f039200e40708719125100e601c800106f2262c00781c90e2e25844a7816d1f3900e6000800f001a00e438b80cc80030de40068103012a441400082ef207206b2000c00106f2080c006810303660de44c186ad0d820c64966843d06ce066c03a4095801a040c1bc8095013621343f08097014e3c040bc8f0a814f0de404a809b109a025c3f0800d0206029c75181791d55029e04a809b109a0de4006810302b603aa04bc00d02063a9404b8f0281370de400681030002029c7ce817b0135029e006810306f206340c78eab1e163e5c0ad857501d5026e00681031d4a3e4c7818575012f056c7334095801a0de469382ef01ba040c3ac817902ee3642007c097012a0034085809505da0254393800f012a12941bc8095057629ca04bc0fb012b02540ed8baa812b24b455781c9001a040c0a28b6914a62d943008025057e0de40b68ea4810f269494b40838136025c069407f8fc20d6a03acf9306ce3642038cd15040d018e82c805d8baa176c009401f803e2f8202dc09517c101461de8be0808f01fc5f0403ba2de2f82019c38d17c100c62f18be0805b04ac5f04029876a2f82013c6f917c100563738be0800b029c5f0400397c20ed45f488b5029500060008003001a01740168898800300cc3f88be10002312c014400197c2009c0008fa3002a165400281430b2e00c2014c00300ca108a013cbe100023e8c00a8595000a028c018813b0e5e0482000cbe11e0e000400a85950be100065f08c4b17c2005401980750b2a00147d28003046a3e2c2258065004e000476c8143252e26947d185271f323e9c31c85990fde45ba000cbe1002a000c11a8f8b00ca0eec0148e6b0b2a056475380f500b607542838033000a060c0cc8775017e0b947bf8267000100a65f08015006601d42ca80050006003459b82351f1601940138133027204ec0a180cf007603da013c0c3004e00a40a38141066e1eb417c82e302ba065201dc52302c500ce5f08c4b17c200542ca8597001a000c01c803302463e2c032803b040604dc7838e6b252e011c1fd8186807744441f5817480672f8400a84af1f32165400285971b26000c0068fa30062035c2ad81571cd63a9c01981e10af62594038403197c200340018039002a165410181371e0e39ac20e80df252e17648b240158b4207247cc8003002a05b40a740159316000c004c105129d001600181c70379000e0068103000600ec0e88d9280070034081803b1b2612bc0018f0702ce20cc0778e6a80072f8400681031f323e9400286391f4e18f400082fb0b2e018c94680030d5a00c43498ea6800b2f8401d859700c600340818f99095e3e946c980510c3a117407988550f2242f43a18005032600240ec86511c2a031c06891291e0e046c96b8015043206a42b2400597c200340818fa50076165c03180510c3a03cc3c8874310ae4314257845d032e3e642ca8d93016602ac28b85110ca23e8c7d080050a824ac40bf8ed880c70034081803b1b26080c09b8f0702ce39aa028cbe1007612bc00681030b2a364c0188ea701de39ac0b38f07251a31bc2f8815902aa1a4c7d180d726120522018cbe1032e00ec2cb800d0206364c09f816102a23c1c0db9185107e385426e80c900622bf40ec403b97c200340818ced0fe2041c0318e6b03b604342cb803b253e46147cc810100a2020c70a81c11291020e5f0800d0206076c08687f1020e018c7358597007646147cc929f0202014476c819721fa3c1c04180cb03961ab41f583cb04da312c2098f771e76021c7c5405197c23e9409d85cf20ca15043738fa300a205240d386391f4d))) (q (ReplayFast.packedGroup 6 0x332a009c37919ea0144003c029000a0de400080130e12172c1f68015000e43ec07185431ffe148415e9301166e287200ac00b06f20094074807d022201e2003c00506f2004c2e583ed1316011c00381c501521c240009201001a00640d080290056023403a88c300460ea459b85490c062c7c00a8173215a018c00d8835106e1f243fa87a90e2e09fc6538aba802b11e482e81ff0f75004e0008005131648041bc800d008e00640d0800b038a00a401580250aee1f8421080131a9a42b401c8a1680270184002400b86f2002c67280aa8017001400a80290aea004c667802b06f2262c0068573001602344618001039e008c11380750e0200941f4803f22a6011c04592970be206842ed801e804700345c0400b800a15d4009800107d20de40148573017a4914841800b0a421474326850300f63ffa009c573231e0002005c57500a100160058379000a02ac0128ce501d21f8485b854280170de40028025017a01e4922807d022100161bc8027131600142a0802b2542002c011807300863cb400981c6804f262c002854106f200ac005802300e605ac0218f2d1e5216947674023931600142a08001016207141bc80750b32230c02e816d01c23f8a005c001016207141bc80050056262c005808d0b320384461400586f200140d080010146051c016812d001a00bc0118027016e057c013800d006600f48a9802b011a000426a823d034a01bc06a83d300ad00ce27581c520f1009e01280010e0215dc01384eb054608f403786a707a2270c0294023931600140158073005a4a5c05192a100a215d401d8003134a008a017c00d000a0684000814d02ba022a002c02d0056262c01780ff0a4e0de40398075252e16640b680051fce3f840c08db6805f262c2f8402d80be0002015c0290405009600080250162080a012c6c10ad60de400680cf0ada00044c58541004a00a40e2800b011a230c03a80e1233e01742cc80d5033a01ac00f8227170100a60588000804b0de403e856b001a154400080ab01d21a9c7ff81eb011601fa00fcf451afa062c7a340138aea00ec02180a480032cdc000400b8a82023403a805d1fc63f540c58dc08007000c0128fdd030236ca001cfeb1b8206247f1400186f20004009820313164a342f8801f001a104c00180270052175408b800a805300bc7dd8fc90df605e47d8401f803e07142d6401f931600040108013001a0de41538249116e038494685f10406009c6888fe30baa002e05181a1035600a2000c3790001000e4c5810500250006209898b0002002c0018ce50fc202d400f8065038e03b200fc013131604140008003004e1f8467280b5012e002c00985d5005607d40f7864b259a1b2c327801e80573c9479681791e39000e00580011316004c209802b0aea15c4021802d014a000c5f4816b033e0364042824902ce1754796402d800200ac021800b0026104c032802f0bf23c5a015c00b0002009c209808d005a019401780131316071c0158086805f01547e4402d93160004046800b004e004c20981f503de2eac016864b0b9a00ac0e985d5008900b6161800b131609240098027000200ac2ea86870b9a074c032800d005e0a9c12b802d0ade02940be81791b5500b62e68577015e049c19c402b801a045c07f80a3034202d40d88029811200b2005c98b240200064c580010a82444409680cf00160d9c084400b931600040098541116a4444209809100e615d400580650bf603ba005c0cf025a15dc1b3803a8003262c0098413000215b42b781190aa6033c005824900ca17540158cf5005205940f182c2805702e40524029800215bc67a8312801700a467a80331c360d247e48f171d6239dc02e800a8003262c075802b00ca0004048857502b200ee036803b01f90006075802b00ca262c124800d004e095c009815900fa33d404b80010c9e442402586c50c2202bc09482c3234607bc0738988805718dc00680270026104c078807d19ea01c404b8001005600cc025ccf500960d9c05d813110b60202078c0f100e503ae0098413131603ac055807301e20a9c03280f31b62059c73d40f38bee00ec0b38db281e303bc2fb8fc9004a3eea077cfb91f8a05f46cf406d80e606fc03680a481d715d4061c051015701f43564013826a262c21d83790186023c209898b001a004c58b80eb0156044c05a854100ba03b67d88fc902f23eea055c0ab0f721f1438c8aa501be2492075c98b0ae2010c7de92011f9201742bd80031d61030e04781c5229a0de40068013162e0c8438c91a3154a249450580c510de030a002c719000a039659b8b8c800b00340028b808197073406540058e32001434087170bbe282a033c98b0e4e004415f4005800a0c7436d80c3044e1efc3dc879b0f8a189431d870f00cd00160e287192295000600280008007000c0004095812a03c2024c0950091037e04a838a81bb025427f40db812a03b204fc095013d010604a804081af025406d40d3812a27f2066c0950589032e04a82948193025473740c7812a2222062c0951955030e04a8a6c817f025416840b786a60002059c0951a3502b604a86b4815702540c840a7812a05ba04bc2690001009e013800080fb09c4000407b84ca000203bc095068101c6137800080d709840004069812a05c2033c09506d9016604a836e80a312bc048403b8076) (q (ReplayFast.packedGroup 5 0x714006871f0005001600681c5000a000a000c001002d001638c80fa800700048a682bf00062e040028007135a2cdc08f892900122aa2003cb810002011c15f8b37030e002c003892b00122aaa005c001030e0afc4968aaf00130c7415d800b1755001e0008603030e2cdc003831d171900160028197003a002401080470021001e00082bf00ee002c0034011800a453400e8b81166e004c00a801113ea2abc555809f150500565c088e9125614a44468065050a010406d40138002173c041401180020afc08e831d23921ee43e187c500162eac2a280c50dca1acc30181528017000415f80670191002600082bf00062e045768b37063e2da44948aa9116e1b7c08e91c901a6035c06e87b91fda1f143ca80df00b243145d580c10cf600c2002c00500122e04008800b002a26a2005c0010e4e2eac15f85450e2e26cc066800e800b0024001800b000a004427480010e4e2eac15f804720962074418801316662d844608b5c80271c5c7f88b39096e2db2008c001229a004415f400b8002453415f800b0023111409287171665002e00880470016004a008c00309d100268a680090a56004407c83168023000415f801100062d6c02391a300250026000914d057e00440018b8100122d6c599804716ba004c00a89a9000a239c853401580020afc063831d166e2a92009c00116ba000c5ad802111460afc5c08a0b044e02b405f89a1022601044d48099011d0026000914d057e004418b800b00020afc0088b810012031c18e804c8013000415f80110012011c00980050c95004e00082bf0142208c3d08a770791002e00082bf17021c5c50a892d044e026a004c00309a5001e5d581b50f71000e5c0800b063a004c0048007013a000a003c003002600240058b81000e0b4c009800901c22e040058011012a180418e801512ae23c418a80cb018e0894471873d00b50056009800900162e04003c11d063a001a004c0010026002c5c08015009e191400486010dc61c642a2831d0ac232fc47884450b7224fa004c72700110056393800b1702000c00a8bab0e321c9c0494015823a1b8c18e8545028a02cc3b787c7105601a405380c5009215fc2c080d1090604f48b68651006a00dc44a8b9c802707148a6400b8016003e59b84a5155d002e38c80e4800f00440644005822e003a001c2bf0003001c1bc81c50026000400180a90185000e4c58005000e004c0008379038a009400585771a9a0554023802b0d5a1a9403e869d0be23ba401d812f0005000600280470052003400085cb05b2022c2804013800e002c01480250002004c2e5919f216e08cc8614013805200040098571233e) (ReplayFast.packedGroup 0 0xe2800d00061c64002800d17021c9c003896700022ef415d800e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39521 : (runProg 6 (evenMask 217) (s39521,get4 s39521 0) p39521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h99 h108 h112 h116 h118 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5231,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1568,(R Z6004 u99 99),Z1568,Z1568⟩,⟨(R u57 Z2509 57),(R Z6944 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5414 u127 127),Z1025,Z1025⟩,⟨Z1779,Z6292,Z1779,Z1779⟩,⟨Z2825,(R Z7170 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R Z4795 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5541 u127 127),Z1182,Z1182⟩,⟨(R Z1974 u118 118),(R Z6604 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7445,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z623,Z4940,Z623,Z623⟩,⟨Z1379,(R Z5689 u112 112),Z1379,Z1379⟩,⟨(R Z2213 u44 44),(R Z6811 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3456,Z7702,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5290,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1615 64),Z6068,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2576,(R Z7034 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R Z296 u69 69),(R Z4418 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1072 u69 69),(R Z5434 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1834,Z6360,Z1834,Z1834⟩,⟨(R Z2877 u127 127),Z7248,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z461,(R (R Z4828 u76 76) u96 96),Z461,Z461⟩,⟨(R u57 Z1248 57),(R Z5580 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z6688,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R Z7468 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4980 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1400,(R Z5749 u127 127),Z1400,Z1400⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z6853,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3519,Z7754,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5336,Z909,Z909⟩,⟨Z1724,(R Z6144 u99 99),Z1724,Z1724⟩,⟨Z2632,Z7073,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),(R Z4666 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5463 u127 127),Z1108,Z1108⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨(R u121 Z2956 121),(R Z7290 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,(R Z4860 u76 76),Z499,Z499⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5611 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u120 Z2075 120),Z6739,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3357,(R Z7532 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z695,(R Z5014 u112 112),Z695,Z695⟩,⟨Z1461,(R Z5813 u127 127),Z1461,Z1461⟩,⟨Z2346,(R Z6881 u116 116),Z2346,Z2346⟩,⟨Z3569,(R Z7785 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z5376,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1752,Z6224,Z1752,Z1752⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7126 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4747 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),(R Z5510 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z6516,Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R Z7368 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z551,(R (R Z4884 u76 76) u112 112),Z551,Z551⟩,⟨Z1341,(R (R (R Z5637 u96 96) u112 112) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6774,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3415,Z7597,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R Z5046 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1497,(R (R Z5852 u112 112) u127 127),Z1497,Z1497⟩,⟨Z2423,Z6900,Z2423,Z2423⟩,⟨Z3610,(R Z7826 u99 99),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5239 u96 96),Z811,Z811⟩,⟨Z1577,(R Z6024 u116 116),Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z6975 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1044,Z5421,Z1044,Z1044⟩,⟨Z1789,Z6308,Z1789,Z1789⟩,⟨Z2842,Z7190,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),(R Z4802 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u56 56),(R Z5558 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1981 7),Z6628,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),Z7450,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z635,Z4947,Z635,Z635⟩,⟨Z1386,(R Z5707 u127 127),Z1386,Z1386⟩,⟨(R u108 Z2222 108),(R Z6832 u99 99),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3471,Z7735,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z5297 u112 112) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,Z6092,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7044,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4451 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R Z5438 u96 96),Z1076,Z1076⟩,⟨Z1857,Z6392,Z1857,Z1857⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7254,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4833 u76 76) u96 96),Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z5590 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u99 99),Z6713,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3322,(R Z7477 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z680,(R (R Z4984 u96 96) u112 112),Z680,Z680⟩,⟨Z1410,(R Z5761 u112 112),Z1410,Z1410⟩,⟨(R (R Z2318 u46 46) u61 61),Z6858,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,(R Z7766 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5344 u96 96),Z935,Z935⟩,⟨Z1734,Z6168,Z1734,Z1734⟩,⟨(R (R Z2660 u99 99) u116 116),Z7079,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4707 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,(R Z5480 u127 127),Z1119,Z1119⟩,⟨Z1902,Z6464,Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z7298,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,(R Z4864 u76 76),Z515,Z515⟩,⟨Z1316,(R Z5620 u96 96),Z1316,Z1316⟩,⟨(R u57 Z2095 57),(R Z6746 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z7550 u99 99) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z701,(R Z5020 u127 127),Z701,Z701⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5821 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,(R Z7794 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z156,Z3818,Z156,Z156⟩,⟨(R u84 Z1004 84),Z5382,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1756,Z6240,Z1756,Z1756⟩,⟨(R (R Z2740 u54 54) u61 61),Z7131,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4771 u76 76) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),(R (R Z5514 u96 96) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6536,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3047 121),Z7401,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z558,(R Z4892 u76 76),Z558,Z558⟩,⟨Z1351,(R (R Z5646 u96 96) u127 127),Z1351,Z1351⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6782,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3427,Z7604,Z3427,Z3427⟩⟩,⟨⟨Z765,(R Z5056 u127 127),Z765,Z765⟩,⟨(R u126 Z1535 126),Z5956,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2438,Z6923,Z2438,Z2438⟩,⟨Z3632,Z7834,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5243 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6036,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2544 121),Z6992,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,(R Z4030 u76 76),Z287,Z287⟩,⟨Z1051,Z5425,Z1051,Z1051⟩,⟨Z1819,(R Z6324 u99 99),Z1819,Z1819⟩,⟨(R Z2848 u56 56),Z7194,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z436,(R (R Z4812 u76 76) u127 127),Z436,Z436⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5562,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1990 7),(R (R Z6648 u99 99) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z3221 64),Z7455,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4953 u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1390,(R Z5725 u112 112),Z1390,Z1390⟩,⟨(R u108 Z2270 108),(R Z6841 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3495,Z7740,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z5312 u127 127),Z897,Z897⟩,⟨(R u65 Z1692 65),Z6108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7058,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z314 7),Z4494,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5447 u112 112),Z1088,Z1088⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7263 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,(R Z4839 u76 76),Z486,Z486⟩,⟨(R u121 Z1276 121),(R (R Z5597 u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),Z6719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3327,Z7492,Z3327,Z3327⟩⟩,⟨⟨Z684,(R Z4989 u96 96),Z684,Z684⟩,⟨(R u84 Z1422 84),Z5790,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2326,(R Z6864 u99 99),Z2326,Z2326⟩,⟨Z3547,Z7773,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R Z5350 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1740,Z6184,Z1740,Z1740⟩,⟨(R (R Z2664 u99 99) u116 116),Z7085,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4738 u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1127 u118 118),(R Z5489 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1914,Z6484,Z1914,Z1914⟩,⟨(R u121 Z2964 121),Z7322,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,(R Z4870 u76 76),Z535,Z535⟩,⟨Z1326,(R Z5627 u96 96),Z1326,Z1326⟩,⟨(R u121 Z2117 121),Z6755,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7588,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z5029 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1479,(R Z5834 u127 127),Z1479,Z1479⟩,⟨(R Z2396 u112 112),Z6891,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3585,Z7809,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3824,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1013 84),(R Z5396 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1760,Z6256,Z1760,Z1760⟩,⟨Z2757,(R Z7138 u99 99),Z2757,Z2757⟩⟩,⟨⟨Z386,(R (R Z4783 u76 76) u127 127),Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5519 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,Z6568,Z1955,Z1955⟩,⟨(R u121 Z3060 121),Z7417,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4900 u76 76) u127 127),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1365,(R Z5656 u112 112),Z1365,Z1365⟩,⟨(R u108 Z2173 108),(R Z6786 u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3441,Z7631,Z3441,Z3441⟩⟩,⟨⟨Z773,Z5204,Z773,Z773⟩,⟨(R u126 Z1546 126),Z5972,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6933,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5267 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1605 u79 79) u127 127),Z6052,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2551 121),Z7006,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z4350,Z291,Z291⟩,⟨Z1060,(R Z5430 u127 127),Z1060,Z1060⟩,⟨Z1825,(R Z6344 u116 116),Z1825,Z1825⟩,⟨(R u120 Z2854 120),(R Z7200 u116 116),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z453,(R Z4822 u76 76),Z453,Z453⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5570 u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1996 7),(R Z6668 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7461 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z653,Z4971,Z653,Z653⟩,⟨Z1394,(R Z5736 u112 112),Z1394,Z1394⟩,⟨(R (R u108 Z2289 108) u112 112),Z6847,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3503,(R Z7749 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5326 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),Z6124,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z7066 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),Z4630,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5456,Z1103,Z1103⟩,⟨Z1883,Z6428,Z1883,Z1883⟩,⟨(R u121 Z2952 121),(R Z7273 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4848 u76 76) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1282,(R (R Z5607 u96 96) u127 127),Z1282,Z1282⟩,⟨(R u120 Z2059 120),Z6732,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3351,(R Z7520 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z690,(R Z4995 u112 112),Z690,Z690⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5797 u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2339,Z6869,Z2339,Z2339⟩,⟨Z3563,(R Z7777 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z948 84),(R Z5362 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,Z6200,Z1746,Z1746⟩,⟨Z2674,Z7097,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z343 7),(R Z4743 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5502 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u69 69),Z6500,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7357,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4876 u76 76) u112 112),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1337,(R (R Z5632 u96 96) u112 112),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7592,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z5037 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,(R Z5841 u112 112),Z1487,Z1487⟩,⟨Z2407,Z6895,Z2407,Z2407⟩,⟨Z3593,(R Z7820 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3837,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5402 u112 112) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1764,Z6272,Z1764,Z1764⟩,⟨(R Z2766 u118 118),Z7149,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4791 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R Z5531 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1963,Z6584,Z1963,Z1963⟩,⟨(R u108 Z3107 108),Z7435,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z615,(R Z4930 u112 112),Z615,Z615⟩,⟨Z1373,(R Z5680 u112 112),Z1373,Z1373⟩,⟨Z2189,Z6794,Z2189,Z2189⟩,⟨Z3447,Z7657,Z3447,Z3447⟩⟩,⟨⟨Z780,Z5218,Z780,Z780⟩,⟨Z1557,Z5988,Z1557,Z1557⟩,⟨(R u64 Z2464 64),(R Z6939 u99 99),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5234 u127 127),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1569,Z6008,Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R Z6952 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1028,(R Z5418 u96 96),Z1028,Z1028⟩,⟨Z1782,Z6296,Z1782,Z1782⟩,⟨Z2836,Z7173,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4798 u76 76) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1184,(R Z5544 u112 112),Z1184,Z1184⟩,⟨(R Z1975 u118 118),Z6612,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3198 126),(R Z7446 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,Z4944,Z625,Z625⟩,⟨Z1381,(R Z5691 u112 112),Z1381,Z1381⟩,⟨(R u108 Z2216 108),Z6815,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3458,(R Z7703 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,(R Z5291 u127 127),Z859,Z859⟩,⟨(R u64 Z1616 64),(R Z6076 u99 99),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7038,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4441 u96 96) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1073 u69 69),(R Z5435 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1837,Z6364,Z1837,Z1837⟩,⟨(R u120 Z2914 120),Z7249,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z462,(R (R Z4829 u76 76) u96 96),Z462,Z462⟩,⟨(R u57 Z1253 57),(R Z5583 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2018 71),(R Z6704 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7469 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4981 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1401,(R Z5752 u127 127),Z1401,Z1401⟩,⟨Z2295,(R Z6854 u116 116),Z2295,Z2295⟩,⟨Z3521,Z7760,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5340 u96 96),Z910,Z910⟩,⟨Z1726,Z6148,Z1726,Z1726⟩,⟨Z2634,Z7074,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4670 u112 112) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1110,Z5465,Z1110,Z1110⟩,⟨Z1895,Z6452,Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z7294,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R (R Z4861 u76 76) u112 112),Z500,Z500⟩,⟨(R Z1312 u58 58),(R (R Z5616 u96 96) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2078 u112 112),(R Z6741 u99 99),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3359,(R Z7537 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5817 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,⟨Z3570,Z7786,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5377,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1753,(R Z6228 u116 116),Z1753,Z1753⟩,⟨(R (R Z2692 u20 20) u56 56),Z7128,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4750 u76 76) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),(R Z5511 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z6524,Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z7380 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z552,(R (R Z4885 u76 76) u112 112),Z552,Z552⟩,⟨Z1346,(R Z5639 u96 96),Z1346,Z1346⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6777 u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3422,(R Z7598 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z5047,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1498,(R Z5859 u127 127),Z1498,Z1498⟩,⟨Z2425,Z6902,Z2425,Z2425⟩,⟨Z3611,(R (R Z7830 u99 99) u116 116),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5240 u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1578,Z6028,Z1578,Z1578⟩,⟨(R u121 Z2538 121),(R Z6980 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1046,Z5422,Z1046,Z1046⟩,⟨Z1790,Z6312,Z1790,Z1790⟩,⟨Z2843,Z7191,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),(R Z4803 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5559 u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),(R Z6632 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7451 u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z644,Z4948,Z644,Z644⟩,⟨Z1387,Z5717,Z1387,Z1387⟩,⟨(R u108 Z2225 108),Z6833,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3472,Z7736,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5302 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1663 1),(R Z6096 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7048,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5439 u96 96),Z1077,Z1077⟩,⟨(R u108 Z1859 108),Z6400,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7255 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4834 u76 76) u96 96),Z483,Z483⟩,⟨(R u121 Z1270 121),(R (R Z5591 u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨Z3323,(R Z7481 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z681,(R Z4985 u96 96),Z681,Z681⟩,⟨Z1413,(R Z5770 u112 112),Z1413,Z1413⟩,⟨(R (R Z2319 u46 46) u61 61),Z6860,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3533,(R Z7768 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),(R (R Z5345 u96 96) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1735,Z6172,Z1735,Z1735⟩,⟨(R Z2661 u116 116),(R Z7080 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4734 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u118 118),Z5483,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1905,(R Z6468 u99 99),Z1905,Z1905⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R (R Z4867 u76 76) u127 127),Z517,Z517⟩,⟨Z1319,(R (R Z5624 u96 96) u127 127),Z1319,Z1319⟩,⟨(R u57 Z2099 57),Z6749,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3376,(R Z7564 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z702,Z5021,Z702,Z702⟩,⟨Z1475,(R (R Z5822 u112 112) u127 127),Z1475,Z1475⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3579,(R Z7796 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3821,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5383 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z6244,Z1757,Z1757⟩,⟨(R (R Z2741 u54 54) u61 61),Z7132,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4773 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),(R Z5515 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,Z6548,Z1951,Z1951⟩,⟨(R u121 Z3048 121),Z7411,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z560,(R (R Z4893 u76 76) u127 127),Z560,Z560⟩,⟨Z1358,(R Z5648 u96 96),Z1358,Z1358⟩,⟨(R u108 Z2163 108),Z6783,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3428,(R Z7615 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z769,Z5193,Z769,Z769⟩,⟨(R u126 Z1536 126),Z5960,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6924,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3633,(R Z7846 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5245 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6040,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6994 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z4197,Z288,Z288⟩,⟨Z1053,Z5426,Z1053,Z1053⟩,⟨Z1821,Z6328,Z1821,Z1821⟩,⟨(R Z2850 u56 56),(R Z7195 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z440,(R (R Z4813 u76 76) u96 96),Z440,Z440⟩,⟨(R u84 Z1220 84),Z5564,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),(R Z6652 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3231,Z7456,Z3231,Z3231⟩⟩,⟨⟨(R Z650 u69 69),Z4956,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1391,(R Z5731 u127 127),Z1391,Z1391⟩,⟨(R u108 Z2271 108),Z6843,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3498,(R Z7741 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,(R Z5314 u96 96),Z899,Z899⟩,⟨(R u65 Z1694 65),Z6112,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2611 u118 118),Z7059,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4595 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5449,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1874,Z6412,Z1874,Z1874⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7264,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4841 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),(R (R Z5601 u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2054 u56 56),Z6720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3328,(R Z7505 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z685,(R (R Z4990 u96 96) u127 127),Z685,Z685⟩,⟨Z1424,Z5791,Z1424,Z1424⟩,⟨Z2330,(R Z6866 u99 99),Z2330,Z2330⟩,⟨Z3548,(R Z7774 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R Z5351 u96 96) u127 127),Z943,Z943⟩,⟨Z1741,Z6188,Z1741,Z1741⟩,⟨(R Z2665 u99 99),Z7086,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4739 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u118 118),(R (R Z5493 u112 112) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1919 u69 69),(R Z6488 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7323,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4871 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1328,(R Z5628 u96 96),Z1328,Z1328⟩,⟨(R u121 Z2119 121),Z6756,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7589,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z5031,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1481,(R Z5837 u127 127),Z1481,Z1481⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3586,(R Z7810 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3825,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5397 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1761,Z6260,Z1761,Z1761⟩,⟨Z2758,Z7140,Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4784 u76 76),Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R Z5520 u96 96) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z6572,Z1957,Z1957⟩,⟨(R Z3069 u127 127),Z7425,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z599,Z4921,Z599,Z599⟩,⟨Z1369,Z5672,Z1369,Z1369⟩,⟨(R u108 Z2175 108),Z6788,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3443,(R Z7636 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨(R Z1547 u96 96),Z5976,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6936,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1611,Z6056,Z1611,Z1611⟩,⟨Z2556,(R Z7007 u116 116),Z2556,Z2556⟩⟩,⟨⟨Z293,Z4390,Z293,Z293⟩,⟨Z1064,(R Z5431 u96 96),Z1064,Z1064⟩,⟨Z1828,Z6348,Z1828,Z1828⟩,⟨(R u120 Z2855 120),Z7217,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z454,(R (R Z4825 u76 76) u127 127),Z454,Z454⟩,⟨Z1235,(R (R Z5571 u112 112) u127 127),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z6672,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7462,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z654,(R Z4972 u112 112),Z654,Z654⟩,⟨Z1395,(R (R Z5737 u112 112) u127 127),Z1395,Z1395⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z6848,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3505,(R Z7751 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),(R Z5327 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1706 u99 99),Z6128,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2620,Z7069,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z4631,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,(R Z5457 u112 112),Z1104,Z1104⟩,⟨Z1885,Z6432,Z1885,Z1885⟩,⟨(R u121 Z2953 121),(R Z7275 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z491,(R (R Z4852 u76 76) u112 112),Z491,Z491⟩,⟨Z1288,(R Z5608 u96 96),Z1288,Z1288⟩,⟨(R u120 Z2062 120),Z6733,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3352,Z7526,Z3352,Z3352⟩⟩,⟨⟨Z691,(R Z5001 u127 127),Z691,Z691⟩,⟨Z1447,(R Z5798 u112 112),Z1447,Z1447⟩,⟨Z2342,(R Z6872 u116 116),Z2342,Z2342⟩,⟨Z3564,(R Z7779 u99 99),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R Z5372 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1749,(R Z6208 u99 99),Z1749,Z1749⟩,⟨Z2680,Z7107,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4744 u76 76) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5505 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1923 u69 69),Z6504,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z3029 57),Z7359,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,(R Z4878 u76 76),Z547,Z547⟩,⟨Z1338,(R (R Z5633 u96 96) u112 112),Z1338,Z1338⟩,⟨(R u121 Z2126 121),(R Z6762 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7594,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z5038 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1490,(R (R Z5842 u112 112) u127 127),Z1490,Z1490⟩,⟨Z2413,Z6896,Z2413,Z2413⟩,⟨Z3596,(R (R Z7821 u99 99) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5404,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1767,Z6276,Z1767,Z1767⟩,⟨(R Z2767 u118 118),(R Z7153 u99 99),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4792 u76 76) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),Z5534,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1965,Z6592,Z1965,Z1965⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7437 u99 99),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z618,(R Z4936 u127 127),Z618,Z618⟩,⟨Z1375,Z5682,Z1375,Z1375⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,⟨Z3449,(R Z7658 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z782,(R Z5221 u127 127),Z782,Z782⟩,⟨Z1560,Z5992,Z1560,Z1560⟩,⟨(R u64 Z2474 64),Z6940,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5235 u96 96),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1574,Z6012,Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6957 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨Z1032,Z5419,Z1032,Z1032⟩,⟨Z1787,Z6300,Z1787,Z1787⟩,⟨Z2838,Z7179,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),(R Z4799 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5550 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1976 u118 118),Z6620,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3199 126),Z7447,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z631,(R Z4945 u112 112),Z631,Z631⟩,⟨Z1384,(R (R Z5692 u112 112) u127 127),Z1384,Z1384⟩,⟨(R u108 Z2219 108),Z6817,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3469,Z7704,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R Z5292 u112 112),Z864,Z864⟩,⟨Z1623,Z6080,Z1623,Z1623⟩,⟨(R (R Z2582 u54 54) u58 58),Z7042,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4442 u96 96) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1074 u69 69),(R (R Z5436 u96 96) u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1844 u44 44),Z6368,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7250 u99 99),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z472,(R (R (R Z4831 u76 76) u96 96) u112 112),Z472,Z472⟩,⟨(R u57 Z1254 57),(R Z5586 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2019 71),Z6708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7471 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4982 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1406,Z5753,Z1406,Z1406⟩,⟨Z2310,Z6855,Z2310,Z2310⟩,⟨Z3524,(R Z7761 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R Z5341 u96 96),Z915,Z915⟩,⟨Z1729,Z6152,Z1729,Z1729⟩,⟨Z2652,(R Z7075 u99 99),Z2652,Z2652⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z4671 u112 112) u127 127),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1114,(R Z5472 u127 127),Z1114,Z1114⟩,⟨Z1897,Z6456,Z1897,Z1897⟩,⟨(R u121 Z2958 121),Z7295,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,(R Z4862 u76 76),Z503,Z503⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5617 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩,⟨⟨Z699,Z5016,Z699,Z699⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5818 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6885,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,(R Z7789 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z5378,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1754,Z6232,Z1754,Z1754⟩,⟨Z2719,Z7129,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),(R Z4768 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),(R Z5512 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z6528 u116 116),Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R (R Z7381 u99 99) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z554,(R (R Z4887 u76 76) u112 112),Z554,Z554⟩,⟨Z1347,(R (R Z5642 u96 96) u127 127),Z1347,Z1347⟩,⟨(R (R Z2160 u44 44) u58 58),Z6780,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3424,Z7602,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z5050 u127 127),Z758,Z758⟩,⟨Z1499,(R Z5865 u127 127),Z1499,Z1499⟩,⟨Z2426,Z6919,Z2426,Z2426⟩,⟨Z3613,(R Z7831 u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5241 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,Z6030,Z1579,Z1579⟩,⟨(R u121 Z2541 121),(R Z6985 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,(R (R Z3997 u76 76) u96 96),Z271,Z271⟩,⟨Z1047,Z5423,Z1047,Z1047⟩,⟨Z1791,Z6316,Z1791,Z1791⟩,⟨(R Z2846 u56 56),Z7192,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4805 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5560,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),(R Z6636 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u64 Z3219 64),Z7453,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4951 u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1388,(R Z5718 u112 112),Z1388,Z1388⟩,⟨Z2234,Z6839,Z2234,Z2234⟩,⟨Z3475,Z7738,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z892 84),(R Z5306 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),Z6100,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R Z7051 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4466 u96 96) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,(R Z5441 u96 96),Z1079,Z1079⟩,⟨(R u108 Z1862 108),Z6404,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z7260,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z484,(R (R (R Z4837 u76 76) u96 96) u127 127),Z484,Z484⟩,⟨(R u121 Z1271 121),(R Z5593 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2041,Z6716,Z2041,Z2041⟩,⟨Z3325,(R Z7486 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z682,(R Z4986 u96 96),Z682,Z682⟩,⟨(R Z1415 u20 20),(R (R Z5773 u112 112) u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6861 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3545,(R Z7769 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5346 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1736,Z6176,Z1736,Z1736⟩,⟨(R (R Z2662 u99 99) u116 116),Z7083,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4736 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1125 u118 118),(R Z5487 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1908,Z6472,Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z7300 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R Z4868 u76 76),Z518,Z518⟩,⟨Z1322,(R (R Z5625 u96 96) u112 112),Z1322,Z1322⟩,⟨(R u121 Z2112 121),Z6753,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z7568,Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z5022 u112 112),Z703,Z703⟩,⟨Z1476,Z5828,Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z6889,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3581,(R Z7798 u99 99),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z163,Z3822,Z163,Z163⟩,⟨(R u84 Z1008 84),(R Z5389 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,Z6248,Z1758,Z1758⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7135 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4774 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),(R Z5516 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,Z6552,Z1952,Z1952⟩,⟨(R u121 Z3058 121),Z7413,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z563,(R Z4896 u76 76),Z563,Z563⟩,⟨Z1363,(R (R Z5649 u96 96) u127 127),Z1363,Z1363⟩,⟨(R u108 Z2164 108),Z6784,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3430,(R (R Z7616 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z770,Z5198,Z770,Z770⟩,⟨(R u126 Z1544 126),Z5964,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6925 u99 99),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3635,(R Z7852 u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5246 u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6044,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6996,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,(R Z4201 u96 96),Z289,Z289⟩,⟨Z1054,Z5427,Z1054,Z1054⟩,⟨Z1822,Z6332,Z1822,Z1822⟩,⟨Z2851,Z7197,Z2851,Z2851⟩⟩,⟨⟨Z443,(R Z4818 u76 76),Z443,Z443⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5565 u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1993 7),Z6656,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7458,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4965 u127 127),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1392,(R Z5732 u112 112),Z1392,Z1392⟩,⟨(R u108 Z2276 108),Z6845,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3500,Z7743,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z5317,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),Z6116,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z7060,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),Z4603,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5453 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1876,Z6416,Z1876,Z1876⟩,⟨(R u121 Z2949 121),(R Z7265 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4842 u76 76) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5602 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u56 56),(R Z6729 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3337,(R Z7510 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z686,Z4992,Z686,Z686⟩,⟨(R u84 Z1429 84),(R Z5795 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2332,(R (R Z6867 u99 99) u116 116),Z2332,Z2332⟩,⟨Z3550,Z7775,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),Z5353,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,Z6192,Z1743,Z1743⟩,⟨Z2668,Z7090,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),(R Z4741 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,(R Z5498 u127 127),Z1129,Z1129⟩,⟨(R Z1920 u69 69),Z6492,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7333,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4874 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1331,(R Z5630 u96 96),Z1331,Z1331⟩,⟨(R u121 Z2121 121),(R Z6757 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z7590 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R Z5035 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1484,(R Z5838 u112 112),Z1484,Z1484⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,⟨Z3589,(R Z7815 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5399 u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1762,Z6264,Z1762,Z1762⟩,⟨Z2761,Z7142,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4786 u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5524,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,(R Z6576 u99 99),Z1959,Z1959⟩,⟨Z3071,(R Z7427 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z606,(R Z4924 u96 96),Z606,Z606⟩,⟨Z1370,(R Z5673 u112 112),Z1370,Z1370⟩,⟨(R u108 Z2177 108),Z6790,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3445,(R Z7641 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z777,(R Z5209 u96 96),Z777,Z777⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u64 Z2462 64),Z6937,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5285 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1612,Z6060,Z1612,Z1612⟩,⟨Z2560,Z7008,Z2560,Z2560⟩⟩,⟨⟨(R Z294 u69 69),Z4402,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1067,(R Z5432 u96 96),Z1067,Z1067⟩,⟨Z1830,Z6352,Z1830,Z1830⟩,⟨(R u120 Z2857 120),(R Z7220 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z456,(R (R Z4826 u76 76) u96 96),Z456,Z456⟩,⟨(R u57 Z1239 57),(R Z5576 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z6680,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7465,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z657,(R Z4978 u127 127),Z657,Z657⟩,⟨Z1397,(R Z5742 u127 127),Z1397,Z1397⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6849 u99 99),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3506,(R (R Z7752 u99 99) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5332,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨Z2623,Z7071,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),(R Z4646 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5459,Z1105,Z1105⟩,⟨Z1888,Z6440,Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R (R Z7276 u99 99) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4857 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1302,(R Z5609 u96 96),Z1302,Z1302⟩,⟨(R u120 Z2068 120),Z6737,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3353,(R Z7529 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z692,(R Z5011 u127 127),Z692,Z692⟩,⟨Z1458,(R (R Z5801 u112 112) u127 127),Z1458,Z1458⟩,⟨Z2344,Z6875,Z2344,Z2344⟩,⟨Z3566,(R (R Z7780 u99 99) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5374,Z969,Z969⟩,⟨Z1750,Z6212,Z1750,Z1750⟩,⟨(R (R Z2689 u20 20) u56 56),Z7118,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4745 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),(R Z5508 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,(R Z6508 u99 99),Z1924,Z1924⟩,⟨(R u57 Z3030 57),(R Z7363 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,(R (R Z4882 u76 76) u127 127),Z548,Z548⟩,⟨Z1339,(R (R Z5634 u96 96) u112 112),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6764,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,(R Z7595 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R Z5040 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1495,(R (R Z5846 u112 112) u127 127),Z1495,Z1495⟩,⟨Z2415,Z6898,Z2415,Z2415⟩,⟨Z3606,(R Z7824 u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5408,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1771,Z6284,Z1771,Z1771⟩,⟨(R Z2769 u118 118),(R (R Z7156 u99 99) u116 116),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4793 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5537,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u118 118),(R Z6596 u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7441,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z620,Z4937,Z620,Z620⟩,⟨Z1376,(R Z5686 u127 127),Z1376,Z1376⟩,⟨(R Z2210 u44 44),Z6803,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3451,Z7659,Z3451,Z3451⟩⟩,⟨⟨Z783,(R Z5222 u96 96),Z783,Z783⟩,⟨Z1563,Z5996,Z1563,Z1563⟩,⟨(R (R Z2476 u44 44) u46 46),Z6941,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5236 u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1576,Z6020,Z1576,Z1576⟩,⟨(R u57 Z2522 57),Z6961,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨Z1038,Z5420,Z1038,Z1038⟩,⟨Z1788,Z6304,Z1788,Z1788⟩,⟨Z2839,Z7189,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4800 u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5551,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1977,(R Z6624 u116 116),Z1977,Z1977⟩,⟨(R u126 Z3206 126),Z7448,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,Z4946,Z632,Z632⟩,⟨Z1385,(R Z5704 u127 127),Z1385,Z1385⟩,⟨(R u108 Z2221 108),Z6818,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3470,(R Z7734 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5296 u112 112),Z882,Z882⟩,⟨(R u64 Z1626 64),Z6084,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2584 u58 58),Z7043,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4443 u96 96) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u69 69),(R Z5437 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u108 Z1855 108),Z6380,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7252,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4832 u76 76) u96 96),Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5589 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),(R Z6712 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R (R Z7472 u99 99) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z679,(R Z4983 u96 96),Z679,Z679⟩,⟨Z1407,(R Z5754 u112 112),Z1407,Z1407⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6856 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3530,Z7762,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5342 u96 96),Z917,Z917⟩,⟨Z1730,Z6160,Z1730,Z1730⟩,⟨Z2657,Z7077,Z2657,Z2657⟩⟩,⟨⟨Z334,(R Z4706 u127 127),Z334,Z334⟩,⟨Z1116,Z5473,Z1116,Z1116⟩,⟨Z1899,Z6460,Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z7297,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,(R Z4863 u76 76),Z514,Z514⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5618 u96 96) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7549 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z700,Z5017,Z700,Z700⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5819 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3574,Z7790,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5381 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1755,Z6236,Z1755,Z1755⟩,⟨Z2735,(R Z7130 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4769 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R Z5513 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6532,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,(R (R (R Z4888 u76 76) u112 112) u127 127),Z557,Z557⟩,⟨Z1349,(R Z5643 u96 96),Z1349,Z1349⟩,⟨(R (R Z2161 u46 46) u58 58),Z6781,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,(R Z7603 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z761,(R Z5053 u127 127),Z761,Z761⟩,⟨(R u126 Z1533 126),(R Z5871 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2427,Z6922,Z2427,Z2427⟩,⟨Z3620,(R (R Z7832 u99 99) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5242 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1590,Z6032,Z1590,Z1590⟩,⟨(R u121 Z2542 121),(R Z6990 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,(R (R Z4021 u76 76) u112 112),Z286,Z286⟩,⟨Z1049,(R Z5424 u112 112),Z1049,Z1049⟩,⟨Z1818,Z6320,Z1818,Z1818⟩,⟨(R Z2847 u56 56),Z7193,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4806 u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),Z5561,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1987 7),(R Z6644 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z3220 64),(R Z7454 u99 99),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4952,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1389,(R Z5724 u127 127),Z1389,Z1389⟩,⟨(R Z2241 u99 99),Z6840,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3489,(R Z7739 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨(R u84 Z894 84),(R Z5309 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),Z6104,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7055,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4467 u96 96) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R (R Z5442 u96 96) u127 127),Z1082,Z1082⟩,⟨(R (R Z1867 u99 99) u116 116),Z6408,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u57 Z2946 57),Z7262,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R Z4838 u76 76),Z485,Z485⟩,⟨(R u121 Z1274 121),(R Z5594 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z6717,Z2052,Z2052⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩,⟨⟨Z683,(R Z4987 u96 96),Z683,Z683⟩,⟨(R Z1419 u20 20),(R Z5782 u127 127),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2323,(R Z6863 u99 99),Z2323,Z2323⟩,⟨Z3546,Z7771,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5348 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1739,Z6180,Z1739,Z1739⟩,⟨(R (R Z2663 u99 99) u116 116),Z7084,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4737 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1126 u118 118),(R Z5488 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1911,Z6476,Z1911,Z1911⟩,⟨(R u121 Z2963 121),(R Z7305 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R (R Z4869 u76 76) u112 112),Z519,Z519⟩,⟨Z1325,(R Z5626 u96 96),Z1325,Z1325⟩,⟨(R u121 Z2115 121),Z6754,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨Z704,(R Z5028 u127 127),Z704,Z704⟩,⟨Z1478,(R Z5831 u127 127),Z1478,Z1478⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3583,(R (R Z7801 u99 99) u116 116),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5390 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1759,Z6252,Z1759,Z1759⟩,⟨(R (R Z2744 u54 54) u61 61),Z7137,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4777 u76 76) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),(R Z5517 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,Z6560,Z1954,Z1954⟩,⟨(R u121 Z3059 121),Z7414,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z569 u44 44),(R (R Z4897 u76 76) u127 127),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1364,(R (R Z5652 u96 96) u127 127),Z1364,Z1364⟩,⟨(R u108 Z2166 108),Z6785,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3433,(R Z7630 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z771,Z5200,Z771,Z771⟩,⟨(R u126 Z1545 126),Z5968,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6930 u116 116),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5261 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6048,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z6998,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,(R Z4319 u96 96),Z290,Z290⟩,⟨Z1058,Z5429,Z1058,Z1058⟩,⟨Z1824,Z6340,Z1824,Z1824⟩,⟨(R u120 Z2852 120),Z7199,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z452,(R (R Z4819 u76 76) u112 112),Z452,Z452⟩,⟨(R u120 Z1224 120),(R Z5568 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1995 7),Z6664,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7459 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z652,(R Z4966 u96 96),Z652,Z652⟩,⟨Z1393,(R Z5733 u112 112),Z1393,Z1393⟩,⟨(R u108 Z2282 108),(R Z6846 u116 116),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3501,(R Z7746 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),(R Z5320 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),Z6120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7061 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4619 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5455,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,(R Z6424 u99 99),Z1879,Z1879⟩,⟨(R u121 Z2950 121),Z7267,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4847 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5606 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u56 56),Z6731,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3339,(R Z7515 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z689,Z4994,Z689,Z689⟩,⟨(R u84 Z1435 84),(R Z5796 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z6868 u99 99),Z2336,Z2336⟩,⟨Z3551,(R Z7776 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5356 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1744,Z6196,Z1744,Z1744⟩,⟨Z2669,Z7092,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z342 7),(R Z4742 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5499,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1921 u69 69),Z6496,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7353,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4875 u76 76) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1336,(R (R Z5631 u96 96) u127 127),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6759,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,Z7591,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z5036 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1485,(R Z5839 u112 112),Z1485,Z1485⟩,⟨Z2404,(R Z6894 u99 99),Z2404,Z2404⟩,⟨Z3591,(R Z7818 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3833,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5401 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1763,(R Z6268 u99 99),Z1763,Z1763⟩,⟨Z2764,(R Z7143 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4787 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R Z5525 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1961,Z6580,Z1961,Z1961⟩,⟨(R u64 Z3089 64),Z7431,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z609,Z4927,Z609,Z609⟩,⟨Z1372,(R Z5679 u127 127),Z1372,Z1372⟩,⟨Z2187,(R Z6791 u116 116),Z2187,Z2187⟩,⟨Z3446,Z7647,Z3446,Z3446⟩⟩,⟨⟨Z779,(R Z5215 u112 112),Z779,Z779⟩,⟨Z1554,Z5984,Z1554,Z1554⟩,⟨Z2463,Z6938,Z2463,Z2463⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5287,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,Z6064,Z1614,Z1614⟩,⟨Z2570,(R Z7019 u99 99),Z2570,Z2570⟩⟩,⟨⟨(R Z295 u69 69),Z4407,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1070 u69 69),(R Z5433 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1831,Z6356,Z1831,Z1831⟩,⟨(R u120 Z2858 120),Z7224,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z459,(R (R Z4827 u76 76) u96 96),Z459,Z459⟩,⟨(R u57 Z1242 57),Z5577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),(R Z6684 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7466 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z663,(R Z4979 u96 96),Z663,Z663⟩,⟨Z1398,(R Z5746 u127 127),Z1398,Z1398⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6851,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3517,(R Z7753 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),(R Z5333 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z6136,Z1723,Z1723⟩,⟨Z2625,Z7072,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z328 71),(R Z4655 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1107,Z5460,Z1107,Z1107⟩,⟨Z1893,(R Z6444 u116 116),Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7277 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R (R Z4858 u76 76) u127 127),Z493,Z493⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5610 u96 96) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u120 Z2072 120),Z6738,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3355,Z7531,Z3355,Z3355⟩⟩,⟨⟨Z693,Z5013,Z693,Z693⟩,⟨Z1459,(R Z5810 u127 127),Z1459,Z1459⟩,⟨Z2345,(R Z6876 u116 116),Z2345,Z2345⟩,⟨Z3568,(R Z7781 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z5375 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1751,Z6216,Z1751,Z1751⟩,⟨(R Z2690 u20 20),Z7120,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4746 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),(R Z5509 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6512,Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z7367,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z549,(R (R Z4883 u76 76) u112 112),Z549,Z549⟩,⟨Z1340,(R (R Z5636 u96 96) u112 112),Z1340,Z1340⟩,⟨Z2136,(R Z6772 u99 99),Z2136,Z2136⟩,⟨Z3413,Z7596,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5041 u112 112) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1496,(R (R Z5849 u112 112) u127 127),Z1496,Z1496⟩,⟨Z2420,(R Z6899 u116 116),Z2420,Z2420⟩,⟨Z3609,(R (R Z7825 u99 99) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5413,Z1023,Z1023⟩,⟨Z1773,(R Z6288 u116 116),Z1773,Z1773⟩,⟨(R Z2770 u118 118),(R Z7161 u116 116),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4794 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,Z5538,Z1177,Z1177⟩,⟨(R Z1973 u118 118),Z6600,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7444,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z621,(R Z4939 u96 96),Z621,Z621⟩,⟨Z1378,(R Z5688 u112 112),Z1378,Z1378⟩,⟨(R Z2212 u44 44),Z6808,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3454,Z7692,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5227,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1566,Z6000,Z1566,Z1566⟩,⟨Z2507,Z6943,Z2507,Z2507⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39521 ok39521)
