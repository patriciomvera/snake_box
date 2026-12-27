import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s39239 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 86322065875085) (lf 1035922479140667432) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609417) (lf 1035930175722225722) (lf 15369609417) (lf 15369609417)) (node (lf 8121016361) (lf 7305703363693911605260) (lf 8121016361) (lf 8121016361))) (node (node (lf 900803498022609030) (lf 1105972) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 55528894308389) (lf 116556688949288) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314800843) (lf 1053962166686400576) (lf 129207314800843) (lf 129207314800843)) (node (lf 991349) (lf 7674638250666331865110) (lf 991349) (lf 991349))) (node (node (lf 11879587985) (lf 702645112806801432) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 8412697176895033917484) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 8412697198885266473044) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7969885243834116915238) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 1053928081825628188) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968320663) (lf 126450683002932) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 8190984947447971807240) (lf 6241869901) (lf 6241869901)) (lf 3342663))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 6375596055) (lf 837769590141796392) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 116560715481146) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 7674521155976508391444) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049477) (lf 981886979388424203) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811084653856798556166) (lf 1053967664244621352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285802504204) (lf 918844283200045128) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1693419988264583256) (lf 6051252716781923729434) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 94566456688684) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 119855223881814) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 972881985465417790) (lf 3277089) (lf 3277089))) (node (node (lf 119307280507017) (lf 10469507100) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414197357163462682) (lf 125352379449396) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610177917086) (lf 6494001586253917896712) (lf 122610177917086) (lf 122610177917086)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 9060220968) (lf 11074084997) (lf 11074084997)) (node (lf 35736342732817) (lf 1026922976333217832) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436416071) (lf 128655343566906) (lf 5436416071) (lf 5436416071)) (node (lf 13503584176538181550126) (lf 8781388850795878055956) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 109959619084299) (lf 647199) (lf 647199)) (node (lf 2751782921) (lf 7379517379178834346028) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 13422755912) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 7969786161343779700768) (lf 3187075) (lf 3187075))) (node (node (lf 117108525703317) (lf 8486457120597125791768) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 109955995140148) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865737) (lf 8486529214475047567450) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309873) (lf 7969903275824812474438) (lf 3309873) (lf 3309873))) (node (node (lf 7969822190145161576584) (lf 954848890963263516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 96114251527134608588390430) (lf 12214337590) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 8191291192222633558024) (lf 15772442819) (lf 15772442819)) (lf 3211615))) (node (node (node (lf 1122313) (lf 900814488306286603) (lf 1122313) (lf 1122313)) (node (lf 6644080675) (lf 1035937872303685672) (lf 6644080675) (lf 6644080675)) (node (lf 14027399305) (lf 109959619084352) (lf 14027399305) (lf 14027399305)) (node (lf 974947) (lf 5903651740395191353366) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 15704342539) (lf 2214731789) (lf 2214731789)) (node (lf 128655344107682) (lf 900814491930394668) (lf 128655344107682) (lf 128655344107682)) (node (lf 1513254010252492816) (lf 125358016593996) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 84023517438318590189256710) (lf 1026906483658653724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 112155958018100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 15704506474) (lf 52232909840411) (lf 52232909840411)) (lf 3506491)) (node (node (lf 120409073868947) (lf 1026906485403975708) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630403) (lf 1026920777310191670) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 6493929530858903093260) (lf 131407143526567) (lf 131407143526567)) (lf 3506539)))) (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 87971467575436) (lf 102258474123304) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369576581) (lf 8043681238323460374586) (lf 15369576581) (lf 15369576581)) (node (lf 6778593321) (lf 999900281742016524) (lf 6778593321) (lf 6778593321))) (node (node (lf 1155085) (lf 126452897726516) (lf 1155085) (lf 1155085)) (node (lf 125905692565637) (lf 8053768232) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053962173398221003) (lf 15435874368) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2023543) (lf 972878684648833046) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 83568655400984) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 125355869110316) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076821) (lf 126458065109076) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 819740898383806492) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 14630469684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 7969660047360073564168) (lf 6241755165) (lf 6241755165)) (lf 3342667))) (node (node (node (lf 1597587) (lf 83571943735320) (lf 1597587) (lf 1597587)) (node (lf 12819112095) (lf 981884780365135912) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 954865384040333370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 7305604288900155785236) (lf 7315742797) (lf 7315742797))) (node (node (lf 774704907479523460) (lf 102263642062906) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875298467) (lf 128650914381864) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027432077) (lf 954873080219074632) (lf 14027432077) (lf 14027432077)) (node (lf 1007675) (lf 7969714100451206758426) (lf 1007675) (lf 1007675))) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 12214255668) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426780905495) (lf 983126) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162407) (lf 972886383511928902) (lf 3162407) (lf 3162407))) (node (node (lf 119307817394325) (lf 109961632350236) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 128650914381876) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 828759097586614280) (lf 6913040483) (lf 6913040483)) (lf 3424599))) (node (node (node (lf 1155205) (lf 119852807553035) (lf 1155205) (lf 1155205)) (node (lf 10625612834976808763408) (lf 109955995140136) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4899528713) (lf 1026922978078392378) (lf 4899528713) (lf 4899528713)) (node (lf 16040943791) (lf 7305703368091958116372) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (node (lf 3288670217) (lf 8486340038001930223660) (lf 3288670217) (lf 3288670217)) (node (lf 16040730831) (lf 1035937873511891016) (lf 16040730831) (lf 16040730831)) (node (lf 3260675) (lf 7453376406470775062560) (lf 3260675) (lf 3260675))) (node (node (lf 7822122132367603810436) (lf 1035911484024733720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 125351036977204) (lf 12550824099) (lf 12550824099)) (node (lf 12691760790363645214744) (lf 1035947769519194202) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3424565) (lf 8781650087062056714310) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 1053928081825906716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015844192430) (lf 7822320307239519846454) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604257418382426148) (lf 5903624713299868942348) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 11543830572) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351843) (lf 112155958018088) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 112158239719488) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 7674539171474529533974) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 1032199) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416805) (lf 8412634126500250615852) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027432137) (lf 13691240524) (lf 14027432137) (lf 14027432137)) (node (lf 3260685) (lf 972878685588357156) (lf 3260685) (lf 3260685))) (node (node (lf 87421443301523) (lf 774704901304713244) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 1053954470104891444) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 1053967665586847844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309887)) (node (node (lf 981886983952621714) (lf 85770363666460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624729795) (lf 981884782781349942) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 7969669056758351577100) (lf 131407143297191) (lf 131407143297191)) (lf 3260783)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 2214846491) (lf 5771788328) (lf 2214846491) (lf 2214846491)) (node (lf 15369674885) (lf 8633977048683239768122) (lf 15369674885) (lf 15369674885)) (node (lf 61030211084363) (lf 8191264172823892541452) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017446539126980612) (lf 837769590141796363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125355399856260) (lf 119854821228584) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162635) (lf 125352782102592) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147447) (lf 7674701301061115166742) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 94568200896536) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 11543756844) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879316) (lf 8634103163766457532500) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929301) (lf 819740902141902876) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515702) (lf 119854821228596) (lf 1515702) (lf 1515702)) (node (lf 69825364451359) (lf 6125039683181291503624) (lf 69825364451359) (lf 69825364451359)) (lf 3178833))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 14966579355) (lf 1053942375476805672) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 102263037804602) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 6051252713483388846100) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 126452897726528) (lf 253969) (lf 253969)) (node (lf 1035927981061849222) (lf 94562295382060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1026930672914841672) (lf 5436465223) (lf 5436465223)) (node (lf 893021) (lf 855785094605422618) (lf 893021) (lf 893021))) (node (node (lf 46732801155093) (lf 10201071640) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681310224) (lf 900822184887795764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038389123694614) (lf 126451891093590) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326247) (lf 999910180299456586) (lf 3326247) (lf 3326247))) (node (node (lf 101715631349897) (lf 8633995046589074866204) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211743) (lf 7379535399074901999670) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459491) (lf 972878683709308936) (lf 7181459491) (lf 7181459491)) (lf 3277145))) (node (node (node (lf 73735) (lf 125351036780555) (lf 73735) (lf 73735)) (node (lf 725166411895472272) (lf 125351036977192) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5973286921) (lf 1053944575440011322) (lf 5973286921) (lf 5973286921)) (node (lf 1076488969238724782) (lf 999900282278887444) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (node (lf 15772000419) (lf 1026915279751872556) (lf 15772000419) (lf 15772000419)) (node (lf 14966972615) (lf 8412670172889455689804) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 7969903254934091546656) (lf 3514795) (lf 3514795))) (node (node (lf 954848893111279748) (lf 126454038577176) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1387172460461703204) (lf 8456241204) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 119311240331416) (lf 126459138850916) (lf 119311240331416) (lf 119311240331416)) (node (lf 3359031) (lf 8781650096957661364312) (lf 3359031) (lf 3359031))) (node (node (lf 102815008792731) (lf 8634058096983858167836) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 900819989488533558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913024071) (lf 828743704692031500) (lf 6913024071) (lf 6913024071)) (lf 3539301))) (node (node (node (lf 79791760605869319544422404) (lf 102258474123275) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12013854883) (lf 112158239719464) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 116556286296128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111830139851395718072385586) (lf 7010483406417541988374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 9060728952) (lf 5436219409) (lf 5436219409)) (node (lf 11068532859376786243596) (lf 918828890439909420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1053954471044661324) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 6715326495144419672198) (lf 8412490002516081475612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 1026937269984591924) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 666609718919331852) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 15944730714125) (lf 94562295316520) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 12214796342) (lf 15235375299) (lf 15235375299)) (node (lf 1071983720075411622) (lf 7969687071156861091852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080595991) (lf 126450682724392) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696379524) (lf 8412634134196832010298) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 13355992209000642732106) (lf 5903633724897170210836) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 112709673787525) (lf 100064014286859) (lf 112709673787525) (lf 112709673787525)) (node (lf 56628003282983) (lf 15704342568) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140365) (lf 8456699968) (lf 51132727140365) (lf 51132727140365)) (node (lf 7986798679) (lf 7969903249436533407766) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 83570937200664) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1035922480349102124) (lf 12819226791) (lf 12819226791)) (node (lf 14564368533) (lf 116556689244244) (lf 14564368533) (lf 14564368533)) (node (lf 3522845) (lf 8191327243009885143088) (lf 3522845) (lf 3522845))) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 983092) (lf 1531963) (lf 1531963)) (node (lf 12913288357382577569822) (lf 6125057697579801018376) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3293521))) (node (node (node (lf 2483134469) (lf 3489988619) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843104918) (lf 900822184887795752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035941177416278150) (lf 981886981401952314) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826438291535) (lf 7674566191972782178324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 1035937874518523976) (lf 385035) (lf 385035)) (node (lf 22542605918217) (lf 11543150636) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 981894677983346760) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902529086) (lf 7969732118148251156512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 1035930175722176564) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 126458467762266) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522861) (lf 1071978769453793374) (lf 3522861) (lf 3522861))) (node (node (lf 6789122479188201341064) (lf 116558702215196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576148527) (lf 8486340043499488362550) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603)) (lf 3473755))) (node (node (node (lf 1122439) (lf 94561490010123) (lf 1122439) (lf 1122439)) (node (lf 88521156264080) (lf 918844280247222312) (lf 88521156264080) (lf 88521156264080)) (node (lf 119311039013063) (lf 981894675969933376) (lf 119311039013063) (lf 119311039013063)) (node (lf 1712305) (lf 7969930269934786052116) (lf 1712305) (lf 1712305))) (node (node (lf 1695919) (lf 15301640203) (lf 1695919) (lf 1695919)) (node (lf 15772115107) (lf 109962706092076) (lf 15772115107) (lf 15772115107)) (node (lf 1712209) (lf 13690912844) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 8781623044573571514400) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 85765396955164) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1026930672914726964) (lf 1499191) (lf 1499191)) (node (lf 52233044189267) (lf 128658296356966) (lf 52233044189267) (lf 52233044189267)) (lf 3359035)) (node (node (lf 120409073885339) (lf 10469965852) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 8412670160794827784246) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 7674512144379207122956) (lf 61029808365639) (lf 61029808365639)) (lf 3359083))) (node (node (node (lf 684626317392527492) (lf 112155286732811) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351717) (lf 1026937269984591912) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8053768256) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 8043483061248158040088) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 954857687056285740) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1035944469373567060) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 972878685722574886) (lf 3178773) (lf 3178773))) (node (node (lf 819742003734659206) (lf 954848888547082268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 116556688949300) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 118759604838488) (lf 122060489179290) (lf 122060489179290)) (lf 3211591)) (node (node (lf 10477894764999764770828) (lf 94563771711528) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295867587) (lf 1035927978309894198) (lf 14295867587) (lf 14295867587)) (node (lf 8121016421) (lf 7969714092754625363980) (lf 8121016421) (lf 8121016421)) (lf 3506547))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 88521223348365) (lf 1053936877918584872) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758963845) (lf 102262634971194) (lf 13758963845) (lf 13758963845)) (node (lf 6912811049) (lf 7969786150348663422988) (lf 6912811049) (lf 6912811049))) (node (node (lf 106507) (lf 425995) (lf 106507) (lf 106507)) (node (lf 55528894341157) (lf 119852807929896) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 119854821228608) (lf 129207314768067) (lf 129207314768067)) (node (lf 958565) (lf 8191147084731138834454) (lf 958565) (lf 958565))) (node (node (lf 14027071633) (lf 702645113209454616) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 8486484153190006341676) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8486484175180238897236) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 8191246172719034187814) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 85769960456220) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 128649974693940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 6124985639985762959368) (lf 6241869853) (lf 6241869853)) (lf 3162443))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 6375858207) (lf 100059853537320) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 8412670162993851039802) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442827) (lf 7969669061156398088212) (lf 15772442827) (lf 15772442827))) (node (node (lf 112710479093893) (lf 1026922976333217803) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120682653817520134) (lf 125352379449384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027432139) (lf 116561655005256) (lf 14027432139) (lf 14027432139)) (node (lf 1040507) (lf 7010483408616565243930) (lf 1040507) (lf 1040507))) (node (node (lf 12013756563) (lf 819738703521300504) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 100059853537332) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470487) (lf 15301640278) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326241) (lf 999903583229689918) (lf 3326241) (lf 3326241))) (node (node (lf 119309428007063) (lf 1026906483658850332) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819325107) (lf 125352782102580) (lf 12819325107) (lf 12819325107)) (node (lf 14966964382) (lf 828753600028393480) (lf 14966964382) (lf 14966964382)) (lf 3490133))) (node (node (node (lf 1122437) (lf 109960223064104) (lf 1122437) (lf 1122437)) (node (lf 87045020344130017658339344) (lf 1053944574500093992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453641) (lf 12483231802) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361574202983892762670) (lf 6494001592850987663380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 13691314252) (lf 647215) (lf 647215)) (node (lf 26940786647049) (lf 100067101294636) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 13422805064) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 972878685319921696) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 954846691940007960) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 112155286831156) (lf 12550856883) (lf 12550856883)) (node (lf 48933972287513) (lf 8634103167064992415834) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326257) (lf 7969930297422576746566) (lf 3326257) (lf 3326257))) (node (node (lf 7969822190145161560200) (lf 981870486714236956) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911309487) (lf 1035927976698970166) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 8191327221019652587528) (lf 1876069) (lf 1876069)) (lf 3277151))) (node (node (node (lf 40133852209157) (lf 918828887084204043) (lf 40133852209157) (lf 40133852209157)) (node (lf 3422871587) (lf 109959216431144) (lf 3422871587) (lf 3422871587)) (node (lf 14564270217) (lf 954875276826345536) (lf 14564270217) (lf 14564270217)) (node (lf 974931) (lf 6493947550754970746902) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 983047) (lf 3288473613) (lf 3288473613)) (node (lf 128655344124066) (lf 7822338316140471222316) (lf 128655344124066) (lf 128655344124066)) (node (lf 1513254010118275088) (lf 126457528238156) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 1053928081825529884) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 981896874993221684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1032312) (lf 50033349713947) (lf 50033349713947)) (lf 3522875)) (node (node (lf 837756402579759250) (lf 8634112140179386712092) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1663171) (lf 100064014549046) (lf 1663171) (lf 1663171)) (node (lf 127008828350631) (lf 828744804203675660) (lf 127008828350631) (lf 127008828350631)) (lf 3539307)))) (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 86321998758028) (lf 4295393320) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369674957) (lf 109963645616186) (lf 15369674957) (lf 15369674957)) (node (lf 8120770601) (lf 7453376395475658784780) (lf 8120770601) (lf 8120770601))) (node (node (lf 42334217805837) (lf 128651921014836) (lf 42334217805837) (lf 42334217805837)) (node (lf 94569074278532) (lf 8456421416) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173263995074) (lf 15704342592) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523817079) (lf 999900282413105174) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 10200875032) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 126455380754476) (lf 1450159) (lf 1450159)) (node (lf 12544308438262711230546) (lf 128657088397396) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3162395) (lf 891813893100847152) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 7379517370382741323804) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651826838) (lf 1026940568519524404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (lf 3391821))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 14966595743) (lf 12214255656) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 12482953274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 7674539170375017906196) (lf 7315742765) (lf 7315742765))) (node (node (lf 918820095555379332) (lf 102263037575179) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875364007) (lf 128651317035048) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 954873080621727816) (lf 114362968260748) (lf 114362968260748)) (node (lf 1007725) (lf 8191075029336124031002) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 837753102030815256) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 1026920777309929524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 1032278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 999907981276201030) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 8633977032190565351452) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738356244535) (lf 128651317035060) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 855785093397463048) (lf 7181475939) (lf 7181475939)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 327687) (lf 11074183301) (lf 11074183301)) (node (lf 88521357631641) (lf 5771886632) (lf 88521357631641) (lf 88521357631641)) (node (lf 5973352521) (lf 8634112156672061128762) (lf 5973352521) (lf 5973352521)) (node (lf 16040911055) (lf 7969786154746709934100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433745) (lf 1026937269984591883) (lf 1433745) (lf 1433745)) (node (lf 12550791341) (lf 837764096744439852) (lf 12550791341) (lf 12550791341)) (node (lf 13893198023) (lf 1053952272021405768) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163))) (node (node (lf 954848893111279762) (lf 83570937479192) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 126450682822708) (lf 12550824083) (lf 12550824083)) (node (lf 119311307448473) (lf 1053962167626055770) (lf 119311307448473) (lf 119311307448473)) (node (lf 3473717) (lf 8191291228506517274698) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 85769960734748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192414) (lf 109963377180726) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789605) (lf 6051198665889813790732) (lf 15369789605) (lf 15369789605)) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 11543085067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013838499) (lf 13690830888) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 116554004594752) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 7969687076654419230742) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 1106046) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510409228) (lf 8486421102795223040044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027432081) (lf 8634103159368411021388) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 999900283352629284) (lf 3326221) (lf 3326221))) (node (node (lf 100615582834835) (lf 7527046286976412385308) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 112158239719476) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825607806998102042) (lf 126452293894246) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 1286173) (lf 94561490010152) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 125356540198966) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 6051225687487578062860) (lf 135805189808295) (lf 135805189808295)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 2214846487) (lf 119852807651368) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964864194) (lf 900822188109135930) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 61030076801099) (lf 8191291194421656813580) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017453136398098442) (lf 900819990092513334) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1026915284114751620) (lf 119855223881768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 126451891093568) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 7969849206241004863510) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 837753097467363352) (lf 1812127763) (lf 1812127763)) (node (lf 1433767) (lf 8634103141776224976940) (lf 1433767) (lf 1433767)) (node (lf 12544308438262711230484) (lf 1026937271326900308) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3326235) (lf 7969849220534656024624) (lf 3326235) (lf 3326235))) (node (node (lf 84122774184073) (lf 819740902544556060) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416630936) (lf 15301640244) (lf 12416630936) (lf 12416630936)) (node (lf 69825364418639) (lf 6493974564656153624584) (lf 69825364418639) (lf 69825364418639)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (node (lf 12819095703) (lf 100063611633704) (lf 12819095703) (lf 12819095703)) (node (lf 927851487757353094) (lf 119859250413626) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 828750302298767380) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 9060679744) (lf 385041) (lf 385041)) (node (lf 1035927981531652230) (lf 900814488306352172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 119860189937736) (lf 6376005711) (lf 6376005711)) (node (lf 1711434936395595868) (lf 972878684917268506) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801187861) (lf 83570937298968) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 954865381221548084) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 128650914381910) (lf 1777753) (lf 1777753)) (node (lf 3375405) (lf 972891881070067792) (lf 3375405) (lf 3375405))) (node (node (lf 119307817394313) (lf 918820093944234012) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956087) (lf 8043618185729653817398) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (lf 3359067))) (node (node (node (lf 188423) (lf 126452897726504) (lf 188423) (lf 188423)) (node (lf 88521290514584) (lf 126450682822696) (lf 88521290514584) (lf 88521290514584)) (node (lf 14027399367) (lf 1053944575842664506) (lf 14027399367) (lf 14027399367)) (node (lf 1958097) (lf 7453376399873705295892) (lf 1958097) (lf 1958097))) (node (node (lf 1695879) (lf 14630469643) (lf 1695879) (lf 1695879)) (node (lf 15772115117) (lf 94566053576748) (lf 15772115117) (lf 15772115117)) (node (lf 16040714439) (lf 8486457149184428113996) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 10201530392) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703188) (lf 954873077803057204) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564262040) (lf 128658162139236) (lf 14564262040) (lf 14564262040)) (lf 3408183)) (node (node (lf 120407194837147) (lf 125354795368476) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 112162400469046) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 7010429357724455305228) (lf 7449927751) (lf 7449927751)) (lf 3178857))) (node (node (node (lf 79791760605869320014209030) (lf 109955995041799) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15235080355) (lf 116554004594728) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 116556688949312) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 6862891440528599253016) (lf 9731940489) (lf 9731940489)) (node (lf 11879686309) (lf 116559775957036) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 1053954471447314508) (lf 5839167571) (lf 5839167571)) (node (lf 3260687) (lf 891813892429758502) (lf 3260687) (lf 3260687))) (node (node (lf 711652314142883974) (lf 774704905868115996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802102669463) (lf 1035944469373550644) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 101166076616740) (lf 120410684874907) (lf 120410684874907)) (lf 3522881)) (node (node (lf 18143888187405) (lf 900814488306286632) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758963907) (lf 12214845494) (lf 13758963907) (lf 13758963907)) (node (lf 1108012517094375590) (lf 6051252709085342334988) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 4228112411) (lf 128649974415400) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964814980) (lf 8633995063081749282874) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 13355992207901063921738) (lf 6493929535256949604372) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 95118293082253) (lf 900822189115768890) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540153895) (lf 983080) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986667575) (lf 7969930271034297679894) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 83571339853848) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 1035922480751755308) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 14630469718) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178785) (lf 891817192172601406) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349911) (lf 837755300651417628) (lf 101715631349911) (lf 101715631349911)) (node (lf 1414197357364863026) (lf 1032244) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 14967062734) (lf 6493992579054663139336) (lf 14967062734) (lf 14967062734)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 100059182333963) (lf 2483200005) (lf 2483200005)) (node (lf 1318945) (lf 102260353220648) (lf 1318945) (lf 1318945)) (node (lf 1035941177349128326) (lf 981886981804605498) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 7969714097152671875092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647179) (lf 1053952273028038728) (lf 647179) (lf 647179)) (node (lf 2751782949) (lf 1026915279751774252) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544902398014) (lf 6494001599448057430048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108257235091) (lf 900803496411463704) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 1053944574500094004) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 128657491050586) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178801) (lf 7674737351848366751806) (lf 3178801) (lf 3178801))) (node (node (lf 7969714099905612644488) (lf 8412670146501176623132) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705591) (lf 837769594302578742) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (lf 3490139))) (node (node (node (lf 1237127) (lf 819749693805658123) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 954873077803057192) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 13422362688) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973613744) (lf 8191291198819703324692) (lf 15973613744) (lf 15973613744))) (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266259734690) (lf 8486403088396713525292) (lf 102266259734690) (lf 102266259734690)) (node (lf 12396576851988690042896) (lf 112158239801420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227913) (lf 6494001601647080685604) (lf 3227913) (lf 3227913))) (node (node (lf 47832446984211) (lf 819740897712603164) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680279) (lf 109959216431156) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 15436021862) (lf 52233044189211) (lf 52233044189211)) (lf 3391803)) (node (node (lf 102815008776339) (lf 10470015004) (lf 102815008776339) (lf 102815008776339)) (node (lf 1597507) (lf 954863184614424630) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 7969660049559096819724) (lf 65428391780423) (lf 65428391780423)) (lf 3391851))) (node (node (node (lf 7379382255801213173892) (lf 116553870114827) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29140078338083) (lf 1035944469373550632) (lf 29140078338083) (lf 29140078338083)) (node (lf 129206375243971) (lf 14630469696) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 8191075027137100775446) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 85772107743256) (lf 10805715081) (lf 10805715081)) (node (lf 96768634421388) (lf 11543429164) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 1053958868151484500) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 999900283486847014) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 10469408796) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 119852807929908) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 5460866824533992112136) (lf 120410617757850) (lf 120410617757850)) (lf 3227975)) (node (node (lf 10478164980977407000588) (lf 981879282806915112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369609411) (lf 100064014827574) (lf 15369609411) (lf 15369609411)) (node (lf 6913040457) (lf 828752500785184780) (lf 6913040457) (lf 6913040457)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 94566053412904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369674953) (lf 7527172404258653405242) (lf 15369674953) (lf 15369674953)) (node (lf 8121000009) (lf 855785093665898508) (lf 8121000009) (lf 8121000009))) (node (node (lf 221195) (lf 125353386082356) (lf 221195) (lf 221195)) (node (lf 88255274378863047984037892) (lf 704552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982156300482) (lf 119855223881792) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 958549) (lf 909828289865531414) (lf 958549) (lf 958549))) (node (node (lf 14027202705) (lf 837753097467265048) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 8634058105779951190060) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 981901275455766612) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277079) (lf 8191327237512327004198) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 85770363109404) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 8053768244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 6493920521460625080328) (lf 6241820749) (lf 6241820749)) (lf 3195211))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 10805829787) (lf 918834384642424872) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 8634031091878768312378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 8191029990041315360788) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112711552835717) (lf 1035930177937129530) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952419553286) (lf 126451891093544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082829) (lf 8412670170690432434248) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007723) (lf 7305631313796454940698) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 837753097870065688) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 900819985864507444) (lf 35737416622121) (lf 35737416622121)) (node (lf 47834326425623) (lf 15435874390) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195173) (lf 1071961177267748926) (lf 3195173) (lf 3195173))) (node (node (lf 88520954912905) (lf 85769960554524) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325083) (lf 126451891093556) (lf 12819325083) (lf 12819325083)) (node (lf 122610177917086) (lf 7305658325498614562824) (lf 122610177917086) (lf 122610177917086)) (lf 3539285))) (node (node (node (lf 10000375941) (lf 112155286634507) (lf 10000375941) (lf 10000375941)) (node (lf 10625473221738958618640) (lf 102262634922024) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973286983) (lf 12483280954) (lf 5973286983) (lf 5973286983)) (node (lf 16040943847) (lf 828753600833699860) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 13690830859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670245) (lf 8412535047308448284716) (lf 3288670245) (lf 3288670245)) (node (lf 14027448519) (lf 8634103157169387765832) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 999900283084193824) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 10201251864) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 116553870213172) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1026940570264436826) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375413) (lf 8191291226307494019142) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 10469687324) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 100063611715638) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806309) (lf 5534689831825006821388) (lf 6778806309) (lf 6778806309)) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 954857684640038923) (lf 22541666230281) (lf 22541666230281)) (node (lf 6644097059) (lf 109959619084328) (lf 6644097059) (lf 6644097059)) (node (lf 119311039013001) (lf 13690830912) (lf 119311039013001) (lf 119311039013001)) (node (lf 974899) (lf 828747003898052630) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1106040) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 128656551526476) (lf 14027448525) (lf 14027448525)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279848181766) (lf 85769960357916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 13690830900) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1035953266674679908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162431)) (node (node (lf 981871590655615122) (lf 1053928082765594652) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1728707) (lf 119858981978166) (lf 1728707) (lf 1728707)) (node (lf 135805726941383) (lf 7010438364923710062604) (lf 135805726941383) (lf 135805726941383)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 87971467526284) (lf 112155286732840) (lf 87971467526284) (lf 87971467526284)) (node (lf 14295867525) (lf 8412616119798322495546) (lf 14295867525) (lf 14295867525)) (node (lf 1621351947657871400) (lf 8191246158425383026700) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 80999653353768227677749252) (lf 9060679732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125355869642914) (lf 14630469672) (lf 125355869642914) (lf 125355869642914)) (node (lf 1053962173398212802) (lf 983104) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147495) (lf 7305766419586253045782) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 83571339755544) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 128654404042796) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 14228062292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 100066027552796) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 1035947767908483124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 7305586267904576503816) (lf 69825364451415) (lf 69825364451415)) (lf 3457357))) (node (node (node (lf 873787397950718084) (lf 774704900767711243) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10671579287) (lf 1026920777309929512) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 1026922976333447226) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693645) (lf 7969687075554907602964) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 109960223064128) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 819750800901554310) (lf 8456699944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 981894675970048072) (lf 1695823) (lf 1695823)) (node (lf 1007709) (lf 828752501724708890) (lf 1007709) (lf 1007709))) (node (node (lf 29139004497941) (lf 954846689523925016) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 100063611633716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 1053967664244621398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260711) (lf 1071965575314260038) (lf 3260711) (lf 3260711))) (node (node (lf 119307280490633) (lf 900805695434719260) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823350956091) (lf 8456699956) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 891813890416492552) (lf 7181492323) (lf 7181492323)) (lf 3178841))) (node (node (node (lf 1220741) (lf 1105960) (lf 1220741) (lf 1220741)) (node (lf 88521223381137) (lf 119852807749672) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933703852041) (lf 1035930176930496570) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 936849887495585812) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695889) (lf 1106006) (lf 1695889) (lf 1695889)) (node (lf 15772016813) (lf 900814488306450476) (lf 15772016813) (lf 15772016813)) (node (lf 14966972619) (lf 109959619477576) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 8781541979780278698016) (lf 3350935) (lf 3350935))) (node (node (lf 954846693886673028) (lf 119856968712216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 837769598262853778) (lf 128649974513716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564360392) (lf 1053962168028708954) (lf 14564360392) (lf 14564360392)) (node (lf 3506485) (lf 8191327257303536304202) (lf 3506485) (lf 3506485))) (node (node (lf 85232590957989897410068490) (lf 119857237147676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844126878) (lf 8412616117599299239990) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369781412) (lf 6124985642184786214924) (lf 15369781412) (lf 15369781412)) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708683) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 1026932871938015272) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 14227767360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 125352782102539) (lf 3288604689) (lf 3288604689)) (node (lf 1351139265060642852) (lf 8633995055385167888428) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14027399313) (lf 1026932873280389196) (lf 14027399313) (lf 14027399313)) (node (lf 3162383) (lf 7969885242734605287460) (lf 3162383) (lf 3162383))) (node (node (lf 100615985504407) (lf 7822194192156302082076) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 112158642372660) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 128651317149802) (lf 122610245066955) (lf 122610245066955)) (lf 3375425)) (node (node (lf 18143888236565) (lf 819749693805658152) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 126456051843126) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846534) (lf 7305604284502109274124) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 4228128799) (lf 426024) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611940484) (lf 900822188511789114) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 109412288176133265261609034) (lf 8191327223218675843084) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017453136196747268) (lf 918834384642424843) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125355869642884) (lf 15301640232) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132458688525) (lf 126452293746752) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523800663) (lf 8191210135125922136086) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 10200973336) (lf 10134659219) (lf 10134659219)) (node (lf 1564847) (lf 1026915281094344748) (lf 1564847) (lf 1564847)) (node (lf 14564368595) (lf 1026937271729553492) (lf 14564368595) (lf 14564368595)) (node (lf 3391773) (lf 7674737344151785357360) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462613) (lf 837755296893321244) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416630936) (lf 15435874356) (lf 12416630936) (lf 12416630936)) (node (lf 69825364418591) (lf 828750301493461000) (lf 69825364418591) (lf 69825364418591)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 14966579351) (lf 100064014286888) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 8412697184591615311930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 7305631310497920057364) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 954873081225707592) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 918828887084269612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 8412697192288196706376) (lf 7449747535) (lf 7449747535)) (node (lf 69826438225983) (lf 999900282681540634) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 83571339952152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 12482723892) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 8456699990) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391789) (lf 999917876880851032) (lf 3391789) (lf 3391789))) (node (node (lf 119309428072601) (lf 954848888681562140) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956079) (lf 102266795671606) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772459235) (lf 7969849198544423469064) (lf 15772459235) (lf 15772459235)) (lf 3391835))) (node (node (node (lf 319495) (lf 9060728872) (lf 319495) (lf 319495)) (node (lf 88521290514576) (lf 8053588008) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564270279) (lf 102263038083130) (lf 14564270279) (lf 14564270279)) (node (lf 1958065) (lf 7674737328758622568468) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 1026940568519524363) (lf 1433759) (lf 1433759)) (node (lf 12550791331) (lf 94566456229932) (lf 12550791331) (lf 12550791331)) (node (lf 16040845519) (lf 8634031101774372962380) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 8191291205416773091360) (lf 3383707) (lf 3383707))) (node (node (lf 30238650343447) (lf 10201579544) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363716796102272647188) (lf 981894675969933364) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311240331416) (lf 15301804132) (lf 119311240331416) (lf 119311240331416)) (lf 3424567)) (node (node (lf 102814874558611) (lf 126454307012636) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 8412634131997808754742) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449927719) (lf 7305577262904345001996) (lf 7449927719) (lf 7449927719)) (lf 3211625))) (node (node (node (lf 110511187370117) (lf 109960223064116) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466531) (lf 981901273039798312) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 704576) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 7453205264187376533526) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 7526974227183351070744) (lf 10805715085) (lf 10805715085)) (node (lf 11879686285) (lf 8412670155297269645356) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 112158642733132) (lf 6107603027) (lf 6107603027)) (node (lf 3293455) (lf 909828290939273254) (lf 3293455) (lf 3293455))) (node (node (lf 819738705199775878) (lf 774704906270769180) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 1053958868151468084) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 101166210785318) (lf 122060489244874) (lf 122060489244874)) (lf 3547567)) (node (node (lf 51129505521685) (lf 918828887084204072) (lf 51129505521685) (lf 51129505521685)) (node (lf 14295834819) (lf 8634103147273783115830) (lf 14295834819) (lf 14295834819)) (node (lf 1108016365720617126) (lf 7305631306099873546252) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 6375596059) (lf 8053489704) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964864132) (lf 918836586618650682) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 13355992209000575549514) (lf 828744804740546580) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 112710479126669) (lf 918836583665713163) (lf 112710479126669) (lf 112710479126669)) (node (lf 56628540203047) (lf 1032232) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802504266) (lf 8412634141893413404744) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577781943) (lf 8191291199919214952470) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 6863008534118911098904) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1053936878858616876) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1026940568519524438) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211553) (lf 909831590682116158) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394327) (lf 837755301054070812) (lf 119307817394327) (lf 119307817394327)) (node (lf 11585104751532957909018) (lf 1035953265466703924) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610177917086) (lf 828752500516749320) (lf 122610177917086) (lf 122610177917086)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 102263641554984) (lf 9463472261) (lf 9463472261)) (node (lf 35736342749213) (lf 981886979388424232) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 125356808634426) (lf 1646665) (lf 1646665)) (node (lf 13503584176538450182222) (lf 8781370836397368541204) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 385031) (lf 109960223457352) (lf 385031) (lf 385031)) (node (lf 26940786663433) (lf 1053936877918650412) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544365527102) (lf 828753601639006240) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 102262634922036) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 14630715482) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211569) (lf 7969930293024530235454) (lf 3211569) (lf 3211569))) (node (node (lf 7969822190145161576596) (lf 8486457122796149047324) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672815) (lf 900819985864589366) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (lf 3539291))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 109956934729768) (lf 2617548835) (lf 2617548835)) (node (lf 119310502125705) (lf 1026930672914726976) (lf 119310502125705) (lf 119310502125705)) (node (lf 958515) (lf 8781587009179482718228) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 128654538801314) (lf 8633977040986658373676) (lf 128654538801314) (lf 128654538801314)) (node (lf 12396576851988690042896) (lf 119860458373196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681))) (node (node (lf 47832447049751) (lf 85766202261532) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 109959619084340) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278219) (lf 15436071014) (lf 51133398278219) (lf 51133398278219)) (lf 3440955)) (node (node (lf 120407194820755) (lf 8634103132980131954716) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 954863185017077814) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (lf 3441003))) (node (node (node (lf 900799099506311300) (lf 119852807651339) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 29140078370853) (lf 1053958868151468072) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 1026940568519524416) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 8486204919017992585240) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 94566053756972) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 116556286312532) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 1071957877524906022) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 1026906483658752028) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 704564) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 6124949611188743929864) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 88521223397525) (lf 11543085096) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674947) (lf 900822184887844922) (lf 15369674947) (lf 15369674947)) (node (lf 6913040425) (lf 6494001588452941152268) (lf 6913040425) (lf 6913040425)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 286725) (lf 286725)) (node (lf 87971467575444) (lf 100059182432296) (lf 87971467575444) (lf 87971467575444)) (node (lf 14295834757) (lf 7822320309438543102010) (lf 14295834757) (lf 14295834757)) (node (lf 8120999977) (lf 972878683977744396) (lf 8120999977) (lf 8120999977))) (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 125351037157416) (lf 125905692565667) (lf 125905692565667)) (node (lf 1053955576194228418) (lf 15301640256) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 958517) (lf 936849887629803542) (lf 958517) (lf 958517))) (node (node (lf 7674638256168252833928) (lf 900803493189976088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 981879285223211052) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 3293463) (lf 8781650069469870669862) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 6863008536317934354460) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 8456421428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 828743704423596040) (lf 6241820701) (lf 6241820701)) (lf 3293515))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 10805829783) (lf 954863182198259752) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 954865383637680186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742821) (lf 6051225691885624573972) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 1053944574500093963) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 126452293746728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 8486457146985404858440) (lf 13758980237) (lf 13758980237)) (node (lf 1007707) (lf 7674566195271317061658) (lf 1007707) (lf 1007707))) (node (node (lf 7748434236364146507923) (lf 7822257240352062128152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 954863182198259764) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 15704342614) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 936857586492899398) (lf 3309861) (lf 3309861))) (node (node (lf 101715631349909) (lf 85770363207708) (lf 101715631349909) (lf 101715631349909)) (node (lf 104466155454618) (lf 126452293746740) (lf 104466155454618) (lf 104466155454618)) (node (lf 1859683) (lf 8781397851398063046664) (lf 1859683) (lf 1859683)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 116553870016523) (lf 11074117765) (lf 11074117765)) (node (lf 10625612834976808796176) (lf 102263037575208) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964745) (lf 8634103149472806371386) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943823) (lf 8781397857995132813332) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 2751766537) (lf 102266124582956) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 1026930674257133640) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 7969849211738563002400) (lf 3252619) (lf 3252619))) (node (node (lf 702645114753925252) (lf 1026904284635775000) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282388627) (lf 524340) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 8634112174264247173210) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391797) (lf 8191327255104513048646) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 1026906483659030556) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 7527172402059630149686) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693605) (lf 5682263784414951669772) (lf 7315693605) (lf 7315693605)) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 981879282806915083) (lf 40133852274697) (lf 40133852274697)) (node (lf 11208532131) (lf 954875276826345512) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819656) (lf 1053954470104891456) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1007699) (lf 7010456384819777716246) (lf 1007699) (lf 1007699))) (node (node (lf 2214731785) (lf 983051) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 13691191372) (lf 14027448521) (lf 14027448521)) (node (lf 3244301) (lf 909828290805055524) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 85770363011100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1026932871938015284) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1053967665184194660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244351)) (node (node (lf 981886983952629915) (lf 1053928083168247836) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1859779) (lf 8412697182392592056374) (lf 1859779) (lf 1859779)) (node (lf 135805726941351) (lf 7674521151578461880332) (lf 135805726941351) (lf 135805726941351)) (lf 3244399)))) (node (node (node (node (lf 286731) (lf 3375485) (lf 286731) (lf 286731)) (node (lf 1302559) (lf 116553870114856) (lf 1302559) (lf 1302559)) (node (lf 15369609349) (lf 8486403096093294919738) (lf 15369609349) (lf 15369609349)) (node (lf 1925227) (lf 8781541968785162420236) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 8456142859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026915284114751620) (lf 1026940568519524392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1032256) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 7453340372176197894166) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 6862963498122637312024) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 11543707692) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623764) (lf 14228111444) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244315) (lf 972878686393663536) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 8412535038512355262492) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416630936) (lf 1053962166686400564) (lf 12416630936) (lf 12416630936)) (node (lf 69825364451407) (lf 7969669054559328321544) (lf 69825364451407) (lf 69825364451407)) (lf 3490125))) (node (node (node (lf 1089541) (lf 837755296490422283) (lf 1089541) (lf 1089541)) (node (lf 12819095707) (lf 1035927976698888232) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 102262635151418) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 8781343814799604269076) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828892453707908) (lf 524299) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1035923583015338118) (lf 819749693805723692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 13422477384) (lf 5436465227) (lf 5436465227)) (node (lf 958557) (lf 828753601236353050) (lf 958557) (lf 958557))) (node (node (lf 46731190542357) (lf 83568655597592) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 102258876825652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 125352782102614) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309863) (lf 972888582535184458) (lf 3309863) (lf 3309863))) (node (node (lf 119309428007061) (lf 112160655638556) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211759) (lf 837769590544482358) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 936849886690279432) (lf 7181459523) (lf 7181459523)) (lf 3227993))) (node (node (node (lf 1351813) (lf 327691) (lf 1351813) (lf 1351813)) (node (lf 725166411895472272) (lf 524328) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436416009) (lf 1035930177333149754) (lf 5436416009) (lf 5436416009)) (node (lf 131407411994831) (lf 972878684514615316) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302663) (lf 8456421387) (lf 1302663) (lf 1302663)) (node (lf 12550774947) (lf 11543248940) (lf 12550774947) (lf 12550774947)) (node (lf 16040714443) (lf 116561923440716) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 7674755349754201849888) (lf 3449251) (lf 3449251))) (node (node (lf 954848892909928580) (lf 125354526933016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140480991253) (lf 8053588020) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564360344) (lf 119855224127578) (lf 14564360344) (lf 14564360344)) (node (lf 3522869) (lf 8191327260602071187536) (lf 3522869) (lf 3522869))) (node (node (lf 87421711769747) (lf 8412697168098940895260) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015575691422) (lf 8633977046484216512566) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 100059182432267) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368227) (lf 1053954470104891432) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 1026937269984591936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 126452897923174) (lf 5436088337) (lf 5436088337)) (node (lf 1351139264859242508) (lf 918828890037256236) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 941365585509941392) (lf 1026932873683042380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 14227767348) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 666609718516678668) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 18143888236557) (lf 837764092583575592) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 128655075131446) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 7674539165976971395084) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (node (lf 6375612447) (lf 125351036878888) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649868420) (lf 112162668904506) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 13355992209000642732130) (lf 5682272796012252938260) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 95117487743109) (lf 12214255627) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368103) (lf 15435874344) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 128650914381888) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523800631) (lf 8191246163922941165590) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 1035911484024455192) (lf 10403094675) (lf 10403094675)) (node (lf 1958063) (lf 1026915281496997932) (lf 1958063) (lf 1958063)) (node (lf 14295916693) (lf 1053958869493825620) (lf 14295916693) (lf 14295916693)) (node (lf 3440925) (lf 7969930285327948841008) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507029) (lf 7822257242551085383708) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515672) (lf 15704342580) (lf 1515672) (lf 1515672)) (node (lf 12913148743045081579550) (lf 7969714090555602108424) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260753))) (node (node (node (lf 1409392645) (lf 9060122664) (lf 1409392645) (lf 1409392645)) (node (lf 14966841503) (lf 102258876825640) (lf 14966841503) (lf 14966841503)) (node (lf 1035937878814244998) (lf 8486484160886587736122) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 7453205263087864905748) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 13422878792) (lf 253963) (lf 253963)) (node (lf 26940786663461) (lf 94563771777068) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 8634058121173113978952) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544902529118) (lf 8191327230915257237530) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980732527781374738436) (lf 8043681219631762702360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 1026922976333217844) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 125358956118106) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457325) (lf 1071975470918910040) (lf 3457325) (lf 3457325))) (node (node (lf 119309428007049) (lf 8043735265026314502172) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823350956063) (lf 8412553067204515938358) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635)) (lf 3440987))) (node (node (node (lf 581639) (lf 8456044555) (lf 581639) (lf 581639)) (node (lf 88521290481808) (lf 8456241192) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512009) (lf 954873077803057216) (lf 13490512009) (lf 13490512009)) (node (lf 16040730801) (lf 8781541973183208931348) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (node (lf 15772115119) (lf 7527172396562072010796) (lf 15772115119) (lf 15772115119)) (node (lf 8781650092566125297862) (lf 954875279242330188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178761) (lf 8191327234213792120864) (lf 3178761) (lf 3178761))) (node (node (lf 47830836387863) (lf 774704900767809564) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387172460461588500) (lf 13422362676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 15301853284) (lf 1794139) (lf 1794139)) (lf 3522871)) (node (node (lf 120407060603027) (lf 128653330300956) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 116560447045686) (lf 175926223028256) (lf 175926223028256)) (node (lf 6912794663) (lf 7453151215494289850380) (lf 6912794663) (lf 6912794663)) (lf 3228009))) (node (node (node (lf 110511187435657) (lf 109955995041803) (lf 110511187435657) (lf 110511187435657)) (node (lf 1859747) (lf 14227767336) (lf 1859747) (lf 1859747)) (node (lf 129206509478091) (lf 125351037157440) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 702645110525100056) (lf 11879456909) (lf 11879456909)) (node (lf 11611185293) (lf 8634031084182186917932) (lf 11611185293) (lf 11611185293)) (node (lf 6107619411) (lf 14227783764) (lf 6107619411) (lf 6107619411)) (node (lf 3326223) (lf 936849888703545382) (lf 3326223) (lf 3326223))) (node (node (lf 819742003801809030) (lf 900805692213329948) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841239) (lf 116556286296116) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 101166210834470) (lf 122060489244826) (lf 122060489244826)) (lf 3162439)) (node (node (lf 51129505521677) (lf 954857684640038952) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369576643) (lf 1026920779055136822) (lf 15369576643) (lf 15369576643)) (node (lf 9076870067985174806694) (lf 7674566187574735667212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 4228112407) (lf 8456142888) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 918836587021303866) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 7010438369321756573716) (lf 16040943843) (lf 16040943843))) (node (node (lf 112711552868493) (lf 954865381221548043) (lf 112711552868493) (lf 112711552868493)) (node (lf 88858040197222780681601030) (lf 1035953265466703912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124504285601153036) (lf 8633995070778330677320) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577773750) (lf 8191327228716233981974) (lf 16577773750) (lf 16577773750))) (node (node (lf 12013723795) (lf 819738699360550936) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1053936879261270060) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1035947767908483158) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 936853188446388286) (lf 3244321) (lf 3244321))) (node (node (lf 101715094462601) (lf 918820090991345692) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414197357364863002) (lf 1053967664244621364) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 14967062686) (lf 8781388844198808289288) (lf 14967062686) (lf 14967062686)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 102258474024971) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732825) (lf 12482723880) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 126456320278586) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 7010501419716539875348) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 109960223506504) (lf 385055) (lf 385055)) (node (lf 3288670247) (lf 94566053478444) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 128656283091016) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 86321931657349) (lf 116558433779736) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959873587) (lf 102263037575220) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 14630764634) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244337) (lf 8191327250706466537534) (lf 3244337) (lf 3244337))) (node (node (lf 7969822186296669536392) (lf 8634031075386093895708) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 96111964126363120197550110) (lf 100061330014262) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 7969930263337716285448) (lf 15504007331) (lf 15504007331)) (lf 3162463))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 1630343) (lf 1630343)) (node (lf 3422855203) (lf 13422362664) (lf 3422855203) (lf 3422855203)) (node (lf 14564335817) (lf 109959216431168) (lf 14564335817) (lf 14564335817)) (node (lf 1007735) (lf 8191327227616722354196) (lf 1007735) (lf 1007735))) (node (node (lf 1140957193) (lf 15704580202) (lf 1140957193) (lf 1140957193)) (node (lf 128655344124076) (lf 900814491527741484) (lf 128655344124076) (lf 128655344124076)) (node (lf 1513254010252525584) (lf 8634058123372137234508) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3293449) (lf 8781397866791225835556) (lf 3293449) (lf 3293449))) (node (node (lf 84022336846697872777953286) (lf 10469310492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 954875276826345524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398212635) (lf 15704457322) (lf 51133398212635) (lf 51133398212635)) (lf 3473723)) (node (node (lf 120409073901723) (lf 1026906485001322524) (lf 120409073901723) (lf 120409073901723)) (node (lf 6644359235) (lf 12214517814) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 8781316788803793485836) (lf 131407143526599) (lf 131407143526599)) (lf 3457387))) (node (node (node (lf 900803497552822404) (lf 425991) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 55528357437477) (lf 116556286296104) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416439491) (lf 1035947767908483136) (lf 120410416439491) (lf 120410416439491)) (node (lf 135255098540210) (lf 7453277321781414592534) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940553) (lf 8633778871607937433624) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 119858310889516) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 119860995244116) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 7969849215037097885734) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1035913683047710748) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 125351037157428) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 6493884492663606050824) (lf 6241869909) (lf 6241869909)) (lf 3293511)) (node (node (lf 88521223397517) (lf 1026915279751708712) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295867593) (lf 12482773050) (lf 14295867593) (lf 14295867593)) (node (lf 8121016393) (lf 828753600296828940) (lf 8121016393) (lf 8121016393)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p39239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42de1ae872ea16b044c1ae904ea16700c404846f5818a1bd43e287ed0c81428e07484b7214542be257805107ba42ba858c051215f110c21250ad81d212f42eb90a2a157031437886db00dd1bde37b80c4a15301440c18160a14f0d6415650a58db61e52851c2c908921b1e02886c6a1431bb40624295852a0a823fac8130fea19c284fc3ad1441427602882b9006a01aa84dc6db0e7d426625484eea12f060c07382bd05fe1cba84ac3d30661405e35a86408e5f014481f87c50e5e0a7c0098007202d40fe02886df0e0e40fa817d02f0549424e81b870ea1230454848417580b605d2848c05b046a05ca3c0c76b0f011ca639480c4a11f011c17b908d84d20a2a377c6ef01893e3e06284e11f1e1bb2845d06b07b1422607b8336a10f414c121502784ce409a842c1a7072d420e02880df011a01b4840c6db0dcd41fe089815ea0030174800507d861e0f3283dc117041941e619383d8a0ef0eb41ea50758442087c7ff839d20e720843adc8130eb541c681b871ea0df1e6c3b586ea8867017c26283e1086541b607b82f9066d40ce07b82f9206541ae4018770a0d31acc4008813102140f606480cf20791a8634084f50a8a15fc35046d18da21e8a800c30d2001419e41087b590261ed2832c6330bdd2e0e2c68b829fdf1a441af82bf07a91d667f787589007201440150638dea03123cfc8130f3d4186343833d06a53fce1ea8ff30eb1417e19e835087a308bc1e8505d867e0eec1ce481d903e20747ff505b81f6066403c50598992036a82bc4d50b411b3607986cca09b1a1c826505580b608cc1b58170a09b0cf4826472b8ffa1caa829c71f0db71ff436d50518306090a827c053018a40d40b3504d86a209cc1ce504b903e1d6239ec10304ad1b96372873d06593ed601f8fb4a01320343724f7ba0120cb236ac6710d663dec3f946bb8daa1aea824c6810daa3ffa819c047015140be819872a8e531bb440586e28d9b00f405446cb8f02031436686f68d831ca439786c10d961b5c3bf902ea08f1bc406246c7818a1bb437886c10d8e1b5c3bd902fa05e01ba822c7fd0ef5410e39787c50efd41061ee8527085540fe035800502bd1cf6406873ca07b00fc03c503b8986036a81cd035018940c681880c4a06f1ff438150358e0640ce3fe86f0a0631bcc7d7815e8e831b2c3a0502f8012109237fc80b0dfd40b60bd8078a057014c01a80e7030640a60359007818a401c36b5027863201741b482ac8e231fac38850258502348a811c7770e35404e8098728a04308640af501f90161ca280ec05900f11c36406870ca03709a4171477790161dda80cc0c9066d1cb606286ed0d821c6c12247058e0a1fac396501782be01ac80ac6ff2027202c36b50118e3a1bee40686faa01f1b2c397500d90421f6e40987da852b1cbc06286cb0de90a36146801d0529402e08e81e8a013031439d900790161bb2802c0450151400e02e83192003099c156407f80b201fa7f3c05f07c210da7c5c02b0515203e0218f8a8eaf1ae436ac81d0daa0f2e40786b287930f2c06a83c88da71b4c3ab42739fce1d62138c27104e619fa350c50d0f461a84368c6d1100d3ffe34587489fb73f6c3ac4ffd90021d1e40987469ff71b043c884dc9ff3040c12a4ff7846e0f3406c85a29feb09b40164ff38daa1db27f8c6970d753fbe36a876d07ad3fb61eb83610eda1d4640f87509fd709340a082068e931a8c35d46cf8e920f5c36787709fd320747f3c81f0e893f961a98fa98d663ea43a44fe38d021a827f0c15906c11fde3fb86708f4320143d04fdf8f761f243b04fdd8f3a1ece40f87b29fb7207c3ff4fd982020cda3d3c81f0f4d3f5e1d3834905b91c5e38b8fd5900a1d227e9c277062e0b727e8c1590a593f3e18a82da9f9b0c4c16e4fcb8d2e0ecc1af4fc98d0a14d4279850a9f8f006c01484149f8b0e9c1348fc3862a0b727e0c05901fa01e27c6c3e91f193efe26583e9091936fe5338cd70c0e33426dbcdb71b7e11046dc4db7889611146db4fbd800e000417f82a11f770cb4394880b0e753ee606480cd0b391d9640587649f6f017c2194fb580b203ec0d2807a9f6700240028001096210fc290842302c23ec63be8faf8fd61c127d6c0d300593eae35987cd1f53201440a426d84d609b433f4fa780be132c2194fa5899a12327d1c4d501b53e8608d85049f3f08ac2ce4f9d895e137a7cdc029029d3e6607d8227033209420d8c0fb00b206c403c4f9781f601640d9846300f51efe40587be84b3064408a814884a7096406482529f2b035412a4f9380b203f403e4f918eee3e3e40587909f1b132c242424f8456093a7c3c3e31f0d167e262805f08a60f8421a459b8b3e035c2cd4f8b80b203fc230807c9f13016407f846100f53e1e25184c309093e16262845b08653e0e35983d51022204c3b74f818b021a9c23586291eff15947bec6b30f663dee40f880e9ef309bc16d47cb90261f2a7bbc6a70b0218c47bac2ed1ee71acc39b87f1102d3dc633e8675045a08bc1c34f6f8d4e160423585689edb17a47ab4f6b823604941034f698ffe3d9e40f881c9ecb1a04347853f0d413d8e09281e49ec319e433a85f30bda0c6c1564f5f8d021a443504f5d89fa13fc0164f5b8d021a8433283509eb31aa419f83ab07353d5e137831305693d5663a853b18b53d4e5ef853b1795) (ReplayFast.packedGroup 6 0xa4e33f826d005a16dc149516f843e0d740af41e783c6079c0928574a2db080c129516b88ca02021f6c45902ea0fb489051698aae16728b3c4c70b4545962ef85e50cfd0fb61b3837307d70fb41f5867ea027404c150507f86ba41fc382829ea2c742cc20a516188b23eda8afc72b053d4576809829ea2b712cc3e4515980b608cc06d5157a102023a8aac44d00da454e37091518f3613828a7c01b2039435602d90d4a29b0364277514b8aae07327d1c2371f45452632380daa28f1dac3985145822a05e28a1c245011e4506804871ca27f42cc20c513d8542005c212513b86fe0ddc33f513989a210ea89bc2ff0baa18fa7d1c31d1f4544d6046813522671bf43735131846641d2897d053048944b61f0912b89a23eda894c33d0735449e82f827307354496231807ea2470d641e35121898a3eda88fc3510e8e1dbc1ea511d898a13ba88dc3e11f6d44663e486f70dae1e0403791178012108a88ac51f048a41c40b0511385fe17547ddcfbb0541444609b81610dfe1be2887c52702cd44361f0843aa2171d0419851098b9e10ea883c6db00dd44162698438a2071b243a251018082407287fc4d301b543f618e83cc9f573eac2e450fb8f561fca87cc23302ed43de37f9020a1eb0e641e350db81f212a405650d786d605da865c6b3216b1dcc1eb50b387ce0f9433f50b1843a1f22856c06b202a4082854c4b509b9428e18e83cea1431d443a2509781f6069484ac03f2039420e08184eea0eb04540b946e58dca02321c5c18320410e0e1c186770715410e82184248de3017437850178982405a394c0830e510a5602a8294a05f015481746bb8d461aea7cdc04d1f35417604390a2a09b0bfc85646cb896e1b2a824c21920e91b0602b86c0a057084c8155041896613827f8c30121293d5618290b4903f12e4820481b8d46412240cc0832105205e7aa8c8c9027084c86d481180be432a406c2132151202e1099096900b12c485847fd810642ca3fbc6a920991fc6354905c8fdf1a8c7f8406f80a201ba035c05100d501c6028807080db0144036407380a201ca30ec6a50c39186635286188c371a9430d46178d4a185a30ac6a50c2915ae353856a8acb1a9c2b245c98d0617220e4c08503910a7e02a829e8123020c0484095810602520e5c0850395073604281cc884f015c213442580ae1092046c083011911be043846e8847015c211442b80ae10aa214c05708510a8e02a82a2854f015415342a180aa0a82152c0550549059e029816682c3014c0b0416380a6058a0b2c05302c9057e029815e88db021c236408f8106023a049c08301250d56343835486a71a1c1a943578d0e0d5a287c6850a1d144e34285128a231a14288450d8d0a14321a8c68706a111c604384708d6f1a8c35b439b8d520e6a2b4c6a70ad1159e353856687431aa41d0439f8d520e7a1cec6a90739142e342850a8d731a8c35c46bd8d461af203cc05b00f11fb60cd90d68fd720143fb47a9900a1ea23aac8050ea91f3640287cc8fcb204c408478b90261e2a39ac8130e691c5640987148d8b1ff436247d78ffa1f5a3d7c7fd0f5d1bf63fe86fc8f93202c85046bf90161afa3c1c80b0fc91dd640587828ee71dd43b947638eea1d8a3a7c7750e9d1ce63ba87388e331dd438c47bb8f921eea3d5c7c90f551e8e3e487a28f1f1f243c747df8fe21f7a3c6c7f10f191f3e3f887ce8d93207c36447d9903e1f623b5c76b0fdd1f1e3b587c68f371dac3cd47c58f8a1fb2393c7c50e4d1f0e3f587c28f631fac3d847218fd61c82361c80d0d851c9640687248d67206c359481590321aca408c8110d651fee40b86b28ff3205435946718ff619c23f9c7f90ce11b263f9867080331b2400c46c58d8a0062361c6c300311afe35f8018a10f039c0289086a043044c0299020a1db084487650f381e600f480e505f8d0e417a7c2c05f1f093db602e8f6c855b017415642b580ba0ad2158c05d05610abe02e82ae85670174159443580be10d20b8c05b02e105e602d817880f7016403d408180b202020b9c05b02e501f602c807c886f017c21b443980be10e27d3c3e91f4d3e4e0208f929f2f010c7cb4f5780ba3d5a82dc05b007a416a878c18f0489421e843806aa1df0b9414550ed810a04340f681c8a1d71d2c39bc7f10e6d43a6113817780b605da816c03d01e60164816507f843601541ae907ea1cf1e4426f443b80be10ea872d0370ecd438e11585a2a1c340fc3b4c7c50ed11e263b58788a1bf01047e04079807e01e2385c80b0e15437604180e305ce00e404650db821605f40af50d98462429a86bc05d044e0dbc0b850d5844e036a869c267052143460b58126a19f099c1474f8980863e22379c3170ca1158e02c804100f9157e2b1855f0da9031637980c4a19b01040d850cb820a432626280daa14f04144cac4c701b51ca63948090930f261c1d989948e07066402d81730036416a03cc19300f11bc602880c500a21bc43fe8703214e057a7fdc7770dad1bb60628ffb0dd91b2e02880870d9642ba863c70d0ef140be81780c4a18b041486050c38f2213823c2c80d0f09430618580daa17f014406286ed10161b5c0378007052942f619a80daa06b031481a81608ef7031437686f110161ff436b877b00da002421150bb81ee42e27c8cf9109c142e602e830d01b542d610d80852169)) (q (ReplayFast.packedGroup 6 0x582989c4a31f0e4c468f48414a61f129c05551bf89e61eae347852b0f5646fa986c1f301c2023a37ec1370dfa1c3a8a1c1f322854c2e472860b10994c261ae880aa60f0b9c048450f8f3e143a982c29f072705ec1ac8392a6071e6c26f53018e9e0d5a97fc68f1fc53ff67fe8352a5fb03a415e82ff0f9240d436b800500d54bee1ac83cea5f30adc96050e78f92439a97bc1d9257949e693c90609b5b113c6d652f590021d1c93a4f43889e11447a1426590021e7c289426384ca098c36452f38efa41147d79047001a0582978c5b30b994bbe18290b68beb1d1c1ab45f18bea19cc2f84ea58a3215326f6cded1d4a07c46fa4ded83e607b46f652ed8dfe057a975c68b0d6d4ba623e86248b4315c42d052e7875a3ffa972c3dd08d9490610c9240a5c720043a38350a26744cc09b5189802e001c8c4518fa31e023a970d09d0dae0a743e452df89e6142a88fc33b223d4b7684d832ca5b7034c06785a2a5b30ea41c6482b9056233429e88b6a5af36c40c28d8aa5ab05f46c54f499e92060c0c48e1c9e9338cc0bf8e6e9e0f0a9c38281669e073d2478185d31e0d3d262eb85d51e914b4e1d987ef07aa4b463b988269b2707641034d919b220afc6c94ebb85820b2475d52cf85e60cda6c2cd850582390a966d26720c14b2e15e82b91dc14b2602f805d258f16cc2f952c58dba1df42218423001201b2961c6210c4617b21dfc215077d4b0617f82948d831b041504fed8432086c7f652bf85c64af61a183a6a577097495cc3070541441e26d91070f294ade01e80f300f54ad60219124a567134c21a52b181ae03340ce8256a55f193c2dd85eca55b03340658650a557129c954c3e309094a9e0808254a54b0c0c07190468adf15bc0f452a384e20ab23c3c46f0c7e1f143c352a18ac2073294fc0530442418a94ec3f10cfd4a6e0c88172a533013420b841b0a32119a94bc30d05ea09bc16e5295824205e2949c21f02cd4a46079807ca4e749cc31f47b98fbe1ee2947c63109394a3601f807ea4d7198c332926aa51708a490951ef8b9a013c8f744a18c62022c3fd878d09414a2623b84aaa50f0fdc204802ca50b18bc13f832705e14a0e1d983d6815f012405752818d0e3ea2809d01300dd385e0978e168fe71fcc3d1850aa4ff18cc35c527d826249ee1a992798e9e20247f152778f9e1d2a93ac33b06a549ce3e29062a4e338c40f78dca9f533ea482f526f90021d1c82f4e1988d6159270bce171b8a07bc70c4fe18d363f82936c4f30a721432935c50d24d30d4c933c74f0f49499627d857a8ebf1f7c3af52638fbe185a8c5c4b7231549868d68616a4bf1aa43f2525d8d22497292dd25b06c149761b08fe324b71b4c4045259867a3f9292bc03100da42043fe52558d220cfc1a990a106c137be0f981ed1bdd494e8f5850aa4a307c46fc524f8626493613782aea49740540af5249861a490a923c0490159491613a82770cfd490e13382aea483044c81a523f860a088c823523d830e059291dc0f705ea02b291cc22f074a078a91bc6930d7148d608092338452036a918c101245f08ac06d522d86160bcc915c26905b5440607d9100a4530f5c3b787710e8e200c7ad5227808201ea40ec81d0ffd48962d585c8a2f345e421152239bb6061c6e25067a0ce159a910c10301ea376290fc0310926023a90ec56108d9486e025814ca433086408981c8a14b429426e5217a102023290ac0eb095e40d2909c31501b548467c38dd6a41f042c0898dc6a41b1b0c36c503580a640d2849c2190392424c0b0520b809e00b2904c0fb036601ea903c5bd240b1a7433f5203897e174c212520181b20334157801d00f947fe116811d02f147ce26591f2a073084c81c8164a3fb0e947e751fb81ee02b28fccfd50ee1163e2c786370d6d47de053820c82a3045c0f1414b82a2006c0a551f5862a0f3a8f9c3e90869107633685c88827104c00f841ca3e3012425391ef87c610528f6c33b0e9e0d428f5c7a3102947a627d851aa3cf161424f456b8b1a15aa8f2c3ad073d478e05381d90415477e34585b508fa15d48ef8624a3c318ac30cc3cb0fb218628efc6330b161ada8eec33b07660d828edc7fb0fbe186a8ecc6790b9a013c1f284148e671f6439951d783b2475623e857aa3a7162c7ff51d18eba3f5483051cf8b1615da8e6c537238214328e5c5b50c4947261d483a6a38f11f42ba51c583b215da8e1c5b9005947063d191bf900e3f8a8dec68b1fc546ee18a83cca37320047f151b78b7216dc01651b589f615d28d9c6750ae942f619990bca33f15fc8cf506ba0d60f5a8d8c1410a3507ee09981faa35f14dc83451ad8fbe1fea8d5c3a907ad197e359865f1fc546a619e83a0a34f09a416e51a5810e46828d1c8030fb941a68348fe28f6f1edc4018fe2a34316ac30d519f89ea15a21e8c315074a0f428cec0550efe41148079047001e0a828cdc08709761f228ccc0f501b5465e00d828aa32b0f8422a8fb6a283090c8a0808ca3270124055519180960a428c7d0090ef14636164918b87ba11248c4c4251ff601ba8c3c22b020626528c2c0530a4e207c7d88166a30700dc02980e122fe204c8c0c6ff0dc545fe0f9808c877f0c041e983bea2fb16ec312517b86020f4c8318769077d45e67fd806ca2ef00f40555175845a04740f151738ba618fa8b8c30f066d) (q (ReplayFast.packedGroup 6 0x38fa9edc3a127b30f8c24653d79a6e274c6aa8d23111713d444546ed81e21bb29e2d3c51a154f569c58c86a7a713cc44553d18c4e321a9e6c01f05214e5e9cd93c3172d0e869cb83a0a6934d240e053cb80460344171539788ea11e49e58885014e082c104857702364f3400e9397027e0b8c9e7c0d504ad4f369dd814d049647329e5c47908ea221405381d703a6473417193bb06164f2602782faa7874e2c5c953bfa35209cc82f51cd804609a485e82fa910b029c16581d9059e478c104857702364a4433a867d27320e9c945822904ae01740d3c3cf034e0e221d0c3a10aee19e42818885239a11e423493c31a164efc9e3c687278b4e2c683481d903a3f8a9e1c469271a103c9dd93c184d217328e6c3a1110a15dc33c84f1239a4f0c9e0461d8b5a18d430e53c3a77e1a14234938b1a46274c4458d54a78311a49c293bf8946406e253901aa39b0e842bb84f1172e473469353bb85c6034401651cd93ae357c445c133239922162bb85030cfa0e9c4458884a39b1a3c8e6488b859e0b2c4454ffd900216ac3fa488b88ea11e49cc868708d2222c01680db081e0f149dd938b1a0e274c6918beb1ffa35529ddcd0b1a4e275c6af8bef1ffb14dc7fe52f5a5ea3d7a7fec33b02663ff47af488b88d24c2c9dd888aa0d741ac7af48858aee0b3c2818b97273611e4234938b110a103c5c94885a73611a40168885080221d29ccc0c7013e4e629dec7eb0fb94e6e340868516ed4e3e11280da8743071423a8469094e4e6c8ba939f274a4e3c9df93bd27860e844cc89db278226829e1cc211a1e31b49e0d1a9075a1d6c3fb876f04f20f5418f82fa874304cc1d08133188631149e188010e8e1f6c9e053c38d163f8c29b8c2aa7830d4c93a866d06722ed430e838d0d3a4e529dfc469277e2d1c5cb8b3517362e641d6868b073e1d8c41386b90c6a2e542d984a320354efe9c28687277a4e2c61e8d072772274a9decd0b13ae31049dcc13307414e6e23c939b27724c2c9ddc401116d4ee616781e1081e00b29cdc2cf03c211d423c846911164e6a9dbc27906ad4ed6352868727161fe48ed8d0713a63f5433693b49117237c440888b11ad4ed60998352a073014c81c51db8d4a476a9d9c3ad0fed0e8619e91d107414e0635987fb0ec61f7c9c04875a61621d280dd01b0cb648b42e6501b8caa0c5c80d82fa8e2f1c5c1ab53b1837a118c0dc53af82664eaa9d6d18905f54eae28993a9a4ce0d5a45ad30b11692dd65b88b75274f1a0c9c5488b8d0e4e2a442c8852716222a9d2c26f06260b8a9d1c4590be14e8600e801b05c603540f1539f81960324171802703c54e7608b814ea7374e4c9ccc02d272f013c19a82faa72b30fc31a8c44a70b2e4c9bd9385172d4e4e16581df01b54e4683986b8a71f0c5491c822f0042036a9c6cb7116ea4dec9c2c68327094e2e35293858c4e4e129c4c50d270f19bc1a953858b56476a9c1c6a30d1641a29c0c61b0cda16ac1d08b36a6ff2cec8f28baaa6fb2d343138b48a6f71aa43528b3a8c331a9430c53798d461a945d553758d4a41a2983c22504a9441e07591068f0f12ec3c344a18b1212828c6c4b72319445610b911487db068c1f652c581d64b12952c08325490cc60788330a47f015491f50f181ce43c28c2c221230945ce25f9172a0ff0c1483f5113857e444a365c0eb0d9541263519048807300e498352a1843a4a8291ac30f2469424e0899092a2ff00dc8bf456b89ee15aa820c0ef20813fc60768ff0903f015c40f48198062206299cc23112d14c3607b9338a53700dc9865291844e4a6a912c6272449428e1d987ee9fa708dc851481380a6204a3fec0df0ff915be118856e9ef300f4948461f8c3e3f4a470c3131ef11cce9ba808310d6236439988e0a6cf4d9c9b880aca6ef0f8c243537590d60a0c46c53738912121c01583ef238a0b829b8c01d003e4dbe16e80d9090d4db62ee86c0a6d707642bc5369810a46a29b3c0cb019a0b740158486a6cb13549b1c31701b54d862689194a6bf0a0c177535d83b24d028d2c26705591cce177873323494d6e1a18384a4db04c49365359861a0aca8c4c02700360a423bdc77b000600448bc42a3a3120a8a9abc69d07124d5633d85f2a6a716d42e6535183064bba9a7c0e90d814d3633e8388a6974054036534982ee45140e146c1a3121b02928c79509c13aa6025814e9be337c49288ea8a68f1a6434786951ad53d0e34e85b30bd936de7a18db6a68b0bcc7e24f4388923d0a90bc031242d15be092856ea2ef03cc8bb534384d20a3a9a0c4fb0aed4cfe33f90b3267b16fc0164fcd84de3f3290bc0df242e01aa4b4c4cd0b4117062e0847b0c491f5e3eb933d12d20a044b8533d84fa09fc4be47d792ae258414189588fab040412b47d3806603a40354725861a0aba306c4b10bae171c12e860d0faa1f4c3eb87250eee407c3ca84250542002405982850c62137299dc30101e23e3a99cc2f5266f012405453358a7214fc6865333803e3eda998c53711994cbe19d86d4a573177495c532d83fe02aa995c4f10a154ca62bf84f50a154c9e35b8f691fc54be612e92f8a60709149818722a64b19142f853238ae207928a1c03701c2450a990c21301da40d298fc35907a145060709140a63b1e7c285531b8a0a19fa6f8c1f303da37c298cc1b90aa54c5e11093158a4e) (ReplayFast.packedGroup 6 0x34b49d389b1281a35b44f28cf11a661a8c099862d09e64f5a4d8d3a70d0e26c409989c91ada33c4351862d23d747ac28949c9a4d64e224d8c68713ca27244f389b10d1e1a8ca0c4d2d8f7a0e84a0384691a5a1a1ca0d940d1aa934b66b38d2d27a62772a0dc9d31aaa1a94343813324d641a43148ce0a83318b483452078686481aa05d40b0c31505e1f484cb090d5056a0591daa82715dca08c67d074d503e9d38d0aa81b14dc693938b1a45502e31493a716cd286e5d093a71751286650c8a1f143618d491b54098086119aa03c1d90aee140c1f782cf090e033406b8fad0142082c104813f04ad501629b89c4a807341ca00cd0d27ff181c53b53fd86764b8a9fdcb9927f3181c50a488b859e222a9fbc3ef024a3eb42464a9f8c1617fc54f51cda39a1edc9f8cc25081a0b3c05393efa7de4fc29fac5f51fc54fce336861aa7e33d7428d83e3027a00b29f7c3e30a3200b40ea820a8f6f102c3db53d58b1a15923dbc2cf239a30942068f5d0f6d4f1e34a858d0d751ede8e682cb059e1edc20693bb278e30949ea8029069612341d380d7079e4fbc1ff8552a7df04ec86853d5859e4eb29e3cc2508d20ffc28d83e3091a00b406680d7027609549d38d55278a355c4e98d231a6e321c4a7858d047e3b5a9e2ccbb0a8e253a9e0c0d7079d4eee1ff93c0a72f357c9c2d397197d1ede16791cd184a4e147ae87b6a7434eec28d47b7a39a0b3c2059385184a4e843db93bb822e4eb61f1802c8f6f11a49d381c50a3614cc69b8d551a461edc6ab53a1a70a0714612846907c600b408b851b0a66357c6938d3b1ac21ede34787b70ad54e1600d801f03ca035c24651cd89f611e423a857726fa4e1405381d703a610348e693baa73f1a043418ba0a70b13ec2bb937d08ea4e7c9e5938503ba430420584a727594e1627d857726fa11d49d093a5038a11e423493bb07fe491420586891f6e4e1434393c127164f5461e8cbb1aaa355c8d483ad0bfe1d8c6a8882724fe17c29e0cd5f1aa6181465f538588d24e129cbc53b1a4d4df623c939726f922fe98588bea72f0ffc9c0d30b116d4dfe98588bc915b4c2c456506b876641aa45dd30b11754df60f082cf081a00b29bdc6a50d0a4f5a92cc22f0799406e09490609a2707148d447618052007c0a643a187421f84234876116de4df434393c4989744a483987488ec30e843b087e11896344c80d937d0d0a029c234937f0d1649649c59396a0374df42348c4b1ea31a149c58d549a27312c2348f5126fa2e4a625c0a708d2357c69d8d610d164fac6254d01804e07a2612c02518491f861d087611a020b3c234888b20364dec68993810fc24f1a845d08b1fc51f8634580a708d21f848d09397a71a312e27a8c4aa71b14dc691538188d24dfe343938b1aad344e343846926fe4e2c689537f88d21f846aa91a18c4e46829bdc2cf111649663438469271634da80dc3a10ec234ec68584f5014e11a46af8d610d164fac6254fdf8c0e2aaa3f0c4f5014e11a43ee87e10f421eec8cf81c50416351e09485109a8b1a5c1d986b89a87092c06d4d41849a0532680c2cf11161ef2625cfe310021e7c3da850d233e311e0948c35838a082a445c0a707f6222c612c0d30919222e1fd840f091a00b406680d703aa082c104813904ad1ef623493968ec30e8444587610f7909ce139912893c71aa44e7c68724b11d86343846920361d849c58d0720361d8423486872716273c4e984690d0e4e2c6a38c3c939f4dec9d28fbf08d234044e78c351a8a04cc830874b0fbe17c430e8d408ec3406c2348d4313c6309468b89bf038e46a43b087bb27dd278e80d8d4326f64e947df8c4713ba27942fc85f113c5311e2348d471f7e314462385f90be2312a6a3c1c7233e3f7c8d44d43a6f64e947df8d431a9617e42f88d46a6f7133c18b93f08f7b222c1d087bd20374dec171802b04ee1234272901aa6fb2cec171937b81b24f6259dc27727811ef6234938d0d0a4dec59d938b166e2e2c4be8ba3038e467c3de8763073e0eb45a44b3b96762e3c4c093f3038e1ef43b1937f26f94dee342937b07961ecc9f9938b27022cdc5c581c712f94fce59d8b8f1302071c8cf53f185c600ac24653ef8ad633ea9f6c541197d4fae29b8d26a7d33fa435c53e7845a04740f253899fc620043a3879f27114f8e29b89c8a7bb07141d353db8f4614429ebd1eb0a214ea615685f09fbb0f141c34f518d0a4e2a481c1330262240a4e8c5ad23b5222e1d0888b27b517d62fa88009117133c23984e501ae0334069865b05e63efc23489d100363f749d493d7080201f42e685b30a9a36dc651854d1b6e4f747a889a91966222c65753d78d0e4e2c9eb8d069c7f13d471f919e92bb268c303895ca7530bcc9d484010b9a16cc6af8cbf0bfe35629d4cd0b13ae354c69d8a99026613d414093a90a213f761799397080217342d98b99172a17fc5ab4e3f9fba142a4e8c2f3063e0b3c7df8469005a0794207804d0806010c9f189d10d0e4e2c2a68db7197527466458e3f0752342c1ea876f0e8e1e7c9f3866f09ea0d4c09989d0a7cf144409989d69c7f0b3c16592bf1c7e342a9f1d39b172e4f8c9f2c54d1b6d4f8e9c58b58a7c334e49efc58d1a493d466608d3d1a52356c29a858d0c6a3d429eecd3f1ac634ac44589da9c7f275c6a98a991ac22fbc09982810766)))) (q (q (ReplayFast.packedGroup 6 0x4d9c9b7c5b325e21a741a18fc50ae619fa929c60d15712bb634292528fc71f8c6af87e315da09d49c484750c1a11a46aa89d903b215dc33e91a1074e1f7418a8fd505ba00740118d4124260f145cc8bf119d62c3a440cb750e961f3c91247e395da09d423a860d11021f8c9c48d5313ae07642bb867d074e0c5416e801d0046350490983c527d62c345f79301850625e69fe8f5e8fc725e44408aed04ea4e2423a860d08d2321c4d081d90aee19f41d3831505ba00740118d412516082404491a10fc61ce4313935f159d39069718fe292f3220457682750c1a4e2423a84691c824c040ec85770cfa46841d387dd0fc60ea418a8fd50ee60b741eb801d004608ec6a0820701b604a41e28978a60350144ed896f0d160a0c97acfe3234720043e5c7cb244939069c489d303b215dc33e938d074e0c5416e801d0046350406d928b078a081c09492f517d522065cb8aed04ea11d4306846911022e4c5948b7d0a6e46848d18f5e91030d0c9c4897b110239040ec83a7062a0f1416e80db003a02740a6824d041139064bd888103b2081c1d3820b01ea4a2a6b3c0f70cb5350604e82091a82082a576c60d26024dbc72081330b0e1a146b38b1d050618bc5768d6c9c8304cc2c38e40a6df1834980936f1aaa1a9434285870c4e1fe45b3c7cd16ce2c3a9b9c6a50d0a161c31587f91faa04cc9b8c3530cda476a696c6271a594dbe234936f260125e693a897915854dbe2c38685271604cc2c3938d13914c069808b96a6cf2d5c59485411ebd2d2e5a58b50a603161c342846927854a763028b56a3db18cc7fec31f0cb533ae1418b7586760d425b3c28324492bd61f7929c95db1a8c55ad3010d65286e31589df8ff61f7c44249bfa5e217c432d8f43200126ee13c92f092f30a0c1ab496d826649aa3dec6270f7925ae55c88150f1e11a430c8b64910b16b431a86148d5f18ac3148ab48c33022c24f42758c1a11a49b786af0c3209d49d48979034e22144df41a7a6de4dc49b38fcd034d22164b689bb050646843ee847f8f9a489213ac6190b0a339c67284690c1a4dbc35786190b0a33848d087dd26ce4dc49b7858516ca3f3444281a7a6e6076410480d901ae11fc7d6857704163f5c13a8675029a4a440d3488590063f542c3858512d60a0c7ad850906ad1866306936f0d5e186444289791a1611a49d386a50d0e4d9c4dd87bd18de4dcc0ec82090d66036411d877307ae27761d48fd692f318349b786af26e225e49b9847f0835221630c860d26de1abc4ef868713ba1a1c234888493bf11a4306936f0d5e18645ba49dd95ee345c66a8d1113020a0c9cc48858d4a4e9c6688af50f7a22124d8d1ed0d6526064c0862f0c5a2bb24c0cb130c6233aa3dec62b0c522ba230cc60d26de1abc9b38fcd282e11a450d89810d0a18644f28b1d1ada33c40ec820b0c621a8c2bb8129102a13c49ed46198f7a4e2c8ed861913be169c2d6863303b23ff46b24981943618349b786af26ce3f34234898127262d9c4ee93e313614e4e0ec820b272604a44e44b6788d21a149c589d293031a14a0b846926f22d9c55e8b69130218c40ec820b102a15dc9c981290f4613c42864b678d0a502ca0a938b0c66169c4be8b6703b23ff62fb86750aed286e3068ffd26de1a14357846914364ef458e8d6d19e24edc6b353bd88d23d429dbc2830c624e66351808b1ee73dcc1774ffd8c1a4dbc3578ffd026627249c9c68508d250327fec4690d0a4de49e186851ff94dbe013802926dd3ff655e8b690c62221604588150f1e127a357d37107c6121c59d8fac8d5b04cc4e4460d910a4edc306938908f20b3c9cc86ad0d5e343416782cb08ea11e49c484691a1e23245b78d0b0d16036c0169393282615dc1e284f117ae103c19d8d070b564ef48d04885a76e183423c84750b0e3ff444289d89ffb18342c393b7271211e4167939908ea221435686af059e0b2c9c4897b1066275c4ed80db005a4e4c34594130aee0f1427889c5131a103c29b833b13a63ff47f15407808e02aa9dbd4070c1a4dee9bd89b927531624667537b8b0a161c4d748258676209272ec3b32195391e93b83549c834fac4e44e3d8c6a356a717c53716f92d2e31a8b4a9a5b20545ce83530f4619bc2884ced8c52189c67047bd8c52189c67647198d0a205483487a30cc6142a335c54d1df118361d082cf0f7a18349c487191a1611a4335868708d2333c6968d088cd74e6c5af8d2d16e518363068d5f074218345cb94070cd6275a412c27906a119ae6b0868b27d604cc1328fe28c1b1ef41d0860d275118767178e3d03de377a306c2cf280e11a49c487190c1a18a430e89d50d0a34b230ec6850266476c335937a8c1b0b3c9c48719282e501c2348ce70c3a0bcc32c8655249e17342d383f1090e3eb402689af0d0a476c671813319d218d472e8e471c82395c30085ff0c191c662d985cd05120f8c7d684868c3b26bc67181330d1a33a431a861d0fba1f8c3ef8fd50e32209435c83a9282607140fd8089276e0bea9d4c7bd0742505c16782cb08d22d9431486851a5a1864a078b950c664ea2a07c6290d0a34b430c86331e862e529c4c50303c215da9c3c4c3090d2e763a6874f0f461acc333851096cf2d9c5cf8d2d173949ae9c385108f7b11a43de940f1a0d34ce34390689a5b18a44e847bd8f7a1a1c1d0940708d2) (ReplayFast.packedGroup 6 0x1ef435287f90f9a25ac4e946198fc21f8c3de86810d4a1fe440a87cd0f1e18644b5d2250c0e0a0c4fe461988d2338430c8b088fc71f8413a935d0fc625ac4be85ab0d024df623491da92d71f8413a896b17264a761ff929c92d71f8c34086a512d51f863f0827509f64df42bb47e184ea4d743f09401281f27642c48ce6a80311a4a074f519ea2358a3f0d4010fc209d2a16c54b0a3550ae267865aa8530ecc19d8f5f20d6497440087ff1012084c3a387db0ea21dcc5ba86151f960f5431b942781da4be2a10cc910c0e295a3f0d35d0fc25084a118607284b29ac2c4895ea84733842c489d2a8431a2c34393890d4a33b4834853323d20f8c026941f890e0b3c7d6541d8d3a4cfaa0dc1290a66146a3f0c7e1283333a42c489da8fc311a43f0540184ea4d74a00941596ca16244bd540188d24f7e9d38b92a46f3ffc8e4c1c5239126c634389b09a070ecc7c14cd39a06160466951eb8c6a2214806923699a316345854b9f8c52189c6684b1b86be0a5c2f8434f99fe160c4dc427584ea3e1c13a834f16364dbc71f8b9f1a1938fe7df89bf099e0fec2464b9f869e34242ff840119452dfe3148b0a96370d3ca008b1a96c70ecc88f4b1b869e341a585c885201a504a583c62f0fc92bb62bf8e3e93e30a0c14089f08743161c1d04ad58afe16145b14a1b8f8a1dfa4eec5ab0d4a1a149978ac293a304c4286488b82624fd21a7c34f04ea222c4e883e30916123427284cf01b2358469d8d5f0d16322c32d831f13ba2e7c7f149dd88d2200440487b50ee6467c1ea81c513b9274630e86851aa635843518b97161a18bc4bac2830d661fec3a787cf083b10741a8488b84ea0d3c5bf861d8afe34ea30dc62d15d90e862bf89cc869f187413a83a111163efc1f1848d099e122c27289bf069e186c2bf8d391a7a1804546461b88d21a9434291eb08d21a94342861b09ea25d431587fb102a1f7c3dd888527be15924bacb0b0c0227f230dc6a515fe286c69c434f87c612347df84cf091613944df80d90d0a11a49b98b9b069e2c846b5862b13a10d3e9b9834f0a821004661434f88d22c1c1a786a50d0a34cc1e586610fb2186a1a7c4f50d4a1a14234862b16362b544ba85ad0d1a27247f1812910021ed43fa919f069e07147eb8207075208ec9144b078d4a2c1c6a4862b0d1a34ca445c88b0741504e31a86930d6d222e30e8275282615fc9bc888b1399504e13a8b7ea81b13d4576540b86761fd48dc4d2d8b1a348a1d0c3a104ea11a4a05940d282615fc696940fa74e3552696c4f50afe1a94342868b282a189c2d58d2d0ff21b543e6940ea82b2c24315938d1065504ea018d3ca81f0d3c912540da76a1f8c3428b930b56476aa05c46926e61f869d38d56874309d49b783a11a7a15fc3f043a184ea0e842bf94039a6e4ff63038a8ca7e718a441953b58afe2e229bcc57f0b0a33729b9c57f1a7d2eae6ab860715392e0e29b8d2a8c3b09d430e8b8307c6122c5cb8d5f0266161c4e48b9f88024fb25c1c61d04ea4dcc5c1858702662eac6a986a30d0a2e7c5864bab8d0a35346b48b1f0d4e2e7e141862f15692e0e2c3868508d22e3c9bc8bab173e2af427a862f07961ecc5c18564a6e709d42c38b7f87424dba30ec58727e60e84352868504ea3efc234861d16fe0f8c24684e5099e26fc6b191eb961e18ac1e587d91ea322146ad4b7f8c3a11a42c38f508c3b09d430e84cf27b1187613a8fbf0b0e2dfc09993f3074234b4352868508d24ed41f1848d01b2033406b84e5137e4dcc30e862b079647ac3ec8541110a100465e461d83d609540998b0b0c6a0b740f5801d004e053c05481e50c3934b635286851a594ed62348b090c56161c0f593b4a7e709d49b753e38c52339a48dc12f12352dfe2c3868508d24e2c5bf4b8b8cee19ec2f64b7f8d4a161c34282751f7e11a49b783a127c60f2c3d987d916fe0f8c24684e5099e26fc5cd888517292dfe2c38b8b174613d45bf8564a7c718ac55c536f87c6122a5bfc58d16fd49de319865aa35749a42895065866e196a45ac23b23551f8e313862b157518363a387db27e60d4a13ad0650fc649dc6878d0d0c1a2bcc685860d04ea4e2420088b508f218ac8e1827926dd4f6e651860b14ed494e3b987390e9e0f6492982f0a387173420791c2a6df4dbc65193c38a7633da9b7c68b08d23f8c40087470fb62dd44428bd726de342293bc7e316dd494e0f98356a0cb1f8ca0149e5a4ee0d5a4e5d3ff1a0d20ce351868b1a651f8e9e1860d04ea1f8c9de93890802494c23c846913b6272c3588833135227644eb85410d163f8c40087470fb622144ea85b325e209e42078b7506a200b44c6866d05521a7483286149397272c9ed85411351272e351868513ca26b44b9862b102a1e8c7e489caa7b71a2c3518d3312de18ac4eb53c38fc6494c306827512f64ef69c4847503b215dc33e83a7062a129c20782dd04123504011928aa76f0d0c9d4c69d07114e6613c85cca4a74e64099860d24a61f8c2c3868508d24ea458786a308d2357c31586b30ff61d3c3ef9275110a2fc49b78d5aa75335849b9d37316214e669298b98a3d71a8c34291eaa4a7494c09982750fc610042c389c9272714dc2a08caea6cf2d043058a0aa4a7494c5cb93790b0e1f8c342827508d218ac3fd87df1736221420086850b0e1fe4401860d172a)) (q (ReplayFast.packedGroup 6 0x507ea0f853f0a8e32baa0fc9390a76251290ac349069600b2771c10b010e485275cceb907a63b8a5dfcfe30d221a3c5df4fe58d0e3f92a0dc207041603d412b4d4b8d4e1a946a5465f9012197aa06c30b05b94fbe2c08ae6a70b1a3c3488bdea02304dc8088244a22b0f2c3d98f6e8ab31564679c4fb26ba0764678c57b099a3f5c2d14b1f88164dda578cb1f0c5218ac5784b1f963e18c46794cdf8b5a18d430b48d191a218a43158aee91a32c743188cf0918b2c143188cde8ab315646b08b110d4a18ac20584051a42330c6b18d2b0d1e14ec69947e1867629ac2c8c27d06a1163e2c692ea8ab3156469e868b18f634ec57f88d111a607ac1fe8405082232cc2ff8d3925e2503413c8be506760ecc5ba911f0e8a1d3c3a3832706523d9c3a888090ede35148518fcb06c23d7c9418637042e4b042a380132229156620586a30d0e4e142ac8ae7161e11ac31485810ff64e0c3c68405093a112c56c45598d4618ac2c7846b19ce230c34583fd080a104464d85ff19c64bc4a06827917a615644d8458f8c561a8c343941b0b1e2fc43db89b113761f822c7c62b0d461a1c3458405277a4fbc97882790ab21acc9c1874f06a20cec7a945598d461a1c2c093bb19a2231419d83b316ea447c3a2832706523d9c3a8858f21463f2c2c8855904c64b02a0dc687283623943db87e107fa1014208940ca83718ac34383fd080a10449c0940d27df4ef49f7540d868616cc34e867f1eba0aa4a00c5f30bde4fc62698fb6a7df1a8c6718cbd0b021fec9c1878d27ab112c24e53bd8d4622143ef87fb0b0217fc64d53858d0e357c586840b19ca16043189383080a4e127ebc0d5046e3f5a9ddcbe50b022f4a9b8c4f727a9353635186a71a994196094823b040d3eae13e8b749ab31a446994a998d4e50320d3d3bd034d22ee3478d3283ef07dc7d5936e8c33181c54c41f783ee2e5c0fb827526ba3eac9c486191abe4e249ae84fb1ac233946a989d711be1a8c345862d0b1241946998bef0a6617e41a191e91ab20134a0e461987c6101420888bb005a0b3c6af8d6119ca275c58686a30b1218c430c4fab83ee09d420593ba961718bc5b347dd85063eaa13bc283050227f20fbc1f704ee4dba3dbcd3d0b02339a13bc27717321edc3ee80a704ea07dc58547dd84ea09dc3ee4b67850626c23eec40b1aaa11a48d08b670fb91f8e34e85bf0cfd1ede13a827703ee4f049b887b727821f8a9efc283050228129e2c58d1a514f0669e858313b14dc613a827708163552612cb650b022e2213bc1f726de309416781f7184a09d413b802b091a133c7df840b172617e45ca8fcd0be1473633c867526e1309613a81f7239a309420684a727dd3f0e7e183a6a39b09d413b81f708d2102c8d693dea37303649e051ad92f6160c5c451a3867649ea71fc68120d109de0fb827726dd348667485811a7d3346632858118f509de13b8cd104e929263028a4892fb1a2c4be4cd18c0e0ffc3028a5e92fb1a3c690460d8c0a0ffc661427783ee468c13b8275239a07dc8d1827712fa09d213bc27504ee4fc43064b0b881a309416793ee8c1b1ac423489d3139a276c7c38e3f13aa2c2c2c689c484ef46b413b840b190d17de2df869d26e109de3588c251f7e11a4205840d07c6129c1ff8d371aae123434584cf27de09dc7e694010c1a146c33a8d230bee3342306c6b10252050430693c52371500606b80cd0d1614cc28c8fe3041a082c404823b2562095c1d28773250606d41c18beaa6e30aa42fb4cd199a235428d6c40b13a5468e8d181f70b56189c340846923b6160c9fe51a383ee4dbc0f58275235a468c3db529d9aa217fc65d51ad84ea46b44bec40b1aae25f41ff86a50d1632ec4b58d32a35b09d48d1c583081634da4b3c60712cd419634087f91faa1a2c93a941b20d13d468f483e3009a105a3f0c6a519ce18a48d68f5083ef07dc13a840b0fc117d634585f48fc309d49c487e107c6121c720c0d9019a130c26790648fc310441f1941e8c33505c34087f91faa0f8c24384c3099e26fc30c853323d210440948fad06ae16e49cc4619906634cc2fac68d1ab907de13a85f503ee4d744ec41f78fc217d45cc86191aaa2c3c0fb8c8c8f973e9c2f841f785061f2c3b781f720f22a6a0fbc28303ea07dc1ab874b0e6e4a1454d46198fc217d45cc86190fc72c3c330c2830c4e1a1c352847f88fe1fe230ccd550beb09d430c85f526ba274a30cc6190bea321a30cc6610beb1f8430c87e304ea4d742fa83ff234647a409489e505063904929cad90a762bea8d1c5331c83390414187cb10023f8c3458f658c0a330a720c60515b1198613a935d0fc218643f185f507fe2c2465d866112d714ec69146618cc219b613e8a948cc325ac330866d1c8125ae35884691aae1a2c7f1880110121f6c9298615063e18cc251865a8beb17d4a11896b23d204a43eb89e593ca48924b5d42312d618144d4496ba846152c4b788fb138a0a0c8d18f648beb508c2c48ae7050617d48f4896b025227922fac5f50c0a326a2fac54b127a336409685f51ec91f8e13a935d282a2e4c94e82748c331f8413a87e30c320ffc34086a508d250043fc87cd26e24894302828315b14dc634084fb26e204a428d8533285d4dc635287f91faa4dc2a17c8331aad5006313897d8c562c2230cc27526ba1f843f186190d02) (q (ReplayFast.packedGroup 6 0x29dc2848832a4531a7491452d98d062c449b9944a92eb11fc9fd81d9074e0ea44ba92378c0e2e0e53b853715092c765c18d0e92eb25d43458b1c92eb2c446478d2b05061a3c4ba52298f4e3d9c27b858d0a5a1d240a992d8a3a707641d351cd8a8a242a8d7c57f09ea46862c68cd2a0cb18bc3e64fd78f361c8a71ec6832895334e40087ff0f6a3d9c91b8566903b1a2c40e4b1d9fc620043ff87db1ece46847ff84690b1615e24bad22920ca4fd2440c62f0b911f3e0ec83231fae46ba2e4c28306760d443a587cf0b911f363418974883b1f347ea841c8d7b3f8c23a87ff26d63d9c8e9447f825635546af8b0f173211fc141834311022fc223fcb0f17320a0c6af8b1d1a1a1a0c13186bd28a611fa35ecc8d27da357c2d58b99161e358c58e8d0d04c60764a2a83a71f862fc41d483c5003a334c2c28ce71a820b5423a857b26d6162c26884d50d7a473471e4cd3961e2e641418d5f163a334c6864cf18cfa33c2a2cc7350edd2c76317862716395156141868319d60cec34b92690e8a1b242c584f12389513683784daa8970a0c32f46e38eea1b8aa05c607144d4bd62fc8607152d2796348940a8a134bd428489e4a887151429b8944a863499c288542f818a1f0c2cb5373a6e6343a833c69509ee16348338748a7171a0c69f8d2119d211ac9c551039a7e440c58853ed804e50ba881c5ab0d4a1a0c5f98d2b17360a0c19d84f70d36440c5ba53d594d6160454640a38146083287fc1d908f243fc90a53bd838a081a806c34b1f851af6931900d0d793dde13e83271eed4de6141832705d949a685192659fd22dd2931c5ab0c2d46be13a857899e3076467891c4a1ff04fc051820aa12710341fc92149f8b1fec2d592629edf09340834af5832a066c10347b9899e2bd424646158f7218526a5c05f21fd26060ec92648f7b1ef44c04cd587d610ea669c6a50d0a11fa5c7c13124d12da618d92a295ef013c1454ae59fc63da435c4ad581ae13ba55ec42d0bd926ee340938291d3133424448c5898612223f0c04904151e3e0278f8b08291566a1d857a864747d41d341a786520c8c062412ba88615640d3812a84c71a8c3528d6c834f076413181a728c219f42bd86d587c616be266848684c73f1420483f70cfa0d241a58fad090e15ea0d3c1d9034e15e2095c12b1732510c0958559273615642d88b6f0d5e2e3c2d78b7c8257510c0958d3d04c6357c27a868719ce358c9e28f8084c71564686412ba88604ac2ac85b1118a35342ac8cff0d0e16bc68d412ba88604ac13186d48b5f1a3c8d742638f1e329c35385590b6226ec3f086870d4e20543dd84f51ede02143fc8fd507961d440f583991532151429b90930b5e23a45f9833b0d220d8c1a882631fc916be34386a7102a1eec7b780850ff23f541e5875103d60e643458bdf06760d8c1a88fe500aa098e131803b0b5d2a663438d5927062fca3f0c687194e1fe47ea8ae70fc22f4a4ddc3430ab216c43538687194e20543dd878f09ea515467488330fd714dc66c478f9ac215642d88ca727d620ca36ac55915c61a9c34385b1199e0f2c3ec86d51a1d16be3538f810fd63dbc10e85af021a2b9236ac5591a1611ac46488851a124bc420483f704d250c22d8d37919a504ae0958559153104ae55e94430ab22b540f58ca726f235343438399102a1e3c3d187bb13762fc46738d6311ce238ca268d3d1abe518c19d86971f021b54235849f289608742d885af006e04ac572c1c90e2200624ddd3790d0e3534359874f28ba2b942a093ed288e326c659846b06764ef41a889bb19792b969bc8687102a1e8c6ac932917c92b8e57186310c522bda571ccd50c562b8a56accd31a9a1a1c6678d0d17ae328c67f8d0b28b211ac3489069102a1e3c9ea4abd8ab22b9454cd44928862a646a546af8d5e2da455e4a9995aa2e246538a989a9715645b74ae5a8862b946a5546399ce513469e8f6f1abd352e1a18d4aa8c34a3c7e1545f840e082c07a80ac9a971edc46886871a9620543dd855919ce513469e8d5f28ab3dbc0e28fc4a51f0074015841499a7333c2c08cfe95cb510c669855915ca4a3a7e2d4551f8a1732947caf128b9334e2ac8d4d2886334c6878687199e2bcc6518cff1a165164419846b102a112c9474cd38686510c2ac91d9194617fc66992058b6648126a6c6a51a9951769bc8cc31a7e150454c465f8cbe1d3c1a886690cca41a2572d379194e1a1c9c99382918b2314314862b15c9329e653862928b718ac5734ca799ca18c45864a7b994e29eaa2ccccf0c52342a653c5ff0c02296a53dcca70c1629ea2a1c5431981515e19d869106bd515633d85b91f85514e2bf8d3ca8a30c9c1ea544f96b62e943018a1ca89b34f427a8d0ca89734f4686857f0a2151265cc8b570a822dbaa23cbd70a822f2aa20c57f18f50b5601182d501b54e4ea2393932881511e67b8d0d0a76328aa22cfb70be1510e2009381081e0fec59d9430a883330429a8d28a87f3a2477c8db11e1e3b0c9848f20a87b1a2c348868d17f115662ac84fb26ba07642bd84cd163d1566205855928793fae0a08feb248e082aa1ecb8916fa2d945cb8b9b173213dc2c686811f012e3e35386a5171d50ee26685a2a873245429f8b7ca86f506c1d394358452081a5b4c63116d150ce90a83a6a51f1e3c9475431a42a00b4a17c1d51f85) (ReplayFast.packedGroup 6 0x173413c8515108220dc94388bd0d420abc41b9287117a0e5c2028a5919fa215445885430a7121564829335147521061578855250e22f41cb8a9d14b21a86880907b041114562e6827903d61a8441b9287117a0e5c47785cd04f20abc3508837250e101428a88bd072e153c41ece071e1e3cbc77c8f291b62038c2eb8031231920de41b8841116222a4452860110791a86157840503d6215494388bd072e1a8452c88ef901e118c3718f2f07ba115c79446a1955a2a045538a93143e2434098868d0d4122f645c80db00ee13b47b748b9839e04e412582048a2b0fdc21d41ab8c8e191416882cd0c660b4c2da81ab0caa194c2e6804f07fa09e417b92b30a2a14cc47788068a2b0abc1fe8515100e01646db88b3908622e430088bc900f3d74016813d0a3514562da85190a2a08341058cdf044a071492c81e90042048c08e80db0cfe093434483970706296440388b3239229145048979144122ce45993bf148d201e50593bf146d06ae32386450c420b4c2da860f05ca173417b854d272606aa132ca7b1162150460541ab8b62013c20a83e107b648b413c8fc70f4a06ac27780c9020607a4102812904ca32342d88b9911624eac61342658d1609920d5c1eb100e1b8c1cb9379210a06ac1048db7038a304c9df8b5a900f16c40f5868b100e1b8e7038f0f1e5e3ccc0718493095e1b8a403c39704ca04a49bc47a58f4a2ab466686031ad51e9653d87a526522a4c3008d488f4b1e943d1874f100e3d6c5cd5379841a082c12581e884cb3f8c1328a7aa1ff358c87f8d0ea6eb05b40dd533d849608e293ecc2920be2de2932c0a7095548de6d892171c0d48a633e8384a3930eb49c8839ea2073234636854118b543fe2a08cc2a1273c8478783d31d853f461d6839a92570eac4954cff99ee163467f4e47929a16344a24da99dde4b2c6d4477b80ae1dea6a1c04d02992eee1d983ad177535061d6889a9a63046408d867e99fb50e450e4cf3819a035c12b4cf18a3606d41064cdf80fa093403f4c79849a350a635c229079929664978eef058236a2478c54d27263ca477c8f0f1c0e3cbc7998441057e124c52c46e388de1b8c04948ef90ea22fc98588ad1162226a459cbad174e180450f48b1a0be0eb4139488d867a0cec5da4889a4ca3512420c8b310821804458485591e2215430088ee906f20dc444860111192fbe34f867e96cf16049e34b0d80b6033c1e683829533140c2bb49dd8756447a497c2bf0592368a496c4cf255114e629c8c708a87150c29b85430a8a24ba46fc4d108cd150e635853f125914d646f85430a6914e663c85391265237e67e89430a7a32a229ac93b0a6a252a45dc4672812407242fd30b10bd21a60ec857a8f9f1a4c69847bb872e0e0a39cc0cb01920f3a399c43709ad184e2c686128d7b0c3c1e7461987660f52309c4f71fa1157683784de86930f1406d42d5a012024a095c12b069235542ae82d50c261864670858119e634da30ccd230a761ce2309c61905ab15741a4812b11ae0b54309909319c216046788d368c2704ac1a48d551aae1a2c16a8cf31a6e348c7f1858d0d1620043ff8f670c2647243a446139ece354c584862b0fb6337c6a887a70f6a1a2c352868109ee16342b5852d0e924bac30987f506b63f349148bea85ab15741a4812b11ae35546838d570b0a15fc3458ce11a6e076416a867d067215ec5c990ff24fa253a16ac34902561574683857f1a6e07642c28ce11aae35549f68fc3003a350439981d9074e0ea434583c50d7a0b52399c34902561574683857f0f9e34da2aec55d0a660d240958d530d4a2c243158d550e6619f419c8b931fca04a49c6851b1a0d1cce1a4812b1aa61a94584862b1aaa1a043998cf31a6e355c691858d0f751f764a7853f1a451ce61ff8cba8e67157430cc349025618366aa85c9a71a341a2aec3490256354c3528b090c5635545c988bb1a45151e340937488ff0cec39c8d588693183433e834906960d0c23f8b971abe2c345f782830a8e237c4bc85330c0a146c99e8cbe8a8f183423f8b97161a18bc1a18bef1a1635843518b6719e2187223fc60d06960d2419c867d08fe1f742ae85330a3604a40a0814513ba391c4348911005a151c1fa8ad88abb27743ee847f0c1a0d0c09586190b56189c35286830e662a642e48ac315fe2c4456789e5076615748f594288b9316ac31385c9220648dc5f249dda7f21f763068b9908fe189c58785ab11ca1a941a583490fba18643db8509881a0fe4016447fa6f211fc30683430c3227749b9868b0a125154141857f15e51426345850927fd2776313866115e62b0c57f869109ea27729bcd3f908fd48965eb857f17c9391e1418e4724491ce629987390a354cf60a283f500594b6627b89f88fbb1a0c3ee461999e218363068b0d0c5e357c30c8cf31a7635343418d271ac2163430287bb197e16041ff8ce4a22b1a942c091148e7304a47f2460d8e721834303861919e64ff454286050c0e186434184f70b1a3e0452f83ff14d548de3418bdf09ee16343028f8117960ffc5e949758c0e27f2306c7390c3233cc306938a8fa316f499e4739a7f62c3c1418c8d0c4e48943e8873926f22a6a3ddc4f7102a4f1c3dd83a927ba159a30cc9750c3211fa4bac47f246e4fec23f862712ea512c96c545599fe2bfc1418508a897189c345860704ee))))) (q (q (q (ReplayFast.packedGroup 6 0x179611b83a68527520c2a18841117e22f497885b30f1e0fec2078af70516099c4f984ab09ca203ca22944b0516099c71182930fc617942a68391107927ce978878f081e0a2c1338af71c4609e41fd85b3117e1f2c251944b267e48142f28391213e153479484411e6522f6a438841a6f204ac420919725e121064f991bd10021d1c9bc812b291e09e465b91bd10121dcc3ff8f6710021d1c57288411179523ea4785cc9fd7035406b8a0195aa33f24f9ca011fd627caa15c4e52855523e2dc82e090832b94a288a1920be2102a46c3ad073952168b38578a10b0824842820aa907520c0959484a917470c0eb820898b7316ca3554898cb212aaa43ccc30c1617fc5534a9983ae2a62a42c30b05bd0cde06c8336a90716d4a41840f264d520e2da865523de472a3c7c78f25e152060218cde95ab032456a547f845a05ca9bcc5b50b9a013c9bc547d94f61504a3dccbd0c02297a80cc0d5203151e697e9170a8ef18c49c14337819a0cda8cbc26905c12bde1358af69c47009c8cb4d8f81b20b6a6c4cd8f1c7636240c18e229b2f042c0b04d8f9b2e363c0c48e789b2f05f40bf8d96a8eb0c54171539b961e2a6c13e8b9890bf329c9c143ef87de1212421c85f1086514445646cf8d9e0d42582cdb11e1e0af477c4b03960a18d458153478d0e4e6a3e7d3470f9d51ce1c281a3071951c618c82aea8df0c74328546d871a0e42a35cc010bfe2ff2a34c1cf040e089c09354678d2e4772a32c52724812fee62a83ab17f5518e1d683d69e270ecc5da4effa8a247e482f4ec7a39609a49c84db59dfe3c4c6da8ec710163a4a79fced71e7e0f4c78c5461a70200b2a2ecfad005a13bc0688cfca7573c8479a86b51e6d4d9e28181d72142436e2d7857aa14315d42bb848703ae3eb27c5cb75214247726b3c1d30aed150e2a18f8b08164eac9b3812b21b6491c3228d66a8ab19dc9649214a757150c02493ab26f204aa9d5c2f70a860b4c04d8f8b07fa102c02485cd0cf219ec2dc80d309de0bd41658cfc81a7034c7d6938b900e496e09e81d5024e081c0ce9436a3e319148e549f3940227ca7f5c60115b53e2e2a18f8b025601249bc4f8b8092029c20a85b705ee1732486c68b24b646f230fc1d1078a092c0b682388a87187c97880491ef2150c17290db27563e2c20583fd248e031c06480cd01ea03dc97e88070cb6009c13582670c8a2c7c48681e928be3fac28b83970fc609b40bc85e5287e36dc52c941f14c53e2e0248f8b082a02748f893ab0a860b9486d861f25e216cc2e78f790516008c1339455066e196c32580db041e4e4c7db94010d3a0e447878f2f1b623ca477c82ff20b93e2e2a182e50c3e4bc40248f8a8a87187c97880492756150c9c5840b07fa491c0638269100d4e2e2a190db0c3e16cc9788049051600ac20a809d28aa0cdc9c55455805603643268fb7137d4e2e024828b0056099c9c5944b8cea50029c5c0490516099c13582791ef21f8c9c9938aa757187c97880490a9a102c28c854321b6491c06480cd01ee196c3228b1f28be0a2c01381e91eb646d29b3c2f725e14b2e34e92b39ad619fa5ddc65b09de036426285f11e860ab2482cbbb1209427e5ae897917a13dde5d693ab1a312b7e1d68bb08c3f2b7c17290db0092187c205924701ee196c9bc92ac996f303c1d68c5ba0be4d9a607ca3f0c1618046074c03806601b230fcadf05ca187c07b830b066d187e56f82e521b6196c0249379255a02b41fd92b31ef2300c30f827918b614cc6db8cc1289209948814c5b85ca012413c92ad015a0fec959863323e2436c7bc854d1b6e330435180890d021a2c5a58fe30b16200439a879f14f64ca462d87e50a1618ac2788575196d316e35882f118b60c9c52f461f85ca187c2e64c0385ca01249bc92ad015a0fec95990db1ef215346db8cc29447300c84f8a22856f0adc6ce92cb1db9353e67a8c99175a2ab46a786871eed50a67f5941ea7f7310c1d68c8ca7f309f482f4c2798e20eb461353ed87124f96090867ea7bb4ca454952fd819603241e64b199ad60e1256fc0490a86436c97e80f7015a0cdc20583fb01b22b7a500cb190c16280256fc4351ef24f9456f4dad888236b256fcadb13e6180456f4a018bfe28029cacadf16332c643018a04a723192416d52fd8a86436c32d804926f24ab4056840b25f94e2e1c88a5913d627b44bc8a04a6f316d4993d08d0b994bf686d80491ef24c9c2e6828b00564bf2993d0db1ef216dc97ed2b30a9a36dc56c4d6b868a35aa586c05d01a22c3286dc04921b541ee1b983670cfd3dbe11a81c09b5305ac0dd42b7856e36a22a1c2f70a853d6e2cd84fb169935ae1a3802c9a93131c2774cfd8ca2196a601c3b3077628da421d30b10852f1618d82ae95cb1a2c5724b4d8b3615ec0e985a309aa131c32d4b4b8d164c9a510c05525f928262dc85cc921b13ec2bd820123d1241660183bb178922ce98588b291df00b448288ef09ad241601680db0496073c10348ef8b36075c2bd48bd991618d46444543a6a6150c06c85148a87026c17a80a70a8622a6277865a914b0eb4420485596962d32420d395188120de7458efb1e2236cc79193091d891a869e28d3c856f0b0c15b8da28a874d4c18b851596760b8a0d5c6470c8a188416882cd05a616d430782e50356173491682f70a2914e62eb8f048a2b) (ReplayFast.packedGroup 6 0x1a7c21b88ef0cfe16d424540d3852614d413a834305a600941fe841101a6155401080c728b915567ae938b0059034e012841107fa0a4c29a8275066a0ccc9c080d28a6b16e414385cc81a70d0c60d8f5d078a034c06d4275852622cc012854307fa104416582cf183e306a132d3a5069217ba012c29304ca4bc4143802507f609d429a83490cb61394251944523e24e921a4c6450c9a0b8a13ac265004a0fec14992f1050e0a242a182d30a6a0b2ca2a8275095613942758653288a01741568349183509d61fd82752856128c24693390ada196c1d392051fa514d6149802504ca19642aa8fa724c9009613285b323de47c414992f1050e150c45492f1051210541f080250b6647bc8ec8fc7050e481c29a855505960ab42f8865311e1155632c8655137d14d61c8869d283a0d942f942658526150c39982650aaa30ec474828705e614d445686530946472a2aac2930a86155447482f3115a13ac12b81d10452082c1d381192435155616982fb0cb2103c1fd926504ea13347d2933925b6522c91a943284cb1ccc14985430f4a30ec14388e904ca14d617180cb279d099614985430e660e5c3d28c3b051223a467988bf2106155413c82e503d6183c2da91ef082a0f6c3719449220643fc132853494f708940f448bf85e60a4a3d2c7330526150c16987a505e60b2c45f88e9841a082408b921a917f33cc8418cfc8f4b0bec7e385cd1a8619eca1b820d03a21f52399c2930a861e949bf8733175230ec143828904f20fec01681390416071462193bf289d1cce14985430e660bec13488bf11522d3414948bf8526150c39982fb0512493c3d2817b05ca07ac2a69393160a07641d28d630b3632343508f191e0a385479f8c4d19be370a399c29305e60a4c19987a526fe150c61d93530b9a196432a867b0ce616dc8b1813f041608340ec8c7911d2166c399489b97f632623d2c2931872226c2a18ba9187622b425183fb0b96493c143828904f205ec172854d27262c140e2865323964f2c01681250246075c33f86891fc6200453d87a50e8e1d6c3cf8c5b23ca4ca460485ff186d22b6932865b28561884379489b8526150c61c8ba918760a1c144817b07f610dc7c9827905ca07ac2a693930cb2314c9328db7210a11a453d81c515da2d540eb802d117e21d445693b311352d563d28c5918124ecc5aa4c6789ca4a225d4c17b05260b942a182d30a9a4e4c5d48289050e319c9278b0507f632b2582c1eb041608248428fb5160a48da656c1d528c1319e17281eb0cb2314c63392649753150c14982d305ca07ac17d924f066a1964207807d24ca2ea4633c2752672421261cc2930a8630e461d8287169a22a691682e30196036418b88a8969b47642da91ef245a28645a685749877173459d85b515ed30e60bd829305ca150c0f582d30a9a4e4c61c82891876314c787924f1df20afc91b807d255a03fc32d4c539f2649246d8923705823be261dc2930a8615349c98c39210a07642d88c3a989b0af490b4c3b87220d0c14491630d123f8c400879f14f6142c99484f31a3e17fc6564c3982f60b940f5924f0b9a19ec3399163027e010c105820d17520e940cd946c983f0f441e78229041123a64748274983700b40ea9432975336c4774923705723be25d3c13921a12c0e5b7932917112bde17d833305c528660d591ca940308a419148bda5923d72149c293117a4bc23ecc3ad27d2417a149cb030526358c54e860b19850a4e50c8af70fb228041498533183647a2500d39305251f6650c8293174e2ea43ec841107fa14cca148a010cf216e428d8807028220aa500cba70b9a388c0f480d501ae40645004c1b8282507a5d4d10328fa363a5d3c5b51a821732581c29308164e4a50cc293025632dc9c948e19e92365496a8d868fb323449ca88e10fb20eb4581868d17222e945b58a1917512c0e5388aa515522a4450cc46b23d51f6661c8c1d0b021f62470c6a3192e2d3c6498c6919061a1c31a846b0b02478241ec33d29191a3613e8efe85270a4c346883d117e238472092f104f2102c5818a191a9e2c8250ccaf10d02348432f8b9a91c310441fe864511c231348e5468d907a34041498b111ac6102c578868d09f6390450c4aa78d521a94629468d8d02353469090690d1a2e9c553827d0cbd2db65b6905f183d303e35386a9187520f6149883d25e210448464b0389f628668da857b04623d6c19b85a2914b30cc2c08c1690bf18c43158c1a907b0a4c205883c8fb31a8c6288a45167a307461c868704fa11ac3ec483d9a0204ac57b829308220ff4680812b237a1ffc4048f670ee620f48cb885f09f646d42bd858b03ae2d2c7ff802d0b7222945a591bd10021d1c095885528d64e6482f485fa37a20243b987ff1ece20043ad812b18ce217c60783ad28a244a450c485f8d022b1c1d68ae516064fbc42f4c678d02334456793830c6218ac63351979a020a4c720ce41163d363e6218b99273622c26a0cec7255209a46c74d01852632de2da8411264d313616c92151eba201c92d93ac91c34bc43228ec711c21f2a149c293196e358a3eccd010c560f2c3fc87d91faa221482f8c4c9a032aa462883ad1dfd32de149937902562bde9cd8c8d188622c45cc49f39a1a161467348bd809e4232421cd0105b52106956865a907b22b49858d4110851e3e687858519d1)) (q (ReplayFast.packedGroup 6 0x37b471453558cee4d52a54c49309b9529e0f78244a18f4114212481f903e431c95054a5805600a41a654a38d4a18a42c487e4933326642c38c20a94330cc2c18998a93f26842c18c7aa93b0b3ca4dc02d03c250ca4ebc9d70b0634ea7cfc5711f3d058e08581628cdb28545c9827f157109de13b866d161140968128a84a9331ddc3d64a1b943610a27fdcffb2109525e36b806aa92b12a48c9518f81ca4214249918ea927087c6cb549184d247c2a47c1f70ae952364ec81331a1927062a289509307270409889829c8f391c4aa548b8d3a0e32147c2d305b20a3aa43c09b05f5520e2c38fe4a9031a942d58caca24f0cf4893547f9a6200b2a3ec385071208cc9f681729433135450c546d88fa4daaa35c4d5099a45f22f2c2310bc951866b5941ca8bb0864108821d1cf53636028805300ae36328c8c26723210cae9ca82c3065540460858213202122b601e88aca89f0eec19f839a9c3313dc70c5447822e046c2bb54378c8a45f2914cf1b0bae3bc264ac3050549300633a92289787325460083bb17854db625f936ca85b037c037542b842a03bc37b5429862e0b8a7f9cf5907563fca770cee1058a0aec7774ee19dc20afc76e4e3ba5a24a0a714ce291ba938b66ed8e2d03de38ea714ce3503de38a2502caa3143a0a0c5024ba184fa09fc5d04aaf955e2cac13e8ac4955f0a0413f8aaea72b00d49ca541b859201ca9f7c03500d94b5e96b818f03063a22159c2b3055e0dc4138447f8b0211fa9f4c11302c14f3e08981caa797491416d539f899a15c495441e7845e0e940f3539b899a4aa2472c213030623929ccc1852137148447b43e787ce105a195d09b0655399e10a8e66a72b0b0c035538b8bae1b029c1c5210a914e062298432a6ff0f7425b8424a69f00c4036533f89864dda997c01b265d0e7619f839ca66308d40bb532f8052105a993c17d1ba145ae07f916aa617089c12b52f381de0912970c26f25bb0c4c15652dba34a0104065901ca5ab506c1138206a5930474a3f52c589960fa421d52b3a33a1094948c011002e0a52944cc8f13b608fc4aa46d58af61b542bb4a1b943618fa936c4c10c850d8e029805506c5498e099858713912bbe07492dd00dd2bae96f86d18da24bfa574c7ff25fd27d657789f50c02181c3058aeb15d22b5c92dd2f108124232920c6790aee15ec1f885aea46f133424247c18b2e072c38687c0a43730f41dd8beaa42f16ec2f75207890615d28f8c04f27593f163418fc49dff14dc77f91bca3d7016ca19811d005947862b08eaea32f0bfc9a7518185ae0b2c095517f844a078a855c051215520ae019810d03da039c0e5882b00d945ee110851f1b2d45e607f8059046e2652887c31301b5421625b83dd084541a6229912ca087085c87850318432058280bc221221d3fb694d918110253fa623280ff1a913c16782876e9f9303a40374fb58d1e49e27adc1d928213d267f490609e7f3ca42eb8ef889f3042c27c852c983f12fc12e8c1e9e3318842434f058eb623aa6a7c141285923ae19e839c91cb039c121905300d9235e2c38512919b3bcc464c5271df522de906806e909b213445b88e491870cfc1d5835e916f4c2c45b86071a9e235c46488eb08024cc446688c3237a161477fc8010f3e4b7a720c05f00ba016c6c7c69d04ea19ec1c64d4f8c0e101446b4d418caa0bea68fc317248a4afa680c5e917890cc61818330981305f460443a18c4e498a1a7c3a1069d00e6071803899fb03848bf4c0f8d46303a553c6a3154d337e343939e996f04549484cad8d0e4cba62dc05525c13166184901698a7014c8184c4d84223fb261dc21522f530e602992f2983f177482192b89813084c6cb4bfb83064b142218faf101a00540029178977702149204b078d062c1a5d4c5810ff12e3e936833d171d2d562de8fb680f700fc03d4b4d82664182586c5851f912c1619e812d24f528661889230923b393c6d8817f1d1123c6021807e91df0124026820491d33d1c2248dc2917f0db433f48bd87560f52459c6750cee049a456c0f30159224e9d6857a90eb19ec339838690571c3436c47cf8d161f3a3d2c5e70cfd1b8e27a85108aab0eb448e4543846e0f32149cca30b0a326a13ac69d0be5093690a855481a7511c5f84025804a102c371829301a64bc41438279004a10441fe854304ea09343d28519100e21d49bf930b105625e458688928f4b082c1068cf3044a095c84183350692196a126c54305260094069841125e20a1c13a86e307fa16cc1268b0d0e671a747ae92b2849b034c01282930a860504106948104161044978828704ea09e48ff81bf0a66093443a937f261625e4449424d804a150c0a0820d01a60934325864d18f1093601280d30526150c0a0820d25e20a1c371824d245a2eea13ac3970722050434e88bd04e91b8e14980d325e20a1c012841107fa51549c08554835713ec27f81e881a7034c012854303561b8c01080cf161a0e5c842814103d213ec13a46e3852600942a183fd0a6a10440698f5d005a04f4105820d03ae047413a86e301b20ccc84184850cb6286437946e3a4b20abc1c1427599e20e5a0d5c02501a622cc149854307fa14d4208802d027a082c0eb827505f622a450c81ab1f0e196a13ac29307fa10442a18535005a04f4105812303ae08341128f5d066a0ccc32c86550faa) (q (ReplayFast.packedGroup 6 0x546eb806d0dae1b8437f870b0f36537c6e285272a6237740ae84cd0f921374247939b0aae15c42d18dc7046e07341dc8dd2a9bf05ec6bd844301d6173c402800900da1b843cd81a329bd54c60bd852102be376c10981b51b9154be2668ddcaa5b03ac186844102f60d641b482af1ba6173c10f952d1b964fbc36b87770dfe201400a815eaa5b013ca95c2f3051554a66e281b101fa010c80e807d276203f403e901d02f60d640db8ddb101e06c46e48dd92a4e115c6ea552781de4554a92cf130f361c22a91c2ad004e05d2a90d4cf058e372c6e8836f2001547e08090d4aa3b01741bc867f216604847ae8504aa37010c80e5519901e3762a8bc21f00a60d747839047209e1cac00982a69e0f00340078f06aa2b084c10a95139b8a0dec6e953e5823e4f92a88d1951bb5543e2d18ddcaa1b375c9628dd4aa1705ec0c1950982e23712a83c52729ad54063bb94bf1eda3d5c6ea85cf089210a286bc31f09b208ec083950100ee371486b8dd09f1f12cc7c75505846e168aa80c0fd1b9e540415f82c51b9a540e6e890271b95540607d8dc900ee11746ed8185121553fe30782e28e0b005400b81610e0a0a82a7ec77d0efe3ebc807816100260a82a7dc05901fa036aa7cc39929e707ac0f154f1842a0c043e44b1996324314a7994ed83363742862c1a31ba12c660d08b189f0b0bfc8628dce9633066458c8dd929e2374c1bb837f1f0a375425f863f063a377a7c2c3eb1f092c660cf805b096212bc25a8dd51bae377c1f492c51f4e53b434e85e900ea2c62a79cd7b03860dbc6e682c129e553de91094f5896212cc6ea91511bb953ce6bd817b06b202d42568ddb03860dcc1b3836b1ba653c46ec84b1089a37540398cd50dae173ca7954f19b9253c408280ff1b9e35ec0e183d306de373415e8a4ea9e305b402d8d9503860dcc1b394f11baa0fac2299120a9e7407c64a54f1895a12fc9b18ddea9df0fa47c254ed895a12c425984b51baa37746ef83e91f6e01dc7d154eb9ba20dbc6e6520ba166482aa74c05d272a01ac6e5802f04ce42cc01654e79ba253961b78dc4a9c752b46e854e18f224102a6fcf131bb55376021843f1bb610f48bc807ea9b7175c21254d981f648846bd94cb058600d4a6754d782f23712a6ad4d3003a115c03e54d3819a115c0158fb68c7f12f431f8ddca9a308a43ea4703844e1c0aa67c0eb00dd06c602181b11ba1533607884e0a997110c21f8d7b1f2e376aa64c36f1ba1531e03882c1058e37348d28dcaa98b06847c454c38cfa19d42e785d319aa3752a60d2e1297f0da46e854bd88ae520aa4bc0550dee0a543c4801708e151be1e88dc6a67f083c10b91671bb94cee152902f203e000ca4b52b98bba12fc822872b084a005c95c5179836e3742889c0f1060e0af4221936c9f9f128c99f4f7b81da085c16f463f896245e46ec456f89a208dc02c831524260e9407d856f1b92084c6e2917523fe0dfc5fc93ca85bf175415f82ff074602140078dc722260a841d2831505ca1cc416f876b0c1e18fa1d1c2ff00aa0a548318f7b04b61f14172863f23fa3f3c30783a31f8537f62ea8dfd2027000c0079012a2e7021c25790bea2a308ac26885a2a28f3e9c6eb50b79b8a488c85b4f919f22374c10d93391b8d3e46266862128dd1d0e8a382a086630b0c6e5432f8962015c22087431f220cc416482bf058a35ec6e88dcd1b9643348138dc91ba60854197920300224cea197c7431f220cc415f8dcd01e20c0c19782e50efe1f148b9860f1f993e467c882c9057e0b146bd8dd11b9a372c86690271b920f4c6e94f918ba6110407884b122a23e4421254bb9f2210a28a8c0f1088212c49288017060603c43a1832d05ca174c22084b10e560a846e68fcd0c1e45cc3c190c28e87110407884b122a21d0aa5cc177296f37448e8c19f034635ec2238dda9b2b067c6e84c4fa3a223aa5fcc09b04191646a2891f90b21054628d91b102a12fde63783ad18452f0e5e18c4f07562fe25dccbf719220eac624493587660eb45db492b97860ecc1d68bb89247155449589348aab155449149059d8636540c38e6e9137241444d4d859b0a2f04a5ac3bb17fd4146073905098e331c44d28133169d495e0c18164a42f134c68085e9005610ea8aac2130a420592789c4b1087e138221ac01f08693aee06f9256829f01140a74e29809a053a6fec3071b430b0485f4d9f81d645526cec2811535366e269843a9b2314dc6584d7f82d2049a6bec645242d26f600a842292ff25fc16082bb1b3925fe76e82c71b4523f647e89bd026225fa48fc91f1afe0afc6be491f85820b246fe45558aaa247a48dcebb1b21240e481891b1309366615d82c11b3d360e6c1890a9b0b0eb47894d83949e08fc4af47a99b0a1ea415f8d8298e736847148d991b4238a46cd4adf87662b7a614cbdd18520eac6394da1858a0b1c15d8da09b330afc6cc54b38c620bbaa58c62d0fc952be2478feca95b03f40db8080a95703f4a41c04300f93d168f784129b8337042248f44a22b18a488a52718d023e0a76dc4f30a6e1432750c1332905390e7af8fdb1eb138b623593a69be337c47164e3b8d161d5a718c397070d185671d90a28acb11ac31486150ac91ea616082c91c8514c63d485309c4f49c47134df39be63a840f88e309c530b0416482c71db536f62eb8dbc9bdb) (ReplayFast.packedGroup 6 0x96c009914b1b8a0d746e98229046e37246ee880d0972147c6eb8fa708b2376a8a5c20f01ae035411682351b8e377425c8dd707d21884171848d0732452a98ac0b5019e373410793331ba64c546ee8235045637149a8d3511b914cce11b8ddd262b12e49628dd6a47b03b4074910b9b9206c46bd50e1841e08cc11782371b8a483c98a8ddc9a0301ac03880eb089237642cf8dd49873089c1128dc52042371a484c229046608bc6e4910b1b891d96a6492e0819f033c97044278cae3762067d4c9084e550c06744278192109c6ea95231871109e97084271b8a014c06a94d5055e54a434e85e31b9e37446ef83030362372407683591212083c1b483651ba619fc1e98ff10e761d948cd83c11bae1ad46ee856d0b3530e69708359036237242138ddf1b8a54a46e780ed18723166a5f8dd2819f109c6ef8dc51212083c6bd806518b2039c0678ddb21c248f47d786dd08a201ca213cdc51212032406a826f055a109c68083591baa548c6bd81831b920894115920f1bba4ccc80b552382f6546a999c7090f0209bc1578d010b9e375425e8449242131666e482291ba608ac6ee82251b8e242406a826f055e0ab421385cf06b2377c81087070f8a3162067cd7b1212060c0678ddf04de109a067cd7b0306039c1078a652a864ccc0018005006a314c6e58303019e54e46e7533383062424aa180e7041e4ccc035800d24954cce03280511212083c0739543215a40a46e38309045e374a870cd7b1bb6019c28f90e11bb9365606b80c908ba4ccc03e490981920354a918dc52a822424aa282ad003a365480e5545aa46539aaa0d5231b8a032406a817b2a8235ec80e801d29920ab2aa0d5231b8a03546e8902b06de4692a91c0d525c20d64a918d7b121201940c180691bbe372481582250456099c921920f1bba34042e78dd5202e149c25e953d8e121e04214552381920d640a981b11b9254a46e782c51ba2372c0208563203a05ec0db8ddb08ae203c6ea95271bb1530e1c88dd0921335ec06a82c70592372c6e88dcf234a0dbc1b48dc5019e37241798fd8884f03541578d011baa0ab41ac85cf041e242421392b51af611248708ddd097a53246e285272422495e7d88164a1c308d411b822b1b8a033c6e4442781aa0ab40b68dc5084e149c6ee8237045637248bc80ce884f0354156816d1b8a0d6415785cf041e05943848faf0f021b748bc8d7b089201c40048426921303541578d011baa0ab41ac85cf041e376c222890902da371429081650e123ebc3c086dd084e10a400484b100e2376481cc80f1af524266ed80c9207224246ee8235045637146e4951b019d24266808dd50a3a242281ccddb046608dc6e28ddd0a3e2422815c2c71b95019e6ed9223031e089c6e4406580ce3724113922300ca3742033c18f1ba2376c032ca6502f603540338dcd00ca37141b7952294cb12fc25a84bb1baa37646eb876b88b23e9a033c5d505820c1c10780671b8a089c6e480e71bfa10f4224844f1baa10cc6ec4067860e060c6e4822b045237746e9835d054a1cc43b58c5880cb060c6e482291ba608ac6ee86b5098237440a9922300a6438407580671bb240ac81c87e7208a48440328a6508b23752908c527085143861148dd3061208ac6ee86b5098208946e38085041e1bdc3b5877b0c8140e61148dd3061208ac6ee86b509821904815c0d701aa173ca6182b29873083c18484bf1872149c6ee82311b8e483c0428c52987330e481c801108561dee2e7924e819f35ec0738dd301aa033c8158ddf21c2495c1638dcb1ba2099c8d292492a820dc41b283590b9e17846ea867f08921dec6ee82311b8e0e2c3848faf0f021b74905806d0a06002440284251bb212dc9085257aa8635ec073820f01ae54f46e58035215a01ac6e386d704621bfc6ee92570a4e147ca9fd5111ba954f68158ddf1af6039c6e995411baa11243bd80731bba1b5c11886ff22170e2c6e350e1a056377c6bd80e71ba6083c06a8dcf06020f4c164832b06b2442c81f432b9af60b246e983d30602039c8d28dcb006a0cac172826f1eda3d5c16e8dd50b9e18848c58dd6a05735ec0738dd3041e0354a9e953f1b8e08c46ee86b52056373c16490e11fe20d6439f91a50db64e546e5502b9af6039ca9f8dc704623774a9e8dd301aa033c81582c71b96374413391a50ef649241b883651baa178c33f8125241540ae815954386b24b82815cdd31bba1ad426080e7041e40fc3e28c590b9e492442b902b1b95438607383d3059243841e0554181aa17a4921477b81ce083c2248527097a1dec5fd8309060237646ef86571b9d54fea9e820f1af60214aa08dd50ba612fc22486c72a7e0b1c1338dcaaa8309bca9e8d7b2a7e12d425d8dd91bae0fa406b84531f6d54fe0898085041e0354378553d81ae032406a80cf1af602cc18483031ba6373c137928b046608bc6e48dc51b8e060ca9c8dcb006a0b1c856953b86b20ab2a9cd001078a48b2a9bc05f242554d625684c51bb2113c07584e0aa6717a46cd552d846605e2a60d4df2982374aa6fc3010612373c6ef8105099242e20e6c35900c212c407594df0dae1ddc80f81cd0546493c6e642a388920b042eb82a2a9bf110c075817b283601cc9f78dcf0582372c6e6826720020dbca968dc4839b05ec2588d7b01d6173c2218057100a42bc21480110012)))) (q (q (ReplayFast.packedGroup 6 0x4fc46ed843d07d91b166e68013060a46ec6e940bd9b9a0c146e982fd00260f341838ddf099e375c2698dd507ba13546ee80211f0a376417f8dcf060a374c06180bd01720424014801b073248541d28dc70ac24a843878713208a1e24238860f268a372c12e86c5006a35eca6e94da9f0b0c1c6ef801309923e128aac221043a085c6e28dc71b92047400994ed02e5452e10b8f8ea28f175418382c105421cc43cd95348d7b1a7415485ee8047009c00994d70b9e008c1378dcc8047451c14c825b0046004c18386bd010e375c18582690996372ca7d80db1af6040415c8dc90542060c80f86d721391af61838053096a0a6412d8013208e1cac153835d0d7a374a8a3c0230442084c10f8ddd1b92374c2689234a21712d425f8dd910223752843c18304260424002920f29e6421a3bdc21f00a60a6436b877702a6003400a87c9060a0c046e68dcf22161dec6bd510baa524b8282cc21f00a60a640c1907f22161b5c36d87770dfe057c006801520b2377c3bdd2171baa1dec402510b85324386227806ca0ff087c029829900060024002803502be372c384903724921e042e788051baa17a46ef9059896a0c248234fc9857a3f22818c425208a1e548204da182f6095a6cac4d30026325618894fa92130bfc076825d0542403c9b08ddd09664a7c04391468fdb0c743b5c013079d138e188905887db039c067c18f00d902060ce873c80cf1fb46e8406580260bf418194fb1b9d004e0328d7b002610f4064948280cb004c0328dd90102375406b844d2a21004e0328dd90532033c6e68013096637740338d7b05824d42033c0651bb2004c2578dd7010237540338ddb053b11747d34067819e37340328dd9002612cc6ee82371ba608d46e2822b1b9208c490780811baa12bc6eb83e9096a377c14c818522de1c243cd84e3091e505c3228d9a802701946ec8299041e019c14e8dc9121235ec0098dd3046608bc11b8dc5241e377464a876b1bb6147c0b083ed0e111dae4848d7b22f224243b54c95992a01946ec8299010237540678dcd041e03240bd8185264e376c22e9227295a372c97c8dce802701946ec829900ce24246bd8c95053a37240678dcd00aa083c18280131b8a08d47c78ddc8027033c6e6805500ca376414c8c95041e0c14823872b010237541ae82a7002636546298d01830a376a64ac0651bb20a640408dd5019e373406b8087010a02e46eb8dc707d208b411782311b8a374c6ee95170a3e3edc22e8dda92130a746e480651bb20a640678dcd12120214001800d1b8e08b41178dc51ba6060c9a5916e92130a746e480651bb20a6403380cf1b9a083c1609351217e37741828dd32a8201cc37083ed8f36410214ec0651bb20a6403380cf1b9a083c0d88225045235ec6e38dd3010a0c146d0429981d603bc88540678b9e02046ea80671af6115c0408dd501ae10e2033c5cf0102375406b829900ce10e214cc0cf1b9a0c1414e82991ba65504882890880cf033c6e683ed1bb6019c160903100064c521f6c08108aa3752040c0651bb2033c6e68055041e0fb46e28233045a08d41138dd31b8e37746e48305010a03bc0408d7b08863e3a61cc06d00121092040c3ed1b8a30e464a81a1010132560328dd907da371411a8ddd1bb610fc28e8cae987301946ec83ed1b8a08b46e38085041e033c6e68055044e372407782331ba60c1411a8ddd087a3e3a1f6c0651bb212c40678dcd041e30e46ed8c951b9203bc1f685271bba08dc1188dd31b8e483c182835d010a314c0bd81830ed735ec2318081819202021f6c0651bb232546e480ef0962033c6e68055041e03245fd8d7b1a02374c1178dc7010a41fc3b58bbb208e4114214843d07d91dae83f80651bb232546e484b101de033c6e682ff1b9e1dac21e94ba8ed701946ec8c951b9212c40778bfb1af630e43b5507f819e40e62eb8dcc9a0301946ec8c951b9212c407780cf1b9a0c142eb9516992b01946ec84b1019e37340d88225045608a46bd8dc71bba374c07585271ea930e60328dd90962033c6e68521187237240d88225045235ec6e38dd301d63d5261cc0651bb203bca928185019e37348aa90e122951daea718dda80cb019481c43ed82f60202032c0cf1b9a0b041f680e71b92089c11282291b8a371c6e9835d00ca30e483f87071f5e001c80786dd1a02173c64a406587da03a46e780650cae377a1f6c76b019e3734160820f07da37542eb844925660c146e9954121c2441680a807287db033c6e682c10ed6083c9998dd7010e548ca9c806500ce377caa08dd3220a37149f8802907da3742882c30506ba40bc2e79104aa8308a41198dc903063712a9cd3331bae021c3b580d72a2240c60678dcd05824d446ee84512061548e9998dd7010e033c6e682c126a237743b5843d08b2376c033903180e61b5c36d86ff247e374c119822f1b8a371c28f920f20614cce2298fa6a62b019c0678dcd00aa083c81480851b8e08b411793149bfb0b041838dfc901b4914171476b819e373416080b526a2377425c8dd70ed610f42518ad48ed74ccc6ef80b526a2377425e8dd5101a1b5c25c8dd700e61dac0335351819e37341078235046e08ac6e293511ba54cce05a80c3019e373410784c114ca377411a8237262b42dc6e9514b86ba374a406d01f0e161bfc06180cf1b9a4c542e782a1054a) (q (ReplayFast.packedGroup 6 0x12c406d8dd92442347c08280ff1b921b5c6e78d7b0dfe0e2c0c18359065503161478d01038a4d4418d85990bc2371410c80851baa014c05e81090052006c0108027002603147d79169202e377426a85a50a064b2c156535191662e2c2f68679024d47d62628dd89a030a3c6e28d0126a237341ae8dd306b2004c8fa50bfa02642fa9a8d5431a014d2e0668fb6a3a30d747e98dd2a1c3060c6e44d01851e371405e81090052340425684d1099613146ee8dd71bb208840438299209e147c6ed90e108aa10da870cd0109a237741478dc5095a08842628dd90532042405e84cb1bae021c827851f1bb6314c0bd842f0aa534060148fb7051e10f46808faf0dba115c6bd934b1b9a43846e791d108aa488a8e8d23d28354386013801321c20c348e8534b88ae35ec6808faf0dba1c1c807843d017a4cc49a58dcf016a43829a5c43d017a0b0495cd2b900dd4cc615e8fc92573001c14f4d01851e3714680822126a23772680d3311ba610f41478dc5017a0424014802102be340421d8d7b0b9e488c0c184591b92376491a829929ea4ae2998c43d051e371405e81090052087c0af843b0b9e34046bd9223030611646e48dd929ea0a6487092b9a4da3734950c5e90cb549b61609013205d34060d8845d1a023722870c30b051e371405e81090042004c06d881129f603740808dd91af637240c1821302be314c7d780030dba43828e8d10b1bbe17a41575169804e54ea3a0c1011b92060c3e1872e851f0a3c3a09139862e377a3a0c28f0e8230e61858dce8e831d046e68313051d1d0615f923d18720a3c08e8dc7010a02f489c8ddd098245a46bd81b11b92015491e90630e820c547f88dd2a27344e425a84bf1bb241a46ea513980aa48f461c811d1b8e021405e90630e8244e46e991691af606c47f88dc8a2d330e402a811d1b8e021405e9047051e0364014801322d237542ee92b9205e0d64a5c516988763edc2e7843d217d44e691e82de98730a3c06c80cb023a371c05e8021002602c410e8211043637746e48dd31f4606c491a83191bbe35ec6e78dcd057a1fa46ea936d2226111c6ec80811bb51fa600995368ef3532c9b68d7a851f0a3c6e98013079e1b161b58dd08c8712b4084802709a613542678dd51bba375c2b092a107ba1b12147c7791b9a015408e8dc7010a047c05e80270752086c14785990c8612b426984d5099e1bdc6ea8ddd1bae1e242b083dd187211c2321c28f0b3204746e3821b07521de46e680850242047c05e80270026190c2e791651baa1f0c7d885a30c1e18846ee8dd7097a1584a4b47c380260afc1608dcf29f635ea321c28f023a0ea408f80270c86375c3108fb08c8700a414786431b3637542cc811d1b8e021405e821b0ef2373402a87c30dee1e241ee86510026183c8b484708c870a3c2cc811d1b8e021405e821b0ef2373402a8029023e04843e186f70f120ea40138ddd0fd2375c2b08fb10c1e11c41ee86428fd318843e2c57709191f0e9a88ddd097a190e6cd8dd48b33008400980dd0532036c2648dd8851f04746e3821b07521de46e6811f017a008401380131bbe0a3c06e829901b6376426284c71baa37742ee86b50b321fa489c4599853237642638ddd0986375c2b080b50f861662147cddf0c8604746e38085017a086c3bc8dcd00aa4d2c83187c5051e37742ea86b50752047c08e80bd004e44e69368c398c1e3ec2147d34b005244e46ea8dd10ef237342ee8055023a371c04280bd0436411c36d9045051e4cc40bd819f23a230e46bd428f8ef237342ee8055023a371c04280bd0436418c80783a90242047c00d802706b20dcc153902f0cfe097415f92bf1b96373c2da828f24594d2e25f84bb2a19190e6ef87791b9a015408e80132696190c25684c12a1d190e30785cf1bbe371c10d8085017a418c3e286430d6a3774a3593518026168a9a5c11d0752047c0138fb1874e0b8a3bcd4c90ef117ae2f185eb0cfd1b16238839929fd02f617e8027017a1b141564d1f9bb2488408280ff1b92373c6bd81830892506a362cfb11bbe347c6ea86c5017a04240098359068e4d2c2e7864f0f4a04842818dc50b4a37748c286211bad4d2e05e82fd264f009c1574fb1817a0bf401382ad06123ec46e94d1f817a347c62c80bd00520c24a998dde9f6352fc05e4d1f817a0bf43bcc02705591b1605e82fd004e0ab405e86c51bbe0c2462c41679f62059a362c0bd05fa042401386c50992134c26a84cf1bb237546ee8dd70ef20ad41ac93151a3e371429390171f633ec48424d1f804e02f417e8779056a0474090838106f6347a98ac44329ba35ea913c347023a0dec1d347798d8a134c6ea84cf1bae0f7426a8ddd0992376405e80c3021200a400d80210b9e110421287790e1a489c1cc921525421e940928dc6a44f0bf401382e2a41f46146e246c585fa009c17182fd004202f4014801b004e48543629179855e1e962f087a48d8b00a41cc80bd05fa042400981210a0604946e2848d1b8e375c32885cf0bd2375440f85a51bb902f617e8021004e004c6e682ff1b9e02f436290bd05b91b166e683051ba602f436295051bb945be28185a48d8b37341838ddf0c42375c30783051ba61b141d28dc707320bfc6e7801305fa02f4a7d8d7b004248d46e480c3021200a42b092a10e1e1c4c36d878908e200241ee8dd5232a) (ReplayFast.packedGroup 6 0x34046ea828f1b8a02f4084801b0042004c2cc8dcf21b237640628dc904262fec6bd94fb01fa133480e8dd702f6021c81a40c5818a0cac0088ddd004216646e782b51b9a06c49188d7b066e0ae41798dca818b0cac0088ddd004201a46e385991b9e43646ec8d011baa0ad46e685dd0392005c1478dc5017a03141098dc903621de22cccd011baa0ad46e685dd0022377419581c9002e0a3c6e280bd00420afc06282131b9206c48c38d7b22263762195c017056a37346808dd5051e371405e82a7062e377c2ee951720c50a9e91e8c38802f00446ee8017247a30e40e440179a0237541478dc5056a37340088ddd00d2371c0848021002e084c0ae8dc90362347c6bd88cf1bbe375c2ee83dd054e461c6ec9113100a373c3be92311f5e33cca988dd0854f03648714017854e374c18a801706b20a9c3b58dd2802f34046ea82b51b9a004400b8ddc854f34046ea828f1b8a0ad46e680111bba0d7400bc32b002e377c1c984d50bae02f415a8dcd0f8640ba00bc32b056a37340088ddd00d2371c6808dd5051e371402980bd021200842ee8599208e314c81790450e5605ec15f82a71b9e005c12e90d9084a372c6ec844321be35ea2ccc0111bba01a46e380210026021c6eb84cd0ae23ee406d432b802237740348dc70026036419580870b42375a195c30b1b9e0ad46e6828f1b8a014c05e90470e5644e46808dd5017a177415f82a4856b0c4c0088ddd00260ad42388dde856b0ad42cc8d011baa0a3c6e28109004e190c6bd8443264e173c214877d1f5e0ab41ac929318b10ad62cc80111bba01a46e38d011baa0a3c6e280bd004e0ad40ab832b1bbe190c6bd81831b92233c6eb87ed0d950cae0348dc7024a048c0139178856b16640088ddd039201a46e3812502460a3c6e280bd0212009c1958d7b0362372410986431bbe1e941c982b506b2314a321cd011baa0a3c01382ad2a520cbc6e7432b851e37140088ddd039202f408480270c861bc410f8dd3004e0caa68fc4d521c5233e2668f9e8c8700446ee80691b8e004c04389691bad16660088ddd039201a46e3828f1b8a02f40848021004e004c6ec9187098e372406d821301fe35ec0c1859d0ae2375c04386f08393008400980dd0532036c2638dd88023009c0e48dcd0b320c64a9d81c91b9a166418c828f1b8a08846808dd50a4e01a46e38125024602f40848027202e1c243c08643209e021c0088dd708560e942e793a5056a188c1be867e8c87009c46745998392373401385990c8648f46e7830d119f347c3f6c5cf055d190e6e98d011baa04241478dc50b3207246e682210a4e02f482783130726377c35a88ce8b3307246e68359004e4b720e4c28f1b8a07241ae86431ba507260e48dcf1a0237542cc8ddf0bba0c2c1478dc50442149c05e81091a3e3c1c82746438392373c185801325f518fe0bd87d48b3307246e783110b320e4e0348dc70052009c04383931bad16660e48dcf062216641478dc5044234046ea8527017a0424827835906ba1fb46e941c9851e37141108d011baa149c05e8109003648f40e48d7b036237243218ddf0c7e40d440fc17b030a44946ed463f804e021c6eb863f0ddf1884a144643a47a0a3c6e282211a02375429380bd0bba0afc062463f80d2371c6808dd5051e37140848399074a374c1ae901721ca0efa0e4d23d051e37141108d011baa149c0348dc7017a00a401382bd018a17746ef81c9010e375c18b8393899e188417181e1091907261478dc5017a08846e88d011baa149c08490350726413a062d19d252210aa034c1c900d2377c0628dcd051e371410c80851a02375405e81090042004c18885990c7e036ca7d8101020a35ec6e48dd9030612c4a328c531bba0d648e8463f80d2377c1478dc5043202146808dd500a602f425684cf09aa132437b8dd71bba37643c083dd0a4e4c5421141c9851e37140628dcd03920d746e98359103e1daa0e4cdcf103e03146e68d011baa0a3c6e28021002607246e98643095a12c431f80db244235ec4058dc88c87373c91e80691bbe0a3c6e28219010a34046ea80bd0212004c82785271bba11c626a85a28393207c91e80691bbe03146e6828f1b8a08640428d011baa014c05e8021004e004c7c986ef1eaa072438687850a4e0e646ee864305c6036c30786211bae0f7423885571f713e4e6808dd5051e37140108013095a12c406d8dd901fe48846bd93091b91207e89c8069818a37341478dc5103e3e4c6e7923d00d20d74831c3151ba53e4e185881f9a0237540628dcd0bba0a3c6e281090042004c8b48f9301ba0a6468f80db1bb20d7426384c31ba637746eb90f5103d3e4e1478dc5018a3734034835d1ba645a43b540699a02375425f828f1b8a086405e808500a61bdc3c09063201e03146e685dd0212314c81782a7057e005c12e8dcf084a372c21e80691f2635ea8b4cd011baa12fc0628dcd0bba0a3c6e28219010a014c05e81090042004c1ac8d1f20c61bdc827902f201e1e0429382bf054e37746e78017214e10942208dd89a3f34046ea828f1b8a0424010801301ba0a6406d8dd9098e130c6ee91851bad03161899327004e03142d2c319065752fc15641c9851e37140428219021202f4629817b00a61bbc3868c3b039237240f58252818b07146808dd5051e3714010801326a20c6c2cc80c5095a))) (q (ReplayFast.packedGroup 6 0x36c14c84ad09a6133c26a8dd51bae377485780870efe411480782a3056a462c01a8dcb249202d46e642b580ca35ec16082c71b9a49246e542a3802600846ec80651af6133c6eb84d31baa42bc3c086e10efe403c822808709aa3774256844f05320c4405a8dcd0bce06c4a90806d1b8a05ec14ec7d521c106c60328d7b0022001401a8dcb2002099c905835906f2483a05ac0651af6004c91f82a325f6374a032c01300b201946ef81b1086a02d46e783110c96036a05ad519086a06c42e7829d1baa01946ef8059002612c422080b50636036c26782b51bae1e541ee90c689230d949054435886a373407e8dcf01fe376414e8dd5088212c40d885cf00b20044a668795208a10941ee8dd7008609bc9d64435853a10d46ea41b1853a37549278dcd036210d606580cd01fa03fc3e18dcf12d237620d8c29d1baa493c6e685d700ca377c0d88dc900b2004c05a8dcf00420c443f68dd901b6375c258844109aa0f748188ddc816b373414e80651bbe016400982bf086a036c26480b51bb110d60329138853b0a740328ddf07c2366a14ec0651bbe36546e780590022173c2f48dcd05fe0afc14e873f0e560a8412d825d1b9601042b7429d80ca377c6ca8dcf0bd2373415f82ff0b9e10d407f8dd9247a06c46e480131fe230e41968dd31b8a0b9486b84911b96242414e8dda89230104846443580ca377c269805900264d8a032c0650ba637542ea8dcd0b9e10d406594d3055d10d603285cf0ba637542ea8dcd08ae01f4900843480cb0194a8c42df8606411a032c2df1baa0cbc6e780651bb6538c03284631bb5019624888dd05be37542208299097e015c0d88f130f2a1e6c822842508520f7428e8dd71bba1de426680650ded124616f8dd5065e373c07e8441053212fc31980130be242e424884631bb63c4c3ca9045084a10a41ee851d2a5e375a248c32f2956373a16fc2df019a1244217948289230b7c2628dd90b4a06c42688ddd0996375c6b78d71041a12ac6448d5d13aa338c35a858909223e0a2d2c2df098a47b216fc05900220b7c64a8dcf057e0b146e68dcb0082099c2b7c3e100590b7e00982df1b9a15bc6e780fd217115be16f8dcd29aa15bc6ee8f0723d915be03281b11b9215bc2d28dd28adf130435a8ff10c821e0c39d42df80ca06c46e482df1bba085c2b78dd3192a373c91e8d011fe115be26081b11b92004c7bd8dcf061e53ea16fc1b11b920b7c10a82111ba615bc6e342df80ca06c46e48c951b9e48f46808ff11ba60b7c25a8dd91e0f116c8964d0180aa0164008873f0e761cac8cd82a12576375c12d8dcb07d201040164c9580b2004c07e90c098b3110425882491fae533261cc1b11b9200447f88dd31ba2067c82a496985fe12c422085d7299a1e54822872b22790a7614e81b11b92084c17f8055247a112c7c78ddd103f115c896429d85fe021c05d800f1bae0fa4265829d1bb6112ca6687950e564424150429d810e0a746eb47ed899e32523bccdc90026085c1088ddd12d2371a15ac4b129ba533205acdd51b9a0bfc14c84ad065e377c26784d51bae377498a80b50bae4aca05ac0110026085c1108dc91b8a06c405a8d7b210a1dfc3c0900f0dc201cc95c817b05691d9e11082232a251c163218ddd09660a649248dcb006a113c16386f1a2a601ba321c4d12219168600985a1217117762ee951506b2373c91e8011002652fc6e983d30c8637441b7837106ca3714a7490872495190e2ee951506b248f4008839906860efc3b387690db640fca7483811b8917760c194e68b434d640808dc9020a37642cccdd109c70d641b783691b8a41646e94393857a0bfc91e801100261b6c3958073266205ec91182b586b205c2153cdc5043e42da147c1731b89072607382b51b9102d600880130a3a05cc0ce8dda816748f46e782991bb2004c15388111baa039c6e48dc5072602cc2908ddb036a3742059c28f1b8a48f46e782991bb2004c15388111baa112405a80b1016607246ee90a7098e01746e687c30bae1c14a7e842483930a3c6e2923d1b9e0a646ec8013054e20446ea8449016a02c427181c92422017481c44e388921df43c08faf0dc2059498b8359000a531a1c9c01301ce372406e8256851f039c6e482991bb2004c147432b88be13ba15ad4ed0022004c0b9428f82f61cf20e4c01301ba0a646ec923d1b9e138c6ef881101b6375426180bd07ba375a062c2fb23f902f6224920280d3005c6ee84bd1baa12e46eb83e9095a45846e48d7b0306054c0dd890a804304142714017802612b42d140119a0237540348dc7002212f425b8ddd2672375a008c0691b8e0a3c6e280bd0212008400980111bba005c19580c51bbe0e4c26a80db0392376491090d901fe37246e78d7b03064c820e4c1c90b3237220e4c5a1065603146ef8393002237740e48017056a37346808dd5051e371402980bd004206c450c94cb1af6373c88c85dd0efe1e0480786e12662055403945dd9a02375415a8dcd299600840628ddf0022377450c8dcf0b4206c46bd91970b9e0a3c6e280bd00a6005c19581c9072644648428f911bad16860628ddf056a37340088ddd004216646e481b1143235ec15e8dce8b330cac0628ddf072600446ee81c9002e34046ea828f1b8a02f4084801b04262fec81a881f1af503160088ddd0656072400b80691b8e) (q (ReplayFast.packedGroup 6 0x35ec26c80671b9e041c0d89223051e1b5c37f91951baa405c4678ddc851f01946bd82c3002e0374227806e8363057c80a939482e30d640108dc5043e005c06e80651af601443e490470e3640dc0b881798042371410f801701ba01946bd80510022004c6ec9221020a37246e7838b07a630ec6e394f920a105c60108dc5043e01946bd801701ba031c00880671b9e37441b28371017a372c01a82c3089e42aa05ec2672415019e00b80651af604040334071804237146e9821f002e03740328d7b00e202d616092ee80e30d640108dc51ba6087c00b80dd019a01946bd92230306372491081011b9e0af48ca8dd5088602f4001800f22ba3f2202fc44d031e01ca010c011002605e4a7580211baa175c02f8dcf05fe01946bd82bd00423754008801302f205cc58c801701ba52dc360405f8022004c0bc805f0d8a374a02fc0211baa0044009817902e62c641ac87651b9a175c00b80dd00ca35ec18281011b9208540828dd9088649b2010c011002605cc8628011002605e40b98b1902f60d6400b80dd019a01946bd80211bb248840828dc90386373c1b7836b06e60d9c6e68dd319aa0af417f82150b9e4cea010cddb0022004c0bc817316320d6400b80dd019a01946bd844d0042373c0808dc90386138c1b5837306ce37346e98cd5060a08542e7926c8043019426c8011002605cc00b831f29da041a00bc0b51baa005c01084d122aa3772010c0b51baa005c0108dc5043e1fa46e94021816a375401080711b9a0bfc0328d7b057a0044009817902e60d640bd805f0dae407c15285cf2219017e05a8dd500ca35ec01080711b9a0af491e8073087a446a00bc017016a375402f802100e2373417f80651af60af491e805100260f840b89047010e375c26580db062e377c0d885cf20260a1621e8fa6836301c46e685d511b905c605a8dd503623edc0d88017016a37540328d7b004201c46e682bd247a134c2658ddf1bae021c21b85cf02e20e8c6e941b180ca35ec01080711b9a02d46ea843d08aa0e4a0b8c017004201c46e682ff00ca35ec15e923d00a200440098295205e001c1ac835d205205c46e24017802e0a3c6ec4017850a377401080711b9a0bfc91e80651af60af40d88017054e374c05a8dd500be12d47d18dde851f02d46ea828f1bbe12ec9998dd6851f0a146ee802100e2373417f923d00ca35ec15e81b1002e0a9c6e980b51baa017c7d14285804201c46e682ff247a01946bd82bd0362005c1538dd3016a375402f80130966130425c8dd91bbe375c18e903a802f02d46ea805f002629946ef80171bba12cc25c8dd91bae116481d864d23e506c60088013050902d605a80c103610a160b98b1902f105561ac8011002605ec0aa950882af05ec008801302ae0a3a05ac0711b9a02d46ec85d700ca35ec01082bd05fe06c491e86c1088e376c0088013267e37240e48dc5044237740e6c4c721c507260ce8172836300840388dcd05fe01946bd82bd247a06c42e781c901a312f406841b1804201c46e680651af60af42eb844911ba465c82680d1802e377205ec0510f92411c85591190dae1cac003807302b20a7a05ac0711b9a01946bd8021057a0bfc258923d08864e2a059c02d07ee0a42038c31300ba004c0388dd92076375c05a80b31ba902d60388dd900ba004c86440b380e2376402e8013016626546ee40b380e2376402e802100ca35ec00980db0992377c2e9830322aa4172038c05d0026036c926802109b20c7c03892a11ba901c62e780651af6113c010923d00260cbc6ef84d5099e37746eb90af208a1e043ca86e12082506c6d08dc8804300846e740678b32372202dc443299d008e15c825d006a533c14287270dbd00860328d7b0022004c01085cf056a008c6e685a12492019c6e5803500b637542e984491bbe01bc26784d50dae375c6ee8777210a374429394e52a0d016e0328d7b0e0a47d2011c021002617542eb8ddf1baa0c446a5402180ca35ec010805d1b9a0b0442980651af6008402e8dcd0582008c038805b1b8a01946bd8013053a20a2038c69d00be01749aa805b071217c46ea80651af6073421340238042008c068876a804701946bd805d1b9a0b0402f8dd500b602cc6e280110026374c7208305043e072497784b102f6542c6ec873d1b9100860328d7b0022008416082c71b9a372c6e8900104ce0dc424840218042377c0098023016a3732011c2a30042377c0328d7b0022004c85c84ad004637545c584490532376426184c72982375c6ee83dd017a1e0437081b12002372c01a843500e202cc0b8c17b02e106c60328d7b07ba02f43c086e1010e1124009869d0ece06c4363807101ce05ec3ea8dc88533004414c84351b964004133869d2415008e256830d0022004c40884311bb215bc0178fad0552008a2b7c0651af60c3400988111bb2113c14c86f0854701946bd8013054637342d0830d2492372c03384351baa20443828dd880cf01946bd801101ce02cc0338dc884e309c4157443580ca35ec2248035095a0044009918b00de375c36b84cd0eee3774214921129ce541a151c0211bbe004c05ad0c1060e01946bd801301b212b405a81c91baa204426884cb1bb237746eb844f22e6451c10e82231b8e374c1d2922d04ba372a0e4c4490d8102d60328d7b039202ca010c0651af6004c01083111bb2) (ReplayFast.packedGroup 6 0x5e40638bea82f31a740bc428f8d3a2f7c0618bd70a6e46f4400879f02ae2f4c0b881b197d605e63038a2a82e31004012415789e614dc0ab41558cea47548e381d302a9055e2c2850a81872e6c33a86891a56030c5d58fe310021d1c0ab40d1a38a034443441578d3a2fcc41292f082ab51ac2d140d18bca50ea063c405004903161408a9c818714dc29d853f1a1e330c6a7895481830b6401640b793b2161c68640b5a8a63432038c6a10d6d01a633d86730709019e25982230f91019618e923280c703b416f405f9cca07bc6f140218aaa248c1d983bb1249005e25980e5092615840e587130e221e24374846d0012023a009c0ef22b5004602493ac801b00341ac94c2801b004c6e680211b8a01946bd80691b92060c006801701ba004402f8dcf0602018c6e98dd504de1124a0d80670dae43dc6e3405f80e2374c0098dcd00be00846e280651af601a46e48183002e0374008826f00ce371c856802f006a54ac6e54071802e04146ec80131b9a017c0108dc500ca35ec0348dc90306003406180bf01ba0c2483f8ddf00d61b5c3bd92ec80cf48e45fc91fc802700846e280651af601a46e48183002e03740338dcb213a1b843cd800d018e3e146ec80cd0026113c820950e80cf00341828dd305fe373c00b80c71f0a376402f80211b8a01946bd80691b92060c06e80cb002648b41d28dc7079e113c1ac8073202a0e2a02fc017019a032c02f87c31b99017e0348dc9001a01946bd801300be374c18094df1b9e37642cc806680d3003400b81011b9e0c046e983031bbe0bfc6e680c3004237140328d7b00c6375403486d72a02149c68f8ddc80d3005c0808dcf00c6375400683011ba60bfc6e694d92a05018e00683011ba60c0c6ef82ff1b9a52fc7b6400d802e003403194f700d1018e0388dcf00ca35ec15e80631b9901a6006806500e2005c083802100d23712031c0711b9e00340328d7b00c60cc2038c071001a03040108dc5002e037406680cb00ca35ec00981050202442c6ec8dc91bbe12cc05a81831bba37347e98dd30f864bba038c00d018200846e2801701ba033406580651af60d640388dcd0e8200341ac80711b9a02dc26c801700ca53d408340b78042371400b80651af6376491081051b92202c6e74071802e01946bd80711b9602d46ec9221020a37246e782c30bb902d60688dd5096612d46ee8ddf0bd2190a038c017019603446ea806304ce00840328d7b055e17a46ef84b514ca37649108ddb244606ec22884ed120d018e1338017019601946bd82af00c60b246e74063802e032c0098105221637646ef84b10bd23752006c06300e23734006805fa97e01946bd9003205500360388dcd00c600340bd8dd106d20e3a006c0b50042371410c8dc700c601c46e6800d00be02dc1ba837d02aa09bc0624155802e031c00880bc816f02d40108dc50432371c1e88062816b018c0388dcd001a00846e2801701ba01946bd80512052001401a8c531b960d6414e400d8042371400b80dd019601946bd8013010a02dc001800d1b8e01ac1d286d70dfe448c0af407180ca35ec05a8dcb04ba005c06e806302e201c436b901f053e0d640aa82a1004237140bc83d118b608646e34155816a372c12e817100e21b5c80f829f00c6005c06e80651af601440aa81b10f9101c605a8dcb00ca35ec01a81710042371400b80dd019a01ac91181831b92488402d8070816b05c400b80c7002202d414786d705461cc4395900f0f02055c04394911bad055e0328d7b002e00846e281831b92488491180dd00a2411c94f81571bba4d846ea8443222e016a151c171002e00846e280651af602d40c18dc924420a3c36b804f05464c146e842a380ca35ec00b80c70022096c003802d00b60f846ea428f80c601946bd80211b8a05c400b80dd00a2407c0d887c90432371c1d292fc836302140078dc7263e0a7a05ac17100c600846e280170196004c0bc80b50432371c1d283cc816b02d46e781710042371400b80dd019a01946bd80510f92411c8148a210dae1cac0038073054210f421085cf087237520bcc0211b8a005c06e80651af6021405b8dc7263e1cba05ac17100c600846e2801701ba01946bd81011b92084c397835900be0214a37405f8042371400b81011b92084c0828dd901ba03340328d7b00a21f2436b807300be02d20b8c017019a032c3e140b5888654fa038d1951ba9018e0108dc5002e03740328d7b1ba6087c0318dcf020237240c18071016a3732033c0651af64004815406380ce01946bd806305860af40d88dcb04ce3732031c01701ba01946bd8051004237146e9821f02e2411c39590370f921c6c36b80cd051e37341ae92ef205e4cc40bc85cf00c6016c8868dd4851f019c0328d7b051e00d46e5829d84ce005c14cc0cb05590a3e03380211b8a374c10f80651af6014400b80dd02e21f2436b80cb0022004c814950b1b9248848d2828f1b9505c600b80c70022021c6eb81712922372a0d8c017019601946bd82bd055a37320b8c067004237146e980651af60b0c0388dcd06ba20ea038d2e100cf00846e28dd3043e005c06e80c700ca35ec008835900e237340b88087001a375c13791f11b96019c6ec9221020a37246e781830361019e008826f010e375c00b80c723e2372c0428dc7001a000c1ac80211b8a087c06e80cd00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8940f24045808a02aa23fd28904a63b0a21cc6a11ac510d6020807e87e30fc424544278c4e3f121f3c6871f050f7e6cc8da7058e3b7a1ded4371f1a4b0a1d1c16d06863f721c9c64922910e3e9ec84aa828f00a400f814686b74cd41ad854519ed0df626184a509110d8e4e08d0886bf1334917435ba66a34a2182c30512a50cbe48e832f1c3a06346c5432f830e06046c34305a88624fa161c6750cfa0e1a15ed2c9070d0a9e8e583e70c490a8e02e80bc84c34b5c48241798b0e04cc966851282b718c404585891ee505561a180d081871a2433b86750b9e030c0bc81550546034415e815b04c20a9c299853f23622532153c5cf0cea19dc34480c302f2055415182bd02b609840688681054e0b0c69b840b28ee3372153c0c30b9e19d433b868902f2055415182bd02b6098406882a7081634dc161d30117110a9e06185cf0cea19dc344817902aa0a8c15e815b04c203441538d37080a32cc21e8024854f4c04612426185ca04ac30786a309ee163413091bd103a2d2c40087ff06620ea41de87b50f4e16041d3852b038a15ac1ee878684c314cc29f82c323620a9c1ff894f127a24542c0906482b70af433a8677054603440aa80c3060a056c57f82610a6614fc8d8891084c316340958677109a46f440e8331075216041d38ae703aa0b64284415b82f20cec15e86750cee0a8c0aa850701861a8c0f586810d120cbc8de88010ffe1d1c3da87510f4e0d8c1ad84f70b1a184c4f2852d103a14ac0ad83a907be0d441a983a704c200ec09b81c50df215ac04386be86b7030c33a867702aa0a8c06882bd065e46f440487730ffe1d447b388010e8e0b4c0bc833b0d12173c4698d3b18f635145ba91dd1f9641ac30c80ed0c6e057497c433189ee4682197c84d0a660b0c1fa8407059e201a182c1550cea0c1429991b128710c1615e80c30cea19dc15180d1171216340bc881d07662d1a15ecb7d0cea19dc15180d11a3605540bc80c30d461a2415e87ff060a0ecc63a42bd857a3f8a182c179067619d433b82a301a2346c0aa80c30d461a2415e832f060a25e2197c33b057a49ea182c6890ea20d847b38fff0442141c0f58675025200ec085851b060a154c0bd9110857b0b0c1ff840519b2348c316847e854705540bc80c303d61a2433a82a318560cfc1dd82bd060a04a45be925520920ffc2028cd91a4618b481286a30d02417c3fb874502263d9c7ff86b909821f042ad8fa8860b1a2433a851b0a6611548de8ae50ffe18cc3a88b1a857b0af416191bd10021d1c82f8b7c858714cc8d8941e857b141c0f58b7d057a46c428d941f025249e215ec3bb067e14cc2a9881d24ba49e40bd82210076042c88842a38546055406382b9987a181c51f42b58c0a30f2151c1550a0e05e406181eb0cea0cfc1dd82a505460ad48d88533237a497440e880102ba056c2c687470eb62e247da88eb20be072c01d86fc856b0eec72387ef103a208429987470a3604a48308914854705e406183bb02aa19d415187ef103a208429987472362146c80d9438854705e406183bb02aa19d415185330a3e46c428d943902524952151c675018605e48de88010eb60a8a153c5330a7646c4202893882ab05e406186890cee19d415382b501a20554610833f07760af415c87ef1042208c3a3875505860d7a16fd3530da90b0e53b8b6f0576417a15cc3bb067e1a2433a858b0a3e15dc1b081c50ea61d6c15c42bd877646f440e88010b161d6c2bb81c5057323ac5b741558cea19dc0618179054e0ad40688537237a1ffc7b381550fde428ca5a41558186162c0aa817907660eec15a86750cee03445ff4155856a19d42bb81c50aea030c1538537237a1ffc3a886770d3a05e40aa80d105722b9431982bd05860a5ca2b8b3485871f2c2008c170b0a3bfa15ec537237a20043ad839c8573341c61e921b271a46f440e88010b161d6c2bb81c511d62e4a15ac2a702aa030c34e86770572341c69b938d0b1a46f440e82b524350ae61538179018619cc2e68279057233fc5b7926918d90ae629b8eff12f24ed215acd07235e34da153ca85054e31d40bc82b515f604ac1938ff318550ad60bc80c318ea0ecc0aa8d2319ee213434e86890ce614d42e68b7d072209e419d8f8b0d9e25e40a9823b2726510c9d88139250d0a9e63a81551a46030c9a98279150a0a9c57d82d316fa22c461542a784f205e40618c7507660c9c88f8b7c82ab05544008607150a1a247f1853714ed0a761b0851f0fdd05560bc80c30eb6513c061829d27fe1ed43cf86a30d0205541538afb1a3615fc27a932927260ae415a94b119b10ae63cf8d46856b029c10581c5233e13a42349264854f1e7c0aa80c30cee14dc27991bd054e2bfc563858d0afe334a153c4f30a6e1e7c0bc80c30d461a0415382d3056a163469d85ab13ca2e2215ac537237a1ffc3d384f30d461a043448677103a14b41ad87f50b5618746698d3a854f4ca4619415582f2030c35186810cee19d415381570a6e13cc0688c1702aa31042d589e516690a9e0688c2a854b0eec19f81590a7e243214ec74702f233ac5b7829d02f21d1c675875b01861a8c5be8b650a6e0a949da8b06854b0b940bc80c30cea0554151812b16690a8e3f883bb038a473c40e42a18c0e2a1214fcffd07a90a763cf8607150a055c53b428f876651420bcc69d051e) (ReplayFast.packedGroup 6 0x3f347d8877f101a52742464c5d80820c6c80e80cb248623dc96d869d00b2099c05990b3017a087c1ac90f32202118c22b84b50962347c6448c5d1d9a383ca578e569a3f12bc2588e531c163d0476481f30c8641c440940b3868e02ca18dc80f04ce0c6c3928bc50cb50c6e18d8d3b00b201dc68f869d0082115c6a383f71ad6366486683870e6201926ccc04104ce016418d84571a8e34ec2f08d7b00b20104133831b1a760fdc6b592871a3e118c6cc811b0379366613380591a760c6c02084571a8e0fdc6b58d95a04e0e9c1a44d719ae2057a6a5c1ed002d351e1338f4305210c6e13382ad063640046ca4d1f901e099c02080591a960a440b5928691ef37142318457101e010488090df25b64074879835901ba081468f8d6f1b32351c64a8dc7102605f46f790370e3e090c47b8da11e7a0f4c78b4da19b4214841e98f149b8f3a9c7698ecb1bee07c40c0909a9a8f10f422b84631b8a347c020880f2202437c8798d6f1b32042c80e80dd25b61a741ac805906ea02f409386790bda32246e38ea71da63b2c76782191a8d371e109881302fa40dc38f8def048936661338e691d363a046f38e770422062c6cc83d31d22409c7434d6f80824b6c34e826700b20de405e81211add347e88090f3040a203c7158e39001a07bc6e38e211a3e39326e3ce55273239626e2c26700b2010414885cb25c235ec9274da19d22148479d4d9983da00dc8779140968700dc0c58b429b2b203c32d4d2d99124b84696924e99130f8c020805904ce4eb418d91a51ad632242008d3a9b1712d42704d87897e54f26bdc3f7250e04949654d718a4254f208dc11b1adf48141484d4ba0020ab418d865a9a5b34b469d4d478a42059a69dc04121a534b622b8f429a3f067c1b792da9a23046c7544d018d461aa462a4cf1819a03242d14cd3830e44140b04c95992a0864109821f1d45325664a8211043639c264ace671cc1322e343858702662ad202ec05d005a0abc1568503240932262678bc52552140c3d24c63899e3c6262ed2e1249e1a746b592c3274a122c9138c5b83c2140c0934c41810a42c2577c51f0ebd267617f80e91f7a2bba4a1c2c1089e45ca479c94311e6267261dcb9b0b1a2df261ccd2d1aad30967af8f691a8930560fb91b493631a8c4d84299853201f25fdc059007e51fa5fcc04308352ee65c3853716f116660e28598973b0f2490a8322917f35ac45f459981f601642cc84810af215ec7d18b778cf218925a1c10d03e244d2035c03301ce06240354b33a83e330258dc51d0a3e3a3258cc6770cf617ba583d3370955269e0e289a6953f0d1c868475987561d645214a5195be3052524c0fb0ac52786162907692cf259c4f049a79e0a0f5a4c9cf9b0375262605284aa930f261c303860b18b9261e5248a50930714d4943494391e6261a489c0850ac212e4a1748f39326269c1dd8988825b04b447989129233124c48c412d825a04bc5994919895e1ca2480c901130604bc0968b769203250c4808133123129f609387d094cb4b9c839883c944328845724a4387560e724c9c3ad0756264a510c9a1075a26624e7c5870266273a4d0cc6d0b0e26824cfcc631686498c4cf49979482189c5214927a7a2322a479c927132e04c44794927826604b44934319872e0c624f2cf4925cd270613c93b2932b05e44d2496983da518a1aad26706a925561d6881c929b486c5dc4941823e54b249fc67b0cee19f49228264927b3d347a78e151b86124c75d492589ee163429549238276050c016491d82d651823b0c2110ec11bf608186fc8c8308443204917897a484248ac0ef1e25244631582ec921b160470c490981d2506a483c22b04ad1fa601387e88fc719e43f141fb8b0e07ea482c4b725c91dee22c877a8e83113c3a0459980b2166247ec2270101072611381c891af037c9a748d3806250b2454c30f18d5224e0c0917a90a70174887448983fa122241dc22d201520ae07c949490531a8c72e482584d222a23f9c6850fe520461a393ec8cbf1a1c32f480b8d0a2e723f6c0ed18751fa600d93668fc71404a2547d5828233c23e1c62f26bd1e26074918c8f0f0d143f147838c0a2a7a3bfc57327ed1dee262908288673e9c21984aa8ef303d48c9476b88a644723b3c0f526591d960258ff48ec30384a53475f84324fa21c0c37907020faa3aac04907c6129c20b4741806a0b1ca67473d8ae23e9239dc3170c42469a372c0e30dc91bd633a934c8447088c35a86f48e63139c325842f137d1cbe0a2813d0fa11cae53e86071a211c9e03b809b020d1c4e88684668e2313ec6a7470582524ef237ec4c900c91be609988d68de319f41a1834503c6224a376c5bb0b7e0b8a1a6c11f06991b7ea5283ea8dab12d43764319870e0e2418c82708d9f0f2479041839d7a39f40c18da28d8f49bc8de46c580d217ba360c2350b451ade13482908d4312c45fd467184260912321c18b25e519060c4882a8c6f0d1c1a292868c3b16a434c86708c2f01343b084188c270fac7db45e9804e00ac94791c30831179e026913e8bbb23f42ee812f0266245a2eec941025a2dca2d2c587275d1686024913e8b3303ec945456f897a147421194990a9115ae1d583bb18c11556821905307d914b625c921c8a13012c023820a8737185c3af839a89c718b43148d688923045c0f24489822e)) (q (ReplayFast.packedGroup 6 0xeec0e3864f0b8e1fda327c1c70b06193a3f8d2e10f95193e1e5904b0fe115ae5288bbd14a215ac5fe44cb8c9e4abc265917c94a329441d58adf17a10b8692282e09bdf0d0c11883a69bdb4f9c1c64deb89a2184a440c5ab110137a66a5851a9bcf049c206802c996b26a42c48c9a9963032c7ca4c1f87ba307a53dca7b04152d668f4851b09fe13f420b8de7009229ea486cc95193a32c465a8cc516b2160448686871ef9379e3f084169bcb3d448da47d5a36206d40a091f70faa012420b41678442042c0b3484d845e50d2331c84d0cc523de42688f69bc721349b24de1909a4e3a0c2c84d030902f642680bc816721340594765909a1d92491c84d124522fe42688be923b213448e4b9d909a2e724c1c84d13051cbe426872e8de3213437846fd909a1bf231bc84d0c6d0d7e426835e8bd321342f447d1909a1f421c9c84d0725377e426903a802321340084ddd909a482a6edc84d23e1019642680649bb32134a4e4dd7909a4b2a6eac84d2935374e42691b69433213450c4c1b909a306a63cc84d18f10936426824c900f21344034d6b909a35aa6e8c84d2429373e42694329b9b21348e14dcb909a50726e4c84d2741371e42693ac9b8b21349434da1909a4a2a6ccc84d2461365642692129b0f213491a4d7b909a42f26b8c84d233135be42691869acb21347d140db909a036a016c84d0059352e4268f5c9a8f21347b04d3b8c5e0a0c6454d2d8af214049c34d1f8c5a189c64f49ab8b0e26a2356cb9713561ab46654cc78c0e17e45304c89909a0b64644840f0179322642682d91912103c1fd949a818310340604c958d46330a644c3a523a931767ad886898b3213405e920700590306426841723aa07840604c3b84b6483253dca7b041930663538f7e97532134053891306660cd48fb820b271e13949328477099a11d45d48c0583ee2bda5d4c027059e29ea5c4d3e502e52da648d81f3123d2c6e258842295db1a9c5d44913814e0bea058c0b100d91b4629b86d10b0e244a53ec2170489246628c8d42922f4ba433c91c6922714dc96f48f785b202f23f0c04d0fc1203627d8f629017009c92284fb03c917ee2fd880b1aca1824664480b8c0617f466345fb94c62a8c2fd8aa48fdb19ec33b867d0be62da45c54669980a181460c435390160d4c334866f27ad1e6631988888eff2bec29b8af28ed300fc03e466da4c631ba13bc2770cd9159e2b38e268e6727344e2858d13b51c1e7098e9d1daa460c72d45679be607cc0f68dea897730ec5c44435896a130425d8f4a8533010c22b807d00bb0f8422b934a80b3010402e807d019a446c02c804104ce017414c807d0196490c2b385e105221c1c34e843522c60d0c1a4443580b20104133805d053201f406592430ace17841488707086a1a743318a4907f635ac0168bfb259604946ca854d03791c1e1fe87328dab3d1c2208f4e8cc70de40c2951c8acf010402e807d0196490c1338d47053105962908d8702c90fbe110852724ae245a1e0c56d099a0fba1dfc62527490d6e7628e0903de3ad218dc1c720cd059e2938166860b11ac57642d58d0238fc1e586630f66159c4be4091895e124c26d906f0121091e1ad8304830b19fc05ec5030a0200b2059c67914f90176020826700b20c6c96d901d0196490c34e80b3017a1fb402e405f85aa1e4a02ec18506364b6c020901d0196490c34e805904ce02cc22b80bd021242cc879910111ee35bc12390d30b963d0c6bd805d19123ee47378e651d0a378c745805f0422005a123c0410636407406592431ade23dc0c292db0d3a016413380b308ae437c05e80dd019a0324879910108c610f41df8d2d048e351c8b787a4848f409c1238e951c3e39c47468e931d1e379458d803703e6463a123d02702120d646a387a5024a140c64a86d50782091c6f88e6b1bd23a6400b8e9e878337847418e7f1cc6352c70d424787a6091c7128e9703163162123c3d3060241043cc87970ed21c841e082470492385c67f46d59cda39cc73c8e751cf6398418080570a3a244a1dfc04104ce101414841858636010480e80cb2486099c3bf804106364074065924308ae118c02c826725b602cc34e880d11ee0efc05e810906b243cc88085ed0cfe322427f81250a061b547dc87071a3e0612383c153042651741108eaa830b118c87985cf08ae10f43838df1030a37b2383c46321e6081431989d9137223ec2a28ae508fd1b5618d92db00824074065805904ce02cc921869d08ae02f42f6867f024a4b6c020901d0196490c81382670da906163838184901b4b6c020901d0196490c34e826700b202f43f6cd310eff16cc14843bf80b20104133831b25b602cc80e80cb24861a7405e83bf1a6216cc8c843bf80b2010413384570636407406580cd24864b6c34e80b3075242cc3bf80bd0212118c06e90f321be440421e88f718ba0efc33c81250bda1b5632292be830b35c4290818512310efe02985cf06b24b2c3d292050dda433c1cc82e5101a0efc04186d523061fb472581852a4d1b5610f80530daa1484383891982ce38da36ac0831db23b04768830909261b521dfc21f001a0efc6fc8707830235c21dfc21f02fa204c6b887071c061da41df480d80a620346fa8e011c16021c3f6480d843e014c4068ebf1c6a3b2418080371231203604180530fda460c724477fa586) (q (ReplayFast.packedGroup 6 0x2cc46088668853f14cc8de88090ee61a74a3983a9053d06be0d1802f01461a740d782a907020ed427282c70cb617b433f83371f4e26246a543b58d3a028c0d782ab05520e0406b83cd1252261c6f28551076a0dbc79a8f230fea0eb460543b581ae03341da85ed0cf216f48d8892304aa520c0dd43b581ae03342188299124606ec5ac825487030b1c88d85ec858f19e42de83ee835f17c42f7841716a9068e05183970aa6507c1c08e390aa22a6427d8e1f1b9500be49480a30d3a068c16384cb03ee30542a884350a6620741d49473005e139432d9297095500be051869d0346132c60a8551125210d4299881d07520b1ca3983a7055207dc4c38359005e0e1c95881971d8a12641e984d70cb23c42017c4cb182a15444948533103a0ea41d38987076a0edc5a582c70d161a8c2e781b5035e12642f686790b7a00ba24cc0d7019a44742f5865b1a96203410680a1066d10d634e81a3099607dc05182c7130e105c154843509ca135c2068df6886b0aa434e84cb182a15440fb80d712521a2c21a91bd103a3cd47a687ff07520edc1da836f0f4e0e9c74f84990bda19e48d8932f03c912660bd80cd083e44742f584311e9e13c414c89230a56370c7718e5e886b1fd452844178be217bc21886790b7e0fbe491851a858f0e5c2a9941f070238e49ae8550834724a434586a30146261c34e85cf06b2184c2f885ed0bee0aac33c85bb0b7a07dc60a85510702248c28d8533169620741d483b7076a0e9c017840d0fa2076c06d84eb0cb642ec255402f83ee4cbc20b82a3005e012402181a31e623cac7758e091b66037c163918a834714cc60a81f7130e068c0da8d8d07de079456a865b086a0c7c80c908b05ca1c1c077850f0e52126424d8e3e8a1f38346c086cb1c210fbe3ea812a87030e5c2a9941f1e690ae61cb8387052708d45c440a394ba0e04319892905720e043198a5d12522d2c2a8864515ca0a4c1f78987075a0ea42c5864d0c96143c15486ad1c4a31e454c85a108f200b409f80a28b4315e40e985a08d5b07dc1d381df0b43036c27580988aa324a456f83eb8c16181454a4099895615d404c80bc8527297449491bd10021e7c2c58b3703ee0a4c305860514f229b45868a868527162c494868b0d4629741498adf26d60faa287c3ef0a9a0e04494898714ba18cc57283ad07522d2c2c586450c9a192c34e8385071a05b40cf80db082613ac2878fa703ee36dc51c86071819143e2c5869d0c2609d46db86790aea2b7a1f7ca5d070218cc4948ae50752261c34e839707de0af61a182bd074d0fbe1d6850e87d738fc3568b9e870329741f7858b07020ea440e892887031a741f785e70a9a15441c08b8b07d6168c26384cd0b411ab664e86ac87d71a742a8854d07de179c1c085ed0b7629742c58929130e255411582311bde3894103813f02721f421c0c4d11f6e168c00f838107d60324115807d17a30d940e045e78be217bc2688b5487df15342a8817b14ba261c34e85cf06b224a48de88090ee6179c1d4881d053e0aac1ba837b06d23a245e88f290a4e0fbc3058605150d2f467d383eb0c2617ac14c80cd01ae06fc0e083cd1f424dac12a429f8be217bc2de9121053d179e494854d0aa2297434e93ab17a20d942f383eb180d179e494854d14ba4eac2a88bd106ca0aa434e85ed0b76104c60284e50bcd30167e6913f009e012460284aa8bcf24a434e85ed0b76104c2a68a5d275615445e8836f06ca0aa415584eb01b64e9495f81db1bc21f442f380430375301e7d391210b4316842094bd18d3a17c458c85ef071a05ac3e88413009210ca52ecc0714ba181c5e84a5d94ba14dc52d4b37930e0eb47204551930e0e5c9c985511c7224a4724858b0b3620744aa83a925ee143e59b8b310a1e30f2724c397272615442098e391c920aac494869d27560dd41bd8e891c9a0fac7254e4d872e24a479a93ab0bda3ca433c85bb0a4e34ac56f860b1509392e7d391210b4316842554e498d3a17c458c8fa707d6184c8908385019a196c9329170948318145204e25987a181c7124e41966e2cc43348585182320cc4cb86290c16304271cc2531d86360c71bc6070c1632ea15cc343130e2b941d682b89c6b15fc6194e2b98f204fc0dc4e27845e02ca712c999132e26ea5cfcb9f0e55327668f8629193938866eb8e1f809a146a70dc7bd0fc9301e30586050a8229e259bcbf70c0a301a598cb310c0a2cda695c5750aee07dc92c496b8c9610bc2f849299eca355a3fac60512d5143ea2187f5128a34ac345850e8feb1a3c70d87f51251387611b80da8feb1aa427985370d024bfc3fa88008a1f04c47f1927b100219bc28747f58e8e0cf482f85c50fe9386e279813125fe143c40048b5916a364a70cc4071ad5385e2c1831a9c2b49641e68c6b046e07042bb80750179384e1fa89229c1f161c9e94e0b8d3a13c433c867d04ea0e3420f81530a5d380e82f91f920ed27864f086c69c030aa413a413d827a00b26b4c63315c9143635186a51ad10d56279813306aa14326fcc16d01b537de6a585ea9beb161c4e94df3822e05226f8c17d202136463a89456994b15fc27a943120c12ff65288cc0935726ac6514bd19b22329256fccb30b1a32ba528ccbb0c0e297a3acc0a704110e761dd8f6720961fbc2c58a510739185630a87590b1629460e293408c9f) (ReplayFast.packedGroup 6 0xb749b586ed0c661ee40d1942125fe1ffc40487a70ee60f541eb831f0476041c0a782750cf201242be81e10fa1053e11d841f22ca13c4281852f029e054c22a81ba8f7301a457246ed9afa17bc33c8d2a85bb0ea4034829f05ba17c43198fe315ca20040d193730f3e1b2e96f852b9502181c68a42dd805e00fc4b583d300ee0f141e1834305ba14ac2169165095614147d08d710d9514ae017842d0d3a35f46a6803f12d60f4c03b83c507520d0c034829f0b621bb46bd852a8ddb18cc03491650a0a46246398ae515390b7634e8d7d005e25ac1e283c30bde196c2df8d7b05b91b2e22a8da88d831a746be81f7068600bc01f896b00d2116c14f935b071a51cc0cf819b032a05ac0b68fe308ce1b0440087ff085a18cc326879f0f4e036c8b284f10a0a382c6c981a3068a2b9436584030956376407b828d1d7231cc3eb8a730df22842365d37b0a1633da034c06913951b066be85ef0cb616fc6bd940c88b700bc01f896b0d3a35f427686c107520f4c3dc86330c9a019406d86cb08b61bb413a445b954e13a414f868108b611649ba81291fc62b94400880303461e3c3cf8edb173e1fe2365c02f12d613b436083d30f72193492c869d1afa0ea427486cb248215e4a0b82748f731a74017896b09da1b041e986ed0bdd1ca61ea94208e0f207425d89c919fd1bb618a86ec8d9701a43348b9f0b6233fc40d46c1805e13b44b5803f0d3a087c2f893550c9a37e41c6466980d2343a15cccff25d5087e229802e80d34e3429b82a0807f00bc34e803f09ce192c217896b0bda153c2f3403f80d2162c017869d0cd2091c2a782b90cf60de41b283751d12168c064822b04623acc04281130d823ccc45d83651d8603bc1ba8f2106f23a2410f8359085a485c6b58f37096a0c24629826102fa00fc72746c188a617b431986571696424ca1042b98a9e19a4034802f0d82179ca82869d05711b0633482ab00d200bc34e84ed2a0a036c11a8e30876b107c2f584f1076919a603495050bef168c11a87ba8b431a74360838c893343cc04f929880d300bc34e854f00d2139c325842f12d6179c2f643b783460d1457283ad185a181c51d4069876e0a7c2a78247005e1a742e783971fc61ffc40487a70ee601a43228d7d0cb63cdc15584990cfa0d0c1bc837527963a2479082f500a60c2470380830bed01a614f82471fc61ffc3d3854f072e0edc01780690b4212622fbcf211e6a3ccc259865b1e6e4eac18f8223284203bc1ec44998bce0aa434e83590932485c233940921e64074859841b030a547470380fb17f6123c7448ec31fda393a24cc69d0bce19fc2788f331e6a10f41ac85ed0cb6107c24c837b1b0e3a2476190410f2a40dc4098e4f1a62350a2f3c5e30bc2119ca048fc10cb501a62a78397048e1a74034947d0b430d0c49f40699df23cd434e86790cf616f40348389259208cc75987c502e63cbc2be9189022a158425d8e471dd2393c09882bb14e915467d08d891c8d14ae3de8e3e87a70f0c1e943b7805e1a741db84318b7619142184499853e1a741c393ab02a614bc0d144178686077c1f7c3c5074d0ede14f82471fc620043cf854f072e3cd401784ed09d21a741db83ef082e0aac06d8431242e3ca424c837906ea3a24790852703460d14287c3ad18551266123854f072e3cd433f84f11ee23acc69684bb0f7216c47238f2f13a2158421accff1a0910c622985ec882f13b4274843d0d3a173c2f782751df2193432b845b282e036c7878db114b23cbc10780e905fe12e485f43ef8cf64e9434e8385071208cc8dd43b78d3a0edc15582bd07a70f1406d43b786860e141c483c322b10a7e345829e876b0ed41db86070f5631da1dbc7ab14950ed63d583b50c0e068c4aa8c2c876b2a2c4aa8a3a868b292c3038c76858f282c3038b48853f1a3c0d1cd2f0c0e2a2a051ce1f1b9100be051802f0c66192c49481a30cfa0d1c1a2829f0b16166c2d18b4b046214cc70f8dc70af50a7e0d18345068e00bc49486450c9618cc051829f0a662d2c2a891b526ee10346e3429f853e00bc163838187c24fc214fc1a30cf619f401786450c66028c2a9829f07f238820d1c02f125218cc051869d0346162c2cd8b4b09f614cca0f82b50cfd068e01789290c9618cc051869d0346184c163853316962b942a883a909f61e94a3942c7805e191431980a3056a09d4154829f058e146c1fc8922858f10346a5429f92521a8c3408de50aa24bac5a588210fea0a7c48687e50c0e4f5215ac5bf058d00be017834317163e9ca1b893e835f166c2d1809d846215ea017c0a3130e1a74017858b0bce0aa404e85330aa606bc26884cd099617b42de89290b3620744aa83a9056a1a2c35189811baa10341c0860b0c0a285c5508a6d28464fca1c0ccb51c7e0a7e64e8d1f198906be34e85e70552184c2f685bb0b7a248c33c859b0b4608d41188de72481027604e838109a20b1c2f6409d872e507c71c809d1bd617b204ec6790e5e146a017c9870d3a24a401781a3035e0a7c04e84cb274902764c38929034606bc14f82a9055614cc8de88090ee600bc051869d0c2617b433c85bb0b7a248c1da840d123a1f440599259070e06d41db855112aa2cc404e94a1106638dc4cb409d839e083404e80da876f261c8da8fcf0cb60c7c83b82b5856a302a1dac929090e46d42a88955114a)))) (q (q (ReplayFast.packedGroup 6 0xaa40aa865b063e0b745c585ed070e16ec2de85e725920af4553853326823f8c1ff880110121dcc17083a31c3604fc6bd43a3a832229483b8cd085c31cbc96a42dd805e00fc1cb8107033f0aa421685e3080e05be6a58dd682ab0e5c08382a9055600bc01f869d029e087c5c585ed070e16f409fc16f080e00b2083c69d0d8900fe083813f046e00fc03ac64b0b4500fe017819f0556041c09f837b06d200fc11b869d0a86168c066842f099a17b42cd867902aa09542bd81e10fa201d471481b8827f041c2c5813f0c660b6e034829996962eaa09fc02f007e067c083869d05320334273842f099a132c32d85ed0b360cdc33c857b05b604fc034829f1fc62004170879f252e12ac16e42e180d20b5209fc6790af6075c932813f01421f4216dc67905524c1c0ff815503ae2bdc02787d085331a74017803f033e0aa408385a3045608c414c865b20320b6c2cd8069063e0a7c7f188010f3e0b842dd82d325d24dec35a86ca85c301a414f81071bde2a9c29742db840e23bc09c87d1157a00b214cc02f007e041c2cd8069033e168c11582350b161a7414c85bb286e17b420b94ef08b22f441da4299820e067c15585a304620aa495f419f820e067c11b802f12d6168a09fc5bd041a1fa409f87d0833f00bc4b581070b16065431985a3046a37bca459355083e01a45a583b7237e14aa0cac96b163216820a7c4e709da036a083c14f020e067c1bd836907520aac034829f0d3a0b847f1880110121d1c3b982990b76132c322865b063e361c16d81950e524ba435a42db863e1a74265803f07460b4ca7d81b907aa04a416382db13e20d5a14cc02f05c2053c0cf8069086207dc376829888630a7c7f188090ee60ea45538727063e116c3944299805e00fc03482e1029e041c0cf837b06d20dd4154869d07460f4c03b8bab07522b94319865b1b0e35ec0dc8fc3022e38a20a7c107033e0dec1b4837505520aac017803f0d3a0a642dd84cb0c8a17b463c85eb1ed6053c62c80751c550a66170819f020e0aac017829901ae1bb40fb83cc85330b84017803f053e01a47f188090ee6041c0cf836906ea0ea415482ab0d3a31e414c9259086218cc5728729063e1ab44778f6b017a1412218c65b032a15dc47780bc85c300fc0178107033e0dec1b482a905561a7427484e709da0f4c9d285bb0c8a0ef470a84590bd90b6e163866d13450a661d18706833f00fc170810705520aac034829f0d3a067c14c85470b76132c32292e905b6196c6bd843117561ad616a86a326f63f8c40487731c7e3bfc6df862d14f231bc61189e116e114be5d5845b9fc620243b988010f3e1d1c39586b5058e0d142978e251c7e116c82f881d25be171c5fb472b8d6a2682393c65b0c662eac297ca210a5d1ad683b8e248d5b1e9432d445b9fc620243b986b51c7e0f54493443182da116a14cc19f005e00fc14f806905c23f8c400879f020e0aa4155869d0a8e16ec2658645286e0ef42e085ed05b6196c18f82f51af6100c14c8dc708aa35ac6eb8d3111724dd41da84f1069e08ec2858cff08610e3e32d80f7071d187e1878b4a8a0b1e941f285048a8f067c9d281068863422ca1043318c9610bc37683f10bd9067e170810705520aac017869d0686067c97b843103ee0cc437686ac886316ec32294370bda17ac2b983a686634dec14f80691fc620043cf81f70aea13c4285872b173e151a0cfc34305c2041c154802f0d3a187c0cf83310b7619142f6814f0bd604941d34331853e01a47f188010f3e07dc1d384310dda0fcc201802d03b60cc4365c6cb03450cc616a87ff1ece3bfc39582b90c6626ec32d862b0c4e0cc46bd8b00860b0c1468e42d5938a33dc9318b7c833f00bc08382a905c2187c1a183a717561a741de81c51a9a01a40cf8eff19fe2e7c16a47078d8204aa376c64b085e135a360cc7901b635ec393461f869e16c421886450b82100c60d443183ee499409542e1805e041c34e82e108624e92297cae51c4a26ec1d6892688b7074c99e430f897616346198a8d13c231ea182c60715050b8601784e7020e0aac27680db09d200fc034869d0686187c17081df074d0b861de83a7038a0a7c0cf8fe310021e7c16ed37b0d024b7c3958dbf294626e20cfcd1b19b2349c1828cf6829f10b428285ea820f0a7c34e845b00d2041c7f188090ee6053c1d482e1033e0b72170c3a9032a0b7632d86330f722eaa0cfc3a9063e0c3c3948d690dd906561d4829f00d23f8c4048773063e41f4394881d097633fc0ca8069103a33fc25d829f0e0e49e471a4195825204cc4268732829f00fc017869d029e01d41708385033e0e320a7c45b007e00bc34e814f26aa51cc233414f85ba053c32a8b18829f053c017803f053e01a47f187ff0f4e041c34e8385071a066c0ca816b0a5e18cc2ef83b71c1619fa297cd7d0bde19e43e8804908060834a0b91750af90b76017842d029e0a7c0348fe30ffe1e9c34e8d7d020e116c32d86330bbe0edc7058dd70806505c2ba414f820e00bc01f896b08b6053c32682dd00ee01d406d816d29160b869aa842d1ad50b76017803f08b6041c0a7802f007e1a746be893f0d3a51cc233842d0d3a0e348b2816b0a09053e4b5869d1afa17bc58c865b0cf20e340b68d7b05c1041e017803f12d601a422d869d1afa0a7c1a181f70d820ea41e983c300ee) (q (ReplayFast.packedGroup 6 0x13c41d186331e86107c229845708b6196c17c83b5097624f222dc4f1237a20043cf932b19fe26ec7a686110f5633ea218c02f24b601fa20bd40513710ede8de89bb10024c74571423980fe00bc20292f104f2102439885b30d3a100431b853308aa117c9638f4305520aac31986451b8a0614145816b0b36481469884f1024a0e8c3608c7904720da49d843a38b620e8c1da8b79130a1b445c343b599d2197c3148d1724c6279a1d1d1bd1696200498e8cfe8743275411f895080ff01fc0a4947a871f168c9bb91b486f716bc0fb437595aa3fe2198cdb11c9e0624761430d84a6052c7278ec30bba18046c14305837e29240de42b3861a0aca0b3c4eb09ca036a0a4c60b0bfe2a5a03fc02f0d3a4bc42d9804f06ea00bc01292f1060a0cc4a0f8553009e16cc34e83591e8a10548ec8fc700fe0f840a492c71e864814319836506f211fc7948f2f1b62393c7448b4b0892059a198c04f0b661a74198837587fa5004154816e8663013c2d9869d251e10548ec854d07c24b1c02c92051f36198c1b281be860b00bc978804f0b661a74012840b07f615349c994011ad60aa402c8185005a166c69892052a3a049418282530aa23b5c72f8eb71b0607b430589a8860b1a74017840b0a9a4bc42d983fb2802016402782a9005a34c40128da9060a0c3e06680d704a90c1601792f1009e0fec34e85b328020aa40168d6b0816153402c9205024a34c40c2951d037e0da41d38fb706923d0a170d1bd10021d6c1d69128853f04a414f42dd875a4f1a161c62908d6277a15ac54b1c2647a214fc8b525ed0a666788b06845f0fd4403421f817a15f20cfd1e92682511c8ba917f038100be0178165a5ea059454a419b987234da0cac5851a0d05963008d5082ab1e0c663929c82a7290451c413f837206f42a59482820f189c50140b38b0a29aa03ac4fb0cfd00fe54286071a4500be01f802f020e04fc059823700ea08dc0aa8152816704fc017803f020e152c0b280b3055217841bd8369032a08a41fa8923037902ce059802f007e041c09f81650c9a192c2a5819b080e119c13a93550fa201dc0b5813b1c4e036a0cdc02f007e041c09f81650a9610b42ef81950452115c9ba89230a2e1e1a0cac0b3005e041c01f813f02ca192c322864d0c660a7c2a5869d01b60f3403b83430e0e305433f83ff080e145c6a5819503760dac0e141959a9a0ea4340823b059e1ef40ca88210d72508469090ca832b1f6c70d94230742275a059c02f007e041c09f81650c9a192c2a584ed0dfa45640598369101e0702059c13f005e00fc08381650c9a053c117864b09da456410f840704ea4d543e8813b016505962a5869d056a101c35e819e82a7152c0a9814f0cb61a744b585ef1b0e53ec33c85bf0b7a101c48e89230375054e34e82ab056a17ba09fc02f007e041c2a5813f032a192c32685a3046a0a646c78407055217846a5815302c906560ca81558a961a740aa41538a96053c2cd823109f615ec8f484070276371a09fc02f007e041c2a5813f0ca6054c0b682992812363c1fa82a90bc205ba0a9c02f007e041c09f86530c96191432686330a961a7406d807708ce107c21692170bbe0a6420383ff090e054c48e816f236a13c4600851703362eac16181ab15ea0b72161c3ff0e0e0b0c4058269059e09dc2b3895f0c0e274a16ec29f05ba500c2c7858d0a62208a16ec681060a27146158d2719b2071c88a42c38e0e0b3c0574299885a485c70c948a827f00bc01f81070a961a740aa813e833f17b4216816e82ab067c15a85ec827f1a742f78b19071a101c0b587d0820f041c325813f0b4608dc01f8107005e04fc32585a3046a162c319839702aa0e0c43a82c3242e05942998298827f00bc01f81070d3a04fc17082a90bc20dd416e42e185c200fc083864d027e0ea414f8633072e09d49ab86790b7e16f41198173079a006c08a824d061e146a170c69d005e00fc083864b0c9a04fc1cb842d242e177c17092fd22b238641c4430f8a663f8c572880928424a2485a42e1868651f216ec2dd0cfd0af65728baa827f041c017803f0d3a04fc15485e1057a13ec8da867f068e101c6e342bd805e00fc09f82a9057a0b762038d4a857b1a74017803f020e055409f8397057a485c2f0829f0c6605942998fe3076e20243b9861f17550596a0483f51bad05563298106827f00bc01f83970d3a0e149aa842d1c31041e1cb802f007e1a74083813f02aa08dc0b285f10bda179c29983a90b1620745d54165885e168a0aac397020e1a7416e8b8b0bda0e1c33c92c9046a15642cd413f8d3a139ca8285f70b36168c15484fb046a21d41c385ed068e10b422c8e1f0059041e0178397007e1a7408380d901ae139c21784cb0dda2e2c0fb83cd070e4b249a083ff0661041e017803f053e0e5c34e8107075204fc15581550cb60c7c0b285ed0b76179c2998fe3100220243b982e1078a08bc3949341103a0c3c1ea834485c3196c18f83a9007e1a041e680db1af630541c78d4d1c360f546684165805e00fc1cb819f027d0556083802f007e0e5c09f837506f60aac34e8359029e08a411784530bda117c9a0820f087a173c059903d04c2391c7458f2b1e72059479a40b3880e02ca09fc69d1afa17bc2f88b190b7e0e24964823308a6196c83e8d7b1f85041e017803f053e0e5c34e8681020e) (ReplayFast.packedGroup 6 0x34c00383eb004a4bc429a83fd08220e442a394550862001c9c28391005a352c13c8923071e0c8c8ff81e1060a14cc7f188010ffe1d1c7b385950c661b142ded2eb09762dd4515459585e64b8432d91210be1151e1f580d30816209497844319b06154c129941f1d850ba65728c8707662faa0facdad1b5e1124793415382a6034c20581f5194e14ec012800724a63d4c9cb89c516fa3364352843083eb001c0a980d307fa4e149788279081600940fa8d4d05d2182c2a0c00714550e3e0ed8d7e85d325e42f594151c7d07d627d81f50c960ba42ba84c709a226fa174d417270e26fa0facb1f09f615d42bd8231071d054e0fa812b0fea1814305854702a617720fac60516121fd4003860517d614342e7854117261a44302860b12f20ba471f892912f21a448d18fe310121dcc3ff87511ece16540fa906b190d1506003860517d624a43488fe310121dcc30c8c8682a73d7c7ed815289431a2c35c44318d0212842c4844b1ab1034e2de800725e209e406984312786315c6558bc916a6296c2fb833b0d8e2d8a218c0070d5e1ab48de860b10021d1c2fb40d38b7a4bc413c84310a82001c069910321fe512452f833b16c62dd4363c2bf0d6b1d143a88fca886316f49788279004a001c35a860b1356427c34591bd08622004337874706a22d5a35ac0070d6a1b1651a8979143d1ad6336868b237a10c4400866f0e8e0d4450a46af96f225e45ee46ad941e25e4513466d8b0e257a333ca230d71187e3a3879f0a164b7c3378351170d0ede30f866f076d17fe2ff86638b0e276a2ffd3851fc620043cf92df0bfe2f8a30fc9bb237a4b8c35745ff886225e42798b868bef2f245ba8b528bd725e435745e78b0e26322f1c0bd03ba15ea2deca5d0bc232ec49485e10b9e151c30585bc8bc318145284153a89e054a2cac33b138e25c441a89a304f6309483590a30c323f2c26080ed0b2a4b022dec5bd130d17766488e43189116f68de87ff1ece428c61284c1076620243b9875110021d1c50b885116ea519ca2b906b07aa084ca134547800e28b43058bcc855316cc1fe9401055205ba282caf30afe2bfa22dcb7d1db62dba1e6c09f09550e1e0908386841b31e410643798b664b1c1f0940082df0ff40b74363817a15d2196c6a515550c661b28379037d05be2d9841102dd046e2a681be80ff1a943f294a328b500be59a83ad168d001e03f802f080a116c18c85bd03d6046c017835906c60f342a7839726f20b9429a82d30ace48b48478ef91e1e381c15f82ff01c61b94196800722be1cfa1e6c11b08b60d8c18c82790b7a07ac017807f0802153c1cb83cd0256260c29a8289005204243f481d518360dec2cd8eb3062a0f147978f35211e08740a78e07002e3cca1e6c5f506c63f8c40087470a9e0e5c6bc8435079a260c01487e90b36177479a927d0976222c72343cd879a2bc471f43cd879a26ec3578ae30d8e04c442f890e88b701fc0178405063216f408d802f00fe100422d85050a630b4c9bc45058a0a260c916908f059a22e40a7865b0c8e1b02282c5f50bbe10d47f188010f3e1d1c13c853124fa142c96f86670a0a38fa298c5df086a26ec2828eff0a8d1416298850b0cde141222dc31904f216f408d802f00fe100422d898300521fa409c85e103aa423c10545e18bea177c7f188010e8e353421a85dd1c7e35843148b6c8bbb177c2ee86c7147e180461f45dd8bea3f8c3ff8f67172e12ec5a5881d282621541d68b3888b7177c2fa843502562a9c71f86af15e21b1c42f89ef0c022b2221ac547016616143008ce287e335743008a9c879b1a2c4dd93f50d5d0c662de811b005e01fc20086370b9a4d4c20283f70cf219cc2f087e907e2177c2cd83cd06320e5c2a78115023a393c7598f351e5e391c25d8561026210d21e6c02f00fe046c2de84050bbe17d49a983f7080217843f48d4d0b6217342dc86730cf218dc0b58139024e073c0ea845b0bba036415783cd071917762f1865b1af617722f1cbc521fa0e3222dc1d508be11841d181ff15ee116a2f0ca091b890d8e1b18601239a151a2dec07f005e101408d85bd0bbf151c29b8d250c022a122eed4790e4a0e322dec02f00fe10049bd811b0bea151c16acfe310021e7c96f82d48b4303dc4204567859a0aba297cfe310021e7c289852f27ea2e5c3148b5e8aa34ca428992df0252316c5bd92631385151e684860114ed14c667c860114e514be4dd865f16f114161a88b610c622ada22dcca71c7d10c68e0850a8237046c017807f04731a7497884f1081216cc2028637072e4814a3e854f048e0aa415181851a6204842cd832f1c8e3cd208dc07f005e16cc1c4869d25e213c43988239023631e41d18b3b1b890e8e09c8da887131a7432682ab0bdd046e017807f0472101434e92f109e209e420485b3080218dc21883a3130614d40c28389077a353408d84eb08b6343a278c45700b24b1a22dc02f080a0ed42d9898308120fdc6eb81251b5208ec658869d005e18dc2d984090a6a06141de840508b618cc15c88270ee60f5c1d48fb089d714dc20b8cd916fa349c265c6291915116e34e83bd0a6a16cc2f783691f610ed663a853718d90e260b5869d0712016408d81be874700bc03f8731080218dc34e85b3081210c429a8185255210142cd83bd05ca4dec11c817b25e209e41fb843d1bae))) (q (ReplayFast.packedGroup 6 0x4ec223fc0d300fe116c4c1801b0156001c01f80d9072a139c32d82fb0c66135413c851527120fc4003943d1fc61ffc7b388010e8e2d2c2de860127c1116e069803f000e05941cad2e112d50d166768d52861b077c10f42d589c6171c677412f83be04bc2bc867d0bc904be0ef857a80cb153c186403f80fe034c0038065007e260c00d8395203a052c09784eb06960ea487c8c5b0a9e091c23f832f1c8e2072097c07f007e001c0698983003600a422d84010156121c16a412d825a14bc48186ae825b2b9429788f3004204b4582812f07762c9a083c79f068a0ecc08343458d0225741a2899f0b1e528c6404065800e4e1403f80d3007e260c032845b09d60ea4a8283f10bbe001c069807f1fc61ffc7b38391130600a421d853505622b943a4938927c217542e98ef289d700a400d8dcf0596076c06d445b8bbe0fc4003938501a601fc7f187ff1ece0e441e48983005210ec29a82b1003610c45728749245218cc2c593e1017a116c32d84e9270e15d222dc983003614d405e80291af610040ee84870af910c600386c70c02288a032c03f25e209e4069807f130600a42008487003602ac0038391270a4dec16a945509d64b8416585eb01b618cc0b481db0bca0e9c1d48065276204a4688857d08b614bc6a6843088b74dec35c88210e8e1e7c1ab845a89d735ec0ed934485ab4bc413c8401154e0ed418f82d5077e10c62758d0e877f17fc35743b58b66145432683bf0bd50b561e48aa726f60e44340808b076a36142758f831c0a3c7461084971c062d7a045d385237a0b54404877317ae25e430c8b44807f059403f808b007e0b2c06d403f8346022c003938500d23f8c3ff8f670a8e14ac31986b925d60ea42c581f7007e163c21894028a571ab49c0865a8347259c29586d10345151e32a86ec8863077ca08857c820f10c42a381068ddb022c003938500d23f8c3ff87a70d5a107c5d5803f124a500c0ef850d2a0a1b960fb85788a1b4b8458c83a6811701a4003839101a60fac3348bab15ca18cc045831f0cb64b849d1408b87d601a45d58007270a3f8c404877301160f54493850c8d9f179419146cb87923be47908f370baa1b1e4958bc28d5b4b842f84669800e0fac367465f8bf2251a045c5e7134222f44cc407f81a619a4202808b00fe0fc2045c08b0cbe01fc21a8ca7137506560ca8ce08cdb17e43038a528cd301fc0b246618d4a358232fc07f01a610040b243b783c23f0a13bc1e12019022e2ef807f81a6022c03f840504ed022e1db92f104f2034c03f812b0802022c003878f0bba187c4bc833b17061dfc6c285910769187e5b7858516c917765e9858517ad16560a781d31a5a359a1dbc07f04ef04ac00383c907d6001c146839104ee3b92045c08b00fe04ac55383b7194e001c340859525e209e41da8b830efe0c9c35992710e9e36142ee8b75177116562868668876f022c03f812b000e16549788279270a3f8c40083b70c3e1aba2cacaa70f7a16522fbc65b200217c2045c0d308022eac0698401011614322f3c5e717ad17ae2f884530cb517766c28bf284471304111450d80d226ea1f5c007129a1434303942107d60eac51a4541809600b2286c0071446181c4a643eb948e181c6244107800e256c303898e80ff034c92d807e815f38bc5b7407f80fe02bc08389fc815f034c057860728460ffc163cdf51a0d02be2a08a9501a602bc163888112b2162450642c794de16244b140af87fe19b453b407f80fe022e04580af020f181c58440af820e27fa045c62b0c5e354a03fc08b015e1a0416389f500fe181c4b88abb16262b44a51833b0ea61dbc7f783b3162d01fe057869112ae27fc4f58a0329020cec352807f1d423f94299812913ee47a496c89fa858f022c057869101a6143471f83ff00d102be0038ac50c0e27b2045c00707220a3434083eb015e022c2ee86070bd62e5c16386a5064e49c41d98ba28bd73eac13e874f1ae61aca2eec00707220fac057808b0bba285c55086a50bd51776003839107d602bc045828d142a2c2c1418d7281170a3400385dd0c0e2abc5ea808b131d17764ad8a07145a2894141808b811637ea1f5c0d30d0214343fc8fd507fe0fac2ee86071f562e4a2eeca1516160cec7f28961026629e21f5c3eb0bba10c22cac007137638fc3488595146917ae5858a948bbb1a9400385dd0c0e2abc5958c8b131d17765038661145916560038607155e197c5954547800e151c30392631655151e37c8a068a1b1a8c3528fdf0a1910c6003940b17b10fae0038bf50c0e28c21c7c1d51836082c103812701364ac46d040d381a60e3a0a4c5811a71034e069814880ff1a047f1807f10010e3e069947a82a7161c09991aa81a7054c00380d3071e0fac52885b30a6a10442e683fd04f2201c2998b5712f22f2a1c7c15301a60e3c2058cb507d60e3c003815301a616cc29a83fd0b9a10c41c88411005a09e45e585470752373c8f5811716ae25e42998305166510c60a98007071e16cc2e6827901a6102c218856b0a8f2d5c19d8b7512f21d143a3881714be1d443b78fee886332545e78b25178e2ec4314928087d7054c069838f08164bc413c80250a8e10c465a83ea8a8f001c64a86811582262c0ad8bc6886310c456b862915b910c63158631193d0fae64a86810d661d3c5ba8b56871f29440a9c1530c16) (q (ReplayFast.packedGroup 6 0x1960328bd680ff34242c389d480d31a8c196403f8d1e1a445f0402381a6008c202803f02c901060f78818807f008c0698405055a008c01f807f0346001c1c880d3080a173c02083eb0792026c003807f0346034c011803f00820f241c8840507d63b9478f85cf1e4a022c2f88ef105764aec80f86d708ae1d046d5404180d2350405082cf008101a632d92e112d604b46bd403f80fe068c00383910046034c20285cf007e0fac1e48069012e026e32a8f1f05ca3c24970942901e23bc412d82ff0135025e78f843d0cb617dc7928333066a41b4800842f096a036c7028ef1041e03946fe84571b5501a6034800700fe068c01f83c90046034c20283eb07223b9478f85cf0caa0b9478492e1285203c41628ef104b6025a034c007007e0f2401180d3080a0fac1c88ee5080e0ffc003807f034600fc1e483910046034c20283eb1e3e3c9425a865b066a173c1ca808b015635ec7788e05041e0c1c15d825d0106039414a403f8496195401180d307fe01fc003802304960ccc0e783350722034c1ca808b1af617c42f2941705ea0b3c60a840700d2352c27581db00be361c8ac803f203a049c28c82608497008c069840504960ab620386b68497001c03f81a30cb64b8401180d3080a0bec16783ff000e0e448bb8407015601a46a5873901ea00a41a5916500be376424c91eb1f7223847238836839f19f433b92a31631068e0038653020d026e15f8fba812f0bfc7dd406987ea00b202fc54b1c26146a020c3f5049900fe723835b1e6223d447c846b11fd008e01180d3007e01fc274840307e6100493280a7091e001c020800707920fac0f582e5087a0e4478f8e0501ca024c375879b09ba12c478d845500d219a2020cdd103ee1cf43674023807e07ac03f82e501a610f400380410722025c04d89830a6a006c01482b10fd2122c0d180d901ae12b41e78c1b039e008c836805f08620fc202fcf1f1e3a381424980e500be1372011c00701b2035c1e785c30bbe001ca1e8fe310021e7c01184310d8e30a430093dc804710f47908f1f1de23b9423180231b55073e03f8041012e026c01f80d3130600a400381a301b2035c1e785350036306c15883910cb6092c2698a97245236141f841a3800e01fc01f8041012e026c0698983034600a43f4848b0a6a0ac4084839103d60f2415683331af619542ef820f039e1b2c15e827920da082411582d508621b1c30086c485ab3c7c78e8f231d62005c70242bd80fe001c04b943d1fc620043cf8435079200fc069809b130614d415883910b9a118c22a86790cf625fca348a97025248a4289843118510ab6379865a8497001c1e486010d8e3bc415f8f08834700a400d81d50696373c8c086510646196c11482f50411026e0b2809780fe034c04b89830e624bc4014848705e64bc4069807f130614d43988007007e026c1da4169839e05a499e409b8052006c60d87390345025e04b86550495025e125864d0c9618cc03f803f01a601a404d82ad012d026e06d809b05f60ae602786b6855b001c0e882ad074e1fb42168dd10142142417d42ad87520af2125c07f000e01041c8803f01a6196c1998069049610bc4b582ad0b7e030c2f6424b80fe196c2e780d3000e35ec107808b0be2505c09683eb079219a478f8f1d1de23c9422e83071b5603ac4a1412d83a20bd42868d870411022e00392e08083194c03f80410a6a001c069803f130600a427384870722022c158812d0bbe0bcc21e880f0b3e117c4bf8f291e5e3cdc77c8c1f1dd104b603f80410a6a001c069803f1306139c1c8808b056213b409682790346177c00383c90722034c365845908ca296454b922908621b120d1c029003613ac0ea8b9d04520bdc104412d80fe14d400382b101a63b842cf845f152e177c79485d31e6d022e29a80070b66114c3f68d47018619fa020c1650cb2034c01f812d0c66193402085950b160b6a020c0d309da139c03f803f025a193406d86330116010403480070722068c0694041800e0e440e8826905b60a4417b80410096081412582270a9e0cbc723408b80d2001c1c8807f25c23b84069812d0b9e0b9421e808b07d60f243348f091de211944ce8daa8117231406984ed09ce193406d8633000e0e4401f81d1270a0b6c7f184bb10021ffc04587471ece3b9c75685bd0ac22a4a0d1c45f0cd104b60038107a5c24e042f8408b800e4e146a685b10116171c71f408b9a9a001c9c282e905aa34ca032c53717bd00860108f20807f01fc0698007007e032c06480cd09da0cd432d83cf00ca100c04f82fb095609a4a1483f31bb21232032c03f019601fc0698335000e0e4403280690a6a0ab45c1824700ee2962032c00700fe034c01f84ed07220cd49bd80cd0196032432d86510c660f3c03289830a6a4bc41568279077e4e148de88010ffe1e7c7b38107011604b43338077125d041e014801b0a6a51546ec91eb0aa20ae2032c07f01a600fc27683350cb618cc032809787d60af2032c065007e033403f80d309da032400383350cb618cc9c281a30b463f8c57281f710021ffc7b382cf06c6041a032c03f00fe0cd404b93c8807f034c01f840108b500fe003803f01a60e542ef800700fe034c01f839108fe116c4c1801b01560e54032800700fe034c187839101b2035c1e782f3130600a400d853515ee37646e791eb0922) (ReplayFast.packedGroup 6 0x7d2185c391016601fc01185c305721954168926508ee35ec19992e1066a0f24053840307fe0e5414888b9175240741d886231a6225fc6cc86890d7a153c7f193ab0df90ae615c89128167008c2e180b309d214bc0aa40b3804601fc18592f50c8a14bc8c085c10cb6100c80c83cf01650c2e011807f25ea16ec322865b25d2406418590891fb2210c104423d8e8e1d6c11e43b1814e47dc1d882088637475c33c831a8763045c6a1431b88fa4ba4a36812f08e10a5e8b384aa848300ac9e6423da0c21c1447540b385b2306a03fc07f00461cbc18d86450b7650dc16992e9047a13a432d831f04820a5c1d883f301662c445858ceb05061d2c39b86ca87e71a8c5b187bb0506160a1d8c4bb25a62e6a14bcb2908ba165456186830c5e0a0c7ba424180460c6c322807f05a61cbc2dd92e90bf2527c5e08241159e2c2c35185bc84832d44120862f156108f6011872f0b764ba42fc86050c1e32543e5829707622f2c11e83f315c202cc58543f386763f2c3a9874719d62b6211ecab312ee2d7443991ad10ee18bc11e43b1992a2d045de8acd293e2c2a18dc07f0c0e17e4011860f0e5e19b418d84e9076228bc5ca89d51aba1a8c2fc88dd091a236c3dd823d063e171c3cc865a876313a423e82d307e62c1c20187390e550c6e2fc8605197901fe368831b0c0a170c52880230e5e13a41d8807f0c8a16ec32d92e9063e303c3278ff3294231143ddc3b316c6171c938464f8c0e28dc64786830c9e31ea03fc72f0c0a170c52886d1063619b42fc868307fe01fc61f86a91eb21d743b18fd50d66171c82f47b99eb21ee4974431b8e5e263401187bb08fa11745da8bf30ba62f9418d8bde8f77181c2fc8023286e28ba368c72f165225ec01186050b86294436885f909d22d1c5ca86450cb612ec18f8ff325a62cfa368c5f90da11ee63b186330f711b4623e943707fe2dcc3688b808f4f2df477f8b6e8bff35142ff90a2879b059c1e6458395fe160c4b745c993622fb21d8c60712bd00fe01f86f90f4e338201fc0070f7617243de86f90f4e508c01f8beb06760ec46ab47bd8df21e9c5c945c98df21e9c691429d853a1d121d8c6810d4626ec1d9829d079500fe00387bb004618c43d386f9076200fc1698b08807f1be43d389d31aae00fc49a85c91fc614cc5f58b93067630f4691829d0e8a1db493a9283025207b48f4819b14c90a767b387510539172649a87ff0b923d9c3a4819b073a30f22e4c8090ee620043ad8747165611fc5db43b18df21e9c2e483b117251eee37c87a7190d1ee64138d44825b163409647ab8b76375a3d3c0070e5f181c53580230c5a17e44af8a4f284a183c5158a9d1096213c11e42418c1e2d1c4bd887f110608f634086a310520ecc7c1823d04821cbc40d8303098249ca3d2c33d06a9178e00d85e28c9f1a9c32742c38d4a0b0a154c4050551088e18482228f1f03bc8a543558b0e0d52159c2b3071904b627b812c8f0717942d147419fae410239fc48103ed0d8e6e3836281230394048415189f605420a2c01b028a29ea399cd311c511cbe3408e3a82a305442a8472b85b23752394c40907ee306a1c7cdd1100e352c0168519071d1c9e16c824c8e4b13548e547079bda0e9a37ec8010eb628d45238f5914ad1be69a980228de31914a1b92e11f1a17c2376cdd303091b3e176945928a11b2e35582ec811731a464b846b1905011e023808a8d8f0a6c61b46c58d8a26d427b89b68d8b13d427989c28d834fac68546bd950a14fc48546b797062a6a357c1670cb51086210893a8d5b237c38946a18cea0c542a146698d521a94628405b806a016a333d0b32635150e92c85430aed198e3318d0e867f0cfc1d5925c8cc31614610423f847e2762328c62d0d65174e6c285d28b1f163c4ec464d8c5e18b4573461d9266163c4d2461b999632842358cb88bff162c31989168bf7161430d45f783ba15da2f5cf6f269117a68b382988bbf02f42bb45d783b21404241857a8ba7311464783ab17e517166e0844f088236ea2dec6a71909165635186a717d1163e11f8c8c8b134e4431245658d4619822a3c59b0a8d156631a839a8aa315642bb454788723cd229ecb690f5114be32287f1286d145628a8da289c72ccca0f84e2830f3be40c38e7c8a5714ac2ea85d71e5914ae77985d31df9144e2898da50ba6369a28acef308863bda289c5d51b790d767918e8b06ba3bea286cadf19850036019803100191426073824889c7254c29e8d2889333cb42eb8efc829305246714491892216042c489cc892326bc2c18cdc87d713ec1f583e30af512364ea85831a7111fe41e896920c111764c6858317c9116e7bc8da288b3053c36044359af6521c06d443193060092216cd070afe34da213c58515cd0fc6075806c8763341c93189d286c30b3c491415d876205741b043eb89f6436c9a043bf9f4a07da1dac4050a9d0e566e39264805f00bc5cd415582aa17ea1bbc0f11b150cb607386a086470fec6e642e98b7e1af216dc103120d0b5601487e8858b0ddc4a0429d8d2a0a7215ec6a524c10aee0289028855b014445b4295868e1bc212ec21d0f81092e352842683571a0c30e41a3803a17a20b2c0ed29e1004e10b8012802f087400b415183560542096c5810ac9034e3549280816734fc2c189da813702cc53b40978b8a0d42045c2f923f5))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc21042ed800e02d215ccd5f0cba2a6a04dc195013627cc30f827d0572001c2ee42b9832a0ae404d83270d623eac3a5873705d9065621380b7032a27cc0b88d55032a323418580b713e62e641d58c430f82358a1d5c9f3016a02dc0ec91e325ee1d6409483a904760f5c3b787471b3a0d5a185c195016a27cc64680b717e20c2c0ec91e30eb204a411d8b9924ea1d1c3b783d707b20ea418f91d318ba244c33e8677069611e43b2430b832a2fc405b89f3191a310c5cc83ab0f89065605b8023032a117415c8171014e11f4643830b0955065600380b7032a16c40b880b30859065601180070a0a177437681950df20b4c30f82790cc22dd44ee809b07561d1415f8d908ddb1414303809a8a0b008c00380b702e202cc05b831b17d6355c2ff8c3d10421d6c7ac4427961e02dc282842707e62b1c5678b110dda162c3dc800715851ee601191c70cf21ee2376cb0f0d1602dc282842707e62b1c56783ad0e9220843ad80071eb22b0a1cdc33d075a1ac431a85ad07350ae615c8c648d730a1c14486ec8cc3198460b434f846a459a163ce35184102de3ea834f058e01fc05b46978d2e0eec35c866390421d6ca2745e784f21be21a7c6630faa179c9bd834f134202dc01185b50f7232244cc47d5800e02da3e9c2d123be103c05e41b5836a094a3e5c6b30ec644a23e2c7c5025209ca3e2c0a723ee082c11d89a68f830eb405387c10ede1d1c3ad9061188e23aa3e0d46320ee08ec18f8759122607144e043538d0a0d4a3dec27911611ba63518d02892f1a1c92f4495932204cc5ed42438ae248da0d3c6e9092a125c25c808701c233f4121827b034e3dd23ddc4c71c391ea60e585570b3517062e08abe8f4b28143d28ba127be2afa1dac3b50aa51e965518ba116291e662608303042e0ca4396427384e6418237ec79f0e8e161c4b6465d864e197233ac69d02de0d0c8b1465d84fa244487593f88887110c0f1447f8ee61d3c3b1847e89170a246ec448598be32e46668b5b135a304c0e393b2814701041f180a3091612149a980d9019a133c967865a8b730f8c63145a789c6101412340a387c601040518c630cb51566144828700590dc66af8b9918864f8c0694337896213820f1c00d00d9028e0f180a326720f8c027833727120dc21a6c00707210cde91681e28567180c6ad41e3814615cc18f83e308d2173497886f926a6169c2dc8487019a078c20880c71ba637548c9940f023a2bdc15988d1066e19743438b4f172e2cb459e8bad174a0ecc2ac433784c61f943fd876f0fbe0cdc64b8c99110a324a19bc5d307a9078e2e683e326a6121c06b85b9014615cc99c83371f8e00940fb81e2866f4d4c0668409214237548c98af7066d0ace339867b056621d2051c34d0146173220bc41713b10d362da924084cf36ac1608ef081470f8c0278dcf245901067e7935309864aa402080a304ce0d3437e8ddb0cea15dc9a9804f03ba053c166908c8dfb17dc7e7434da6a6013c2da863704d20612135c26b0699099e7e7826726a6010426192a90b6a013c2fb80bd04da15da2fbc26926a50dc6134802c84cf028c2768fcf26a6130c95480410cea099c22986fc84cf099c6ed85f710a5028e7e7935309864aa402085b51e8a0cc484184ef09f64d0407f826d0f32099c6ed80a3022e04748d2837126311e663cc8fcf0b6a4d4c26192a91e8a13ec0209341009e0f8c0e284ef020a03fc07c850721060cc413c8b3b1bb6028c6ea8109022e154c915817b05ca1e9429ec91b0a7a1ea448f8037226633f23d2c007143a2ab452a93b314891e667e783e3098616d49a992a91e8a13ec020934104da3edc37ed3250d3d09b633f826d0246376a020c04122cd144e07380728083130c95485710782032411582350ed62b5421e846108be101432c8653041e03549a9804f04f20f8c59d8dcf1bb648ac17282f704124dec37e8391072e3d0c9ba817b055e04a43cc86b71236247c0038c431732356c9df80410a251e661ac8db5000e310c7bb83ad184e26545a746fd8382091c0a58f0f287e36c445982c90dfa4a8a39cc0f5280d1cae6648ccd0c6a332a2f6c057010e12dc823417582ee05d4064914e845f170c01186050b7619140618d7d0bda09bc5fe840708aa08ba382c04f00922bda378c6270d9f18b4672461d877a1a7437842c38b020b0a25ec687156910de37f87770a4e12f44de931688430c9c36743a194020e9a198c0cb229908fe9a2907c828f138c2a98253028e0cc44a9414789c6154c11f8147086e3ca211fc4e30aa6094c761861d1a5208fc21083a083571d3c0d5448d8cea123237ece891b620d641978e4f0fa6042c92546d19de612f477d412d954a2aa42d6812c87471a7497884f10746260a365c3fd12451af629a802d05120c8a336c4111a950e1e1c3867e825b2a245568a71152204b4554464f8802101430f462382ce12aa2e3c5b525d1170657c813312e516f62348c188b2b29dc2bf8a8c8b0726a46578b5718161e9465144eb8f9e1d22246c6790cfa51f2126c40d04990d561aa89e8884f109c579447787a613aa238c7eb199d1176a208c6c87e70c6c09543b1827208320a2cd4f080e0b446a540a18142051215cc58518d902ce01180b305a6170c15c830b89d2178215cc07f004602cc2e182b9066a499423d847707220c2c52894831f6e) (ReplayFast.packedGroup 6 0x39f2037c0611d7a05ec0008251205a368c0308ebd02f6089c73e817f22da391200bc0611d7a05ec129801700c23af40bd8001040639140378da302fe4c2c73e406fa05a005e00b806f01ae02d46d18187232a37fc0308ebd00de08ac77d80171cfa08a4778808d00a603940418655012502d60bd80012a35024e77e852b044501be04680610c7e3af200bc0611d7a05ec65b8e4500de368c0c680170aa63be2037c17b00c23af41138173003601ba00bc43d002e018475e8cb71c8a37fc0bd92c91d5e07c4046822700ce00dc0bb8001000e02d477a80930a5617c46ad40b58926017200bc0611d7a32dc7228dff02f64b2475781f1044e05cc084801708aa115c05a8ef8802f44b47d38efb002e3bd205ac18d1b45024e18884cf21a90236000817b2a36368c227809303d637fc000817b2a36368c0188eef011a3b7415b90dd2102533a046c09303d637fc000817b2a36368c0188eef01ca013c06786d920120234172908c812705ec03082531d79024677c8187031a32dc722405d81ca0172009c0131cf9019e25a84b31dfa286477d406182f600040308da300ce39f40be90951c8901be000901c80cf01846d1817b00ce39140c5806ba56a3be2033c0611b46000403c406180c208ec0c78ef9031239140c1811502f6246202ed44d011d016e10a82131de20b1473e4039895e3bd2005ceaf273e3bd2000ccf1016a3bdc77d84b305760004779805b1bfe00e475e80fb0202368c777803100ba3bd4249800b01220c84883405d81f6368c018810100ce02d477b84b30576037403784db220e1e4c15b90090ffa0b9439d40398106015c05a8ef705761e3c03380b51dee12cc15d806b1b4603f477783011de201743ca8793208a1e1480480391dea0f7424990850a5a11b42938eaf0aae39f41d2883a80730374065862100de00e476e8269234e1bbc17283a500ee024a037c48f0b71017615d80b500ba3bda035c067016a3bdc25982bb01ba01ac3ca84db091e124c2dc8ef480d7018411d82bb019201aa033cefd00ce3bbc07e8da302023af415d80b51dee0324820879500d71b6c05b40678106015c05a8ef709660aec06e830306ee1e3c3ca87911d7a1b6c3e48c4101f608847578da31cfa019c46b405b80023bcc77d804901ee03cc05a8ef7019601ac02d82f7234e4de49a1405b9b460adc02d8edc80d71b843cd82bb016a3bdc259805d81ba1382000cefb0002017477a83e900d637fc07b8eef06063bf42538c6280d73bec05a8ef709660aec05f86e70dd61b6c3cd806f1dde040407e8ebd1b46235c03581891c8902fe77d800100ba3bd41f480bf1b4603f407d8eef1d7a0c0c77e8c630c42123c7df803925363b74722944704d2150205fc05d1dea02fc05a8ef709660aec06e81751dde040475e80f51c8a06240f9912f11ad05d61f482bb060601bc77e879518c61b6c24788d306421ff207ac0b51dee12cc15d80dd22a601aa03bc1ef1d5d01ae03082bb019201ac46b405d816a3bdc25982bb019201dc3ca87930db6402402e8eef01ee040407e8dff1d7a368c249929b032a235a035c17b20ea060a02ec2bb06023bc40358dff019e01746d140cf8592234a035c31f057603cc07a8da31d7a2964484806b02f6060c8988e4480ef0aec05a8ef701ba136c2498dff01ee53347774001816a3bdc77d84b3000237fc07980f701ea3bbc0378da300a23af405a8ef709660aec06e8791000631040bd818300274b24757400380a21e543c886db0026000c036406f857602d4a668ef6800302d477b8efb09660aec06e80cd0106000473e805304421f2437b87910f8e136c24784931dea3e342ab85970a3e465477c4001816a3bdc77d84b30576037406680cb00023af407d951f1b463bbc018807700de1b843cd94cc80ef368c1648eee80cf05ec964400b9b4600c40288083016a3bdc25982bb01ba032c249809109b6441c1728791056e3104033922b1d5e0e947784001810602d477b8efb09660aec06580cf0eea004c02880010016368c07e8eef00ee3bd4249809108de0b94173860f234e3b7203bc0511b463e9c03b8175000e238a067c2bb016a3bdc06e80cd0dae1e4426d84931dea46547d38ef908ae368c01880ce857702d477b80cd087a0aec77c843f22363bca15dc2bb019a465215dc0b504ff3bdc2208ef2820b068473e40ff83d607bc7578117264502d605a86531df902de46b817b0306062405b40b5a7023bcc25f81051dde0c0c07f8da300a203e46ff80310106040c75e80dd019202d495286db05920aec035819582f6060c05bd0751c8902d60818ebd042e33c477d409b84fe02d405b81951fe60c9c04d40b7816e2d1a04dc09b0573008c54d40b7816a026c01181950572323205ac0b7032a0b9404d812b0046310a04dc09b04fe0d640ca82e5016e0b1c1f982ed085a02cc05a42ed816e05c404d42c7813609fc05b83ab058e0bb418581711aad0bb617682c7858e09fa1d5c27f07560b1e9b982c7289e117413f81950eb61dbc1478594875709fc04d847d286e0bb41858d5d0bfa2a72185c3bb0d2e18cc48b858b0cc61fba176c27f013606545ff8a3f188a0a3c96885fe84ff09fc05b809b032a0b9491283f3176a2fcc17683ad14561a3459442ed978209fe17680b70136065417283f3000e358c9fd8171153606543588c8d1aaa)) (q (ReplayFast.packedGroup 6 0x192415c403180063bec00280351df200c429091511de500c6002804d00be0114779803104323abc0fe939c808b000c77d822b1dee01bc00b800108ae13446d180eb01b60bf45dd8eaf03fa4c1a018c0351df23bdc037843d002e3ecc00a86d700620fc46d14031a12e001601a8ef91dee01bc21e801700023af4002845700f23bcc73e85210962084c00a8791122900563bb86ff084600540b040059dee3af407780031df6013401a806f087a005c6d18005006237fc03b88d70016070437082350f3603fc77a84af295100c6077801700024014022848f094e3bd425784db0f2a1b6c9f782f71db900166d18ef71d7a000c77d806f087a07ac00580051bfd002e07780170062235c36c86dd20121c84047921f0ec2123c005400583d6368c0018efb006a3be477b806f087a005c1008eaf04224bcc38f871d0db61c341f680050f51000e01a8ef91dee01bc000800303d6018c73e80791b4604540808ebc822b017c0318e7d0227045402681910299040621e87412085018e00181eb1dee12cc01a8ef900de10f400b82210a3e018c6d181010dfe044c0b08ebd000a1552031c0351df2147c00181eb1dee01bc21e801708ae3bcc0a08945034a3af2001cef7096600d477c804d00de017c00b80031d7a096473e851f0226018c080c43d0201044e28f8221002e1bfc3df8aef0b2e3abc2ab8488820303ac25990c280073bdc01a8ef900de005c0018e7d0a3e251473e823b087a005c0e084571de610dca70407780be005c6f9807711f5000e77b806f087a000403c8da32082085c07780170f2a1e5c00186db0e42235c03993ef0a1237fc1928edd20663bba031cda3034a251201ac06f006a11547794035820206a475e81971cfa084c0d68da300a23bdc077806f087a017c04d8d7509620cb429385251df601340a18eaf010a0024373870f208e011c77780351bfe00c40f7808f09364f3c90f8c18808f000403183011dfa35947784035820206b46d1805103523af40cb8e7d04263bdc077806f065a149c77d804d02863abc04284b1087a002482382fd02261494294841f0a66017c00b8d751aee054428986d70eee1bfc1c580471dba00d40b98ef5094e0f8c9cd856d05be4a620b9c09b07ba4dfc15685d106821fcc3648ae914fd011e02682f9008e10049a14151a0da25fa004c41f1b46005c82286db11ae01b40398dff001229644bf88050a560c4483641439b4601bc21e8017267208c477a81430db6235c0398dff14b225fc1009032828700043ca85ed05fa036c26a8efd21520c0c24784931dde48ec6ff414181de10dc38d86708203017c2a7407b835a01ea06ec33b0d6a49d204ec0170952128c6ff80c91de90246811908480df017c9c9866a80bf04a400b850701223bdc28c8ef900be01bc779809d1cfa03740808da301d60f8449c814103822d5c4d4823b028615243d687b10dfe1b743af88d727de1c5c0fc41438a3e44ac77d410180be00043b440dd800211343b48da2813b146477c80911dee112c02f806f1de644b400b893902823e9c77a8efb236a32cc9f391e080df146477c80911dee10fc02f8001195e1474290809d1df639f40a1813b028208d48a2859b09f60a546e58cbd0b46054466184cd09aa3bf431a8cbf054e0b4c583405f80de050421e85191df2024477b8507002e000402f8ef308ce12c41ff9193032637fc73e80e527061ebc928405f80de050421e851901223bdc00b800107fe145c1fa919308ae37fc6d180e511ae1b843cd805f258a366c77a8efd092642a202fcda3002e00c402f8ef9085e1e1c06e8efb01f712cc6cf40dda1c617aa037c5190122005c1ff840501ba115c037894f12a6001c117872e80df3be400b87130d5a01bc06b8efb20ea147c73e40dd8a323be400b8ef3013a252c03793250045027628e85211df6424473e40918122005c00085190a2e1dac77c8ef301ba10f4230840507ea02747c38fcf098603ec07e81011ace4d040ef819f128904061078da31df2005c1218eaf045608d475e8e7d0382039c08989471296181c66940fd8c1e3bcc00080db07260bf477e852b097e286a07dc5210a3a39f4079c34f1df5027606e843d012200043b58ef30a323be428b85071dea03cc77d859b013a459a07ac6591ddd03ce1ee80170add037604880010ed6013456a833109de377c26482a70be2033e29580231ab5032622380b4817f1d7c75740b7888e148405acffb11ad024628c83f91df2024424784a907fe128c77a80b50326448477c8ef3088a39f477c8ef30a4232ba05acdff002e368c8908ef3088e0f7425b88d70dae1ddc3ba8423120a14742ab80608123146477c8f8907fe128c6d180911de6167ca1b865914b211440118a628123111c599406f9292197c4a540618b363bea00bc0611d7a02d46d1809100c23af40bd8253002e3bdc05a8da300de024e224808da7023bca037c08d03d6018475e80171dee01bc04980b708661dea05bcefd00de37fc05a8da301be014404180171dee018475e817b0be214ac5308a5929a23bc411182db1df5024e0378dff016a368c01880df002e3bdc0308ebd0cae13247779083019e123c8ab408d802e117c77b406f80c23af403782031c8a02346d1817f1cfa063477c801711fa3bda046c0611d7a01bc0ff82031c8a005c77b817b256e119477c818125aa) (q (ReplayFast.packedGroup 6 0x10f40088ef526c23bcc1ee84b700ae021c0018e45002e000422f84631dee368c077803300da002436b870f0eee1bfc212852b1aca3bc410a81651bc608c411a8eaf1cfa04340f690ed11ca3fcc0af4035891e48ea009c1b322d5004601a80031c8a005c0088dff02a23bcc0098ef7001603940f981f11d7a3abc7cb8da30a2a078c36b803d1cfa10dc0a6403d823a0722009c0ff006900461f180350006391400b8001094e012405581eb007a368c0198041087a117c77b80eb00da1b6437d80110836141c2a581370216043400940118002129c92385350022010c01a8041087a117c77b803d02a23bcc6d180eb00121f9c25880490002129c05584cd099e3bec54c8efd0a5617c49b793e10c1e18f2021c001094e491c29a8011009202ac1f192ab090e2a640eb80ae80830004253804901560f8c20a80c70ea900f60248001006a118c03e4035800600d46ff8089007a0104253845700b9010601a8dff011200f4000930f00863bec77c8ef30a3a1b440018e4500823abc08680351bfe07ac253825d0aae24b429585f11a4902260218efb08d2368c044809d01d203d477b4043806a37fc2538042815f000c0008207059a0d7a021c4cd008200d46ff80030002464c8718206808300d46ff80411df613342b892aa8083010477b80351bfe3be400b80bf015e07fc75e821701de0914391879b00864102057c0351bfe11a40208ef7015e027205fc0351bfe11a40208ef7013a07ac057c4a722ed02766d180eb0111010604e8573000200d46ff8041015e359c41540af800200d46ff8ddf1056000401a8dff00823bec25284c308d207fc75e83e3090e02bc6d180e7011102be16688ac813b00d46ff84c32555010625285710462090c1be8029003e07a416980ac806b00d475e80fb1df6010401a8ebd000639140f9800b021a084405780be806b3be40018e45002e03cc6d180351de6111c46b80df1d5e07c40a1809d0015037e23480f301be05364678efa806b11a407980df1df6368c01a88cf1d5d00d61f480031c8a07c4142803481e703cc08ac001297903ce77c80031de603cc77b843f1de6000c72280171dee002c07281eb03e23abc7cc8e7d119e3bec2588437218503ee23480df000639140f980f30015037e6d180df01133be477a80031c8a368c0198017011203ec77b40898b163be40018e451b4600cc00b80010986128c277843d00da1b5c3bb8fcf0ed63bcc368851d08521884295405f9ff601b202ec3e326223e32021c43f050a3bca005cef701ca000c722803702c202241f0814d1df23bdc0018e45006e005c142800b1df612cc02e8d9f091e368c7c6804308ae4c42005c089050a3bdc02f8ebd0016368c22b8fa680bf022414283e10002017c01ac0031c8a00dc00b88d7006a123c7c682430aae050c7574089829a3be477b80e50006391401b8089002e3bcc21f84b100ba123c2498ef507c605cc75e811504860f049cd85af1d5e146c2ab81751b46050c221417587c616640518bf8822b3bdc77984b11df210fc00b80011df6367c2708da30f2210dc08a8e7c82e712c40018e45006e10fc02e84931dea123c0728017122a1e5c39082450ec2085c75782431df5058677a8493095e1574047414d829a00042319482829b3bdc0018e45006e005c6d1814d11ae00d437084930f363bd40a88ef301ca0cda0a8c4551f4d053677b844f1b4503fe25180fe8287000c72281f1021a1b5c38581cb0002087410d8efb1de213346d041418002095a08ac1992a3500660018e45002e39f41098019091e450a00cce7d003208ec089ce7d00063e249c081bd1de63fa4464405380021dac6a488cc8033084c0018e450216014c0f98037010e005c0008d751aee302438090371f5e402437d871f253604dc09a848f0a0e010c23084151a920f6c77d81a7003104160f581f3020320ac6ff40ff8986000419540af8e3a1c3405740bf800639140f68ef9017e03cc6d140fda53637fa079c3e30086118498940bf8006391410886431dee410c77d90691f0e3bcc2ab84470c8102be0e5809d8aae3e1a048ce7d02164c5a03cc51d0a4e041477c4077891e124c20a8073809237fa037c0031c8a005c11a822b046239f475e8eaf03da19c2033c4a71dea12bc00b843d08ae368c07580390f2a1e4436d87c900e60bf40a88a5880c7203c6d1405fa97a368a01cc48f094e00e426d400b81be005c46b800b0dba3bec3908a7c809b086400b86ff0e161f24810921905fa0ee41ac8399078e3bc2022c2130ce2148400a871a80834ce4757403591ae037c8ab403194b21ada002c0af1731000e001806f087a017c00b804d08be11842298ef91b463bcc0028e7d0a4200c477a80b5210a37fc3be882b1f5e080405f40319b463bcc77c8e7d0a4202747e783e30986106c02080fd0452070412340058006013402f8001000a128c1f184c30836010418a9158800b017c037800302263af42298ef308c2368c22f8ef9087a3bd4018822d008a07ac0028034808b08b400b882b1bfe02d428e8035a2ce3bea018c05f00de000c0898ebd08be3be47578031105637fc0f784168063017c037800302263af42298ef31dea11846d1845f1df210f40f580f3000b147404890428007000c77d8ef700de017c0008005022639f401884b5096212bc77e8ef31dea115c1af806714b2) (ReplayFast.packedGroup 6 0x43cc0048ebd1bfe004c0054015803200540018e451cfa042c0088ef51de60f7425b805700123af40438039210a00d438087852012241423785570c1e00ec77d85611d5e01040f581ff1bfe00dc04780e3012a1b0c77782e504b65032020c0091d7a089421e81e5003648242228ef8807700ec0048ebd045600046f1403b9de6004477a83dd096e39f400a8039085600d4380878508de16b44829085087a00640018e450216015c04380011aea35dc77e85db0c22158c76e803b0d86097c020855f1d5d010602b80111dea021c0018e4502160f7401d86c300123af4115800104aa000c722803b0df640240048ebd002e07ac0ff81351bfe09ec04a403d874a51d201ace7d0006391400b80348073000c72280170efa3ebc01ac1630ebe524c1ac8eaf07a23bc200cce7d1de6004477a80031c8a005c6d18033006a00e400c90848073368c2248ef2806b368c00a8e7d1de6002475e85271df608ac01a91670a2900d60018e450066004477a8ef3096e005c01a8ef701d6429403640358012073475e40198efa1e047d786e10162365a00ace7d00323bdc2478ef3000200546ff80351b4611846a48efb0442002475e80351b463e5c77c8521000639140088ef5002e365c3848781088a421201ac0111dea005c01a80b71df100d60088ef5002e117c02984490169005673e80191dee123c0088ef51de612dc0048ebd0006391400b882b03fe3abc10c86591dde203c6d1803301d2005477c845f210613242f8802502a90056223852100da005436b4019891e004477a80091d7a00042498dff00921de4923876703d63abc00c80f10069006610c80031c8a042c77980091d7a004477a80190e0240dc38685ed03960bf42b08efb045635c426a8efd060600d617a8eee8033086426c80031c8a042c0088ef51de612dc02b80091d7a021c00b8d97262e148477d8ef904563e5c6d18515006601b402686d68013000c7228017000200d410b80191dee01040778dff0072123c8c981eb048a1c7c81b80091de600f40484009806a006477b80ef008237fc0008039091e464c0f58049015a00242c5823b00223bd40018e4507c201dc28391b5040e010c73e8df10066116a021c83b059e0e3a01cc019008237fc004803900a2116a01cc03500323bdc07780111dea12e410b808721ce00640208dff001200d477b80ef00223bd425c8217002e00e473e8043007a0e0477e83031dde4c340f59302807b002400c80411bfe3bdc77980450a2a10fc01e92b6808b004477a83dd0db6411400c8ef701de000c7228017163601146018da28087006477b80ef00223bd43ca8f9c8073000c722810b003200d477b80ef00223bd425c8217002e137c3ca8797206e1c840af8893262e09241ac8ef91de60ebc8ca91b91de100260048ef3087a00640208dff006a3bdc10b80111dea021c0018e450002115422b8ef91b4601440218067008d002621e8019008237fc01a8ef701de085c0088ef5002e00041ee80091df2147458d877d208a1c8401c4009887a00640208dff006a3bdc0778217002e000423180090e3e00e63ca80390489011e0f59192808b00d428e807900d500f60d08ef88033006440780931b45006601e80451df2006402394c51b45011e01a82170006391400b803301ce44bc0364019806a000c72280171cfa00646d1803301ce01b436b8437011900660228ef908be08ec0088ef5003237fc2548113195d011601e8035042e000c7228063008700cc1f6905321e100f600181051c8900d60088ef51df600d425b84af1de641a477b4035806a3bec0218045007a3bda022c0351df2010c22880628087010c77e80351df23bec0018e45000201146d1803301ce0fb436e872100de378a022c0031c8a3bec0218efd0002011c6f182311d5e07b411a8e7d006a3be400b8045103e3bca023c0ef01da3bbc32b8ef68087010c7788215006a3be40088ef5010e000c7228309008e37fc01b80e100820174031805100b501760238dff008200d477c8efb20d211147794047806a3bec0008047087a00f477b84c72131011e0218ef10612085401a8ef900223bd404380031c8a011c6d180510066039c02dd00707d9011e0218ef106123bec000881f1de6015c0238ef7098e12a423084ee808f08540088ef5010e005c00080ef28561cb43cd803983d600e48c940439df608dc0008043098e3652021c0351df23bdc0008efb1aca3bf401e80431de6004477a83dd240641143ca89148087134402d403d9df210f421f912d1de500d677d9361007a00d40218041008e145202dc001046e3652023cf791bfd010e77d84c7007a0004277803500223bd49b08ef3095237fc02192b503420062021c4491b4500d677d803d0006391400b80010086368c01980e700da1b648048035098e13bc24784a901f900d600b80031c8a3bec0218da30066039c03686e10f361b5c36d93611de63bdc0208dff0092011c73e82130069011e77d80411bfe012477b803d195e4d8477980111dea12dc1ee8017000639140218da30066039c03686d70eee109434c86e10f361b6c02b8533010e00046ba8d77006a084402d82151d5e3bc408e91ff1aca0dfc77e90b30bb200b412d86bf021e044487d84f8806b004477a84b700ae021c3e480471dde00d426e4043807a0004a414041800639140f9800a807b)))) (q (q (ReplayFast.packedGroup 6 0x2fc403bc07f0bf208bc5f6407587f60902039d1cb0792028a037cfd50bce2dd2036c6870f950116022837a80d70d1c5d34069899a1cfa033c5bf1c01018e2bf86e280c3009c2f1405f8d3a0aa202ec69b02b9016e2f38b6280af0cec4bc829d16e9014e3ad912880a3026c865402f805e001c5cc402f805e014c5ca805700a22e4c0598b9880a31004297402f80a2015c0298b9505a200bc02d8b93080a05bc297405b80a2014c5ca8057005e2e6c5b282d300921aa4341862d00b62ca4a2787630d6650541178b9880b7014c5ca80570d3a0ef40298b950d3a014402b802f17360b4c02494370b762d1c27d807509061eac19c8e1f1fa214cc3ae8803237a2e62017cb6500a2014c5ca80570136004400a8b930c5a1a140288053172a015c16980490d5250dc2348b4705ca2e6c01787fb0d6620543c687630f46127424f839f1fa2039433785fb0a222d0c8654015859a0b44a1b85bb05a647bc6e280150c39015e0118b9880a72e643008a1480a32e64027c051172a013c2fc8b9280a31a0455c887f1106013c5c9862f000e2ca403f869103d62d1c5cd86a3076608bc04d801113761aec3748757219615143cc404f80462ae45cd86a30d02013c4bd805116ca1be413c815a80a32e6c34584010816512402891c11605014623e8c891d8e1be2027c0251736193c20287a6809b0fec35e4049809228fc6218607187a01342028010809b310c622850701363bfc6154049981628fc3058c42808f0a0c069404580060efa021c22f12a1010655f8af90b820d4a01cc4fb23b100de0998352806b013c2e6403386861c1a00bcb6b175a005c5c8401d8c621fe200dc1c7277100665658b21075a2b4a001c019081a0fe400184fb08160ffc0608dd107e6305400d85e50bd100660018019083e00d4019801d003e100c0248037007207dc39e8fc306861fb40aa4039825e12ac329803902cd00ee52c8a9a8073107c18985f102a900de23e812f09560b5c0b3403380060fcc01b847d006604bc16b8167053100de01a80370056106427480390b7e006c00183f3007500e601a80370056106401c8018807712ac2d08b068073107c00d84e900060fcc2558b0701ee033432d86f304de17cc67891b2806f000c01b8dc706c604bc00183f30bd100de0138276806b000c644840107f6103c6e8803503460edc1914035881e000c846401b806e07da00cc00307e60064366880f095611f400d81f68033000c00c801b87e633c400d80a9006a00de23e847508f21cf4a828dce806b04bc14b4019800600cc7e680188037103c20180490866006a019c47d122e04bc16c865301320e4a00cc01900060fcc1468033006a13a420180bd05b207dc255930d18e601a44fe80231546259450e8d3b14fd00d63f18fe7003500ce8e3948e80370a349c9854d1dda3ca41a687a48033322420081f70aea1f8c7f393930a9a3ca47808db90722001c1608a9a8007000c00c8033025e027c16582f51bc61aba001c475006615c423e801b0caa0ccc6bd82370bca4af40e7839125c2008c96280010006356a00dc01b08f200d41348dda806b0bec05282cf0059006e019847908ea009c00d95051ba900ce16981f726d615e42ba8501003202940f38dd8803304bc25582cb02cd00360068788802f0b0c5cb40158146140c2a140138d82357a008ca770022341c3038d0c80230044686801315e6005453b80230c023424a1b80a305a60f2200acd0d08024f6a009cc6d1a1a29dc009862f0c62341c66784010c16328a009ca77064e3434340801117ae026c3748d0e8023001c686400b80460e44004cd5b113648a2001c5d509310006000800908a63bdc0088ef5002e002c6d1843d0006391401980eb00da1b843cd84af09c100260018e450016368c0198001002e0f849c08fb71dee12b40048d9f1df1002600083e11f6e134477d93811dee4fc47f3800b1b46002475e80111dea005c009819d259243a42468eaf0afa15842278936802700049c08ef71dfa00042688efb0016368c07585cf00a2004477a80870026088c778401381ae46ec9db91b880170454000c0091d7a004c000800b03323e22005c00100123af400982271de6368c005844701023be2005c0031c8a000400a80111dea3bcc00b90850f021b8460180e901e9000613f800100123af40f5800b1bfe3bdc009803501d6006201ac0111dea005477990850f021b8400080091d7a07ac0058dff0026000c72280171806006682d8da2800300540098ef300123af40088ef50006391400b80011dee3e646d18515006603ac02f4001802a002475e8013044e004477a8ef3002e00047cc82511b46067477c80c9020100560048ebd0026089c000825500123af40098227002a067400481411d7900560f58ef31df2147477d8015006a01ca00acef300123af400982270022005494a91ff0af63be428e8060802b002475e8013044e000400a8ef31df2147477d82571b46111c0018e45006607ac0088ef507ba015c043801702d6006401a8dff03fe3abc08691671dee03ac1f2806d187600b201ac0091d7a004c113803480333bcc77c851d1df607ac0048ebd0026089c00c8dff006b459c005401980123af47798ef90a3a3bec00881ff0af6166a00ac0091d7a1c0c009cef300123af40008e7d0032005429385211df63be40d9824f03d6) (q (ReplayFast.packedGroup 6 0x34798409987ee10246b5869d0b660104033800725e213c413a82ab240a371409083871a62025c2028098813b1014204908d05a602662a78c6b2761010634e92f109e20fdc2048d6b240a001c2d98455012e37141748645085e1a742d9800708aa4bc427883f7081235ac90280971b8a0ba41518385063a4ea411980db000210149a386670ab209e4200937711a2026c2d1826325fa4dac54d8041057e3dd204bc1211a620cbc0df8952812709840038952811f00bc8938048810f19b4365851a810b2eb469a83551a31020e8dc950480ef354454a829b17d501961cb805480af4de409540558296094c046808e809f10e47818d5a808f14342cd8f4d0046186a007c8e7000e213c023880111ce225c7af86070c16003c47688c1080a2c72007c8e7115e011c40088970c16181c7af80a1001e1dbc14782d310c221b4202877e801f003c45580470ea6239c45788990d22230c7f982bf10ad003e0248897010a22bc473868b2392011c3a980a10c1e003c05d80b9118601947f940478142011c169875b115e0214052804f00ae21c2027c0a5009e09e4041804700ee1d6c3a380a111ce4da444f88911ebe49d429981290df2027403f80550a35013e02780a105a6011a027c8e7000e1d6c3a388af010a013c521936910dd020e02380af0182011c3c5875b014202c404f8092808f1cd40238087010602ac05480bf013202ba043c279008e1e2c4738681010e02bc054809f0b0a02da043c27911ce219443d82830df2232a041c74711ce21645ba8096809f21c45ba8890808f239c435804711b21be413c87470e6a013c5ba8007081602b2027c04f11cd01de01780770eb64da4473874701062dd4003889081071d6c9b4807711ce09e437c809d050220fa03bc077010e239c39a808301661be446c87c310d502ce3a3873504f22dd405280ad912a02ac42d4097800e216a03bc0770816029447380b311b1021e16980a080ef1d6c0508077016a02b43ff8f6700ee02d404380c10eb6025a060c75b0142239c169809d000e02ca043c0b50eb6021c04bc0a1012721e49b48092810f021c04287b5233e1c540418171012e21f40fd8830812f05c447380a105a61f4c04b888e816b02a40578279017e02d404cc087010a1ed48cf82790eb61cd4457808305d60c9c41c884510924da40018098817f1cd4457808310ca0bac193884681531cd44578083015202fc4329285108d02fe0548735115e020c05a87c3250a20e205ac86310b2021c04287b5233e219c3ad87150142020c9b481fb10ba0c6c41640afa6a60282054c7b50eb622bc04280871196231c8cf88d5000623b48f288a280ef20243b988e70d0202a4057858500ee02d437c80b790da18c43f286a311d902d604380850f6a467c3ad87470e6a1c54457808304f202ac433885916ea4da40fd835710b6217414f882c8163028447386f9016101de03b875b014222bc04282d310e2479444740778eb64da403b40b185a6027203bc077014102be3ad87350142239c46586f904f202ac43280ad90f64da4169889e8157020ca5940a991ce010c052c00711cd028601188e6813f021c041862d23cd025e3ad8715010a020c9b48096813b221c9b488a2813321743da87470e6a0214043808304f20bbc1a886b10c5618c433788a7113a15a4763847d1141025e0fd882e812b1a0c328409385a6227203cc2d50861019689b85d5057e1d0a02bca4310dd015627f84fb09fa0b4416980a10059010e02185c30bc1010e02a8057008602cc0328c6480ab015c021802300fe011c02a853f159e0514498405580ae010c059802300fe01e466880550e222f040248931054a323a03cc043016631940218bbf1002008c023862d159e00bc24b807785a6012202bcc75008701dc5ef8077016601fc0118057008601549dd868f00f205145e98be5124200bc31686a70a7e34ca03cc047158501de03f802300ae010c02a80b3008e01dc03c8ae715fe193427b85810d4e1a44340802f15da0cec6568fd5012d01e602182d3004501de0218023008e0b4c57d40438542011c024807700f225d402b802300fe05142fc804280f314fc0ac833e80ef01dc02bc0b30c0e015c2388a6925fe20043cf80b30c0e026c96f8a6680af181c02b806580f2004202bca7300ae18b404d8681012628ec35987190ec63d6403240938d461aa461840578022008c169805680f31a3c0ab85372381015e04d80470efe2bac4fc4047808e024a02ac4070bae1c9a023c5f9012a011c1178d5c808f001c04c8049012a0154059804719a22d1c141905f0e8a0e7403c404780aa02643178057013a011c591409d8d462c2c01740578d462ebc5858b2e80ab026402a80490c5e011c0174055812a02640498007016617e404e805523d208bc0a440558132001c02483ad012a1a2c094802f111a01e414180dd189e1f6470189e500ae015417f8085189a156c2608329285d0276299804905c200ba04cc093012a0b9409580990c5e001c2fc80b3005e0a0c11781490b91026627d85d703b203443f08dd0812b026c3178095163a38f40174095813618bc04a800513750256351809b0c5e001c58580651375024e003807e812309a417d408b98d2325c64c808b16fd023e4808e32811b163c4a9407d80fa00ba044c2cf025502061a28ced0d9d01f682f804880f3) (ReplayFast.packedGroup 6 0x459c2d184d50cb614d400280d909a226fc2cd8079099a005c2e68035030a41b434f84ab04f2001ca078370802f00147fb8cf1009e005ca8d802b072e00141da85a701260984010402b8cf619dc1494017809e166c678867b0b9a09e401a8005002e00aca41803104d608d48968d6b22ce0ff403c81f5014900c60e08ea5037100ae4c18119023e4ec200bc0170c6e0e4200bd4830cf600d403c839106ce35ac1fe80a8800b00ac0028031002e00cc032878309aa0e5c0674065800a166c01585350cf60d0c1a585cd0046020c6ed855918ba0ff4032403180620012015c005009e00ac018c0690cf60d2c4c1803080d317943c1916709a213544df924e809f08ac678859b00f20952015c0050b3600ac4c1834b0a0607842f285508057001400b802b00674d542f884d50f0500ae002859b000633c46a48039002e00cc03484d510d2196c2bd94ab03c200ac33d86731ba61ae437c84110a9a36dc54d872b07bd00ae0f085cd006a15641fe8f9b015215340e191ff06e60dac01540338b3600e49bb81ae802f13443c186770696260c1bc8fe6800b005c2e68005006200cc1bc869d009e0f849f8912105e6196a027c3910002008c13c85f10c660bcc01d8a59057e203c7868f0b0882330201dca33143a29544448aac8067005c00280311fce00cc011803b009e0ff41c8854d27263cfc6ad404f806a17346e78dd10ab204945f7403b806600147f38017006a07dc29a803b05960f3a01dd1b900e100ce00280170b9a07dc1a18033009e0ff41f290b322760db4012854d1f360c14478803a809f17342ac83c3078a0d0c01a853505ee00f401286231f8e19b489d88bf024e0d8428c928d0077094c0494033800a005c01880350b9a07dc29a82e5257a009416582f305ee004c9f383830066156408b81db0c4604241cb817b1f8e141c6f481b5036e14f415c4033805201d47f581e48063493c97085cd00b200d429a83430d3a001c902816f0cea37746988125024205c41d3902702360152002c017006a173429a83f7000a00c46e789831ba20494927920525c100c6a389003204e0032002c017006a14d40028013a7120d8a002c04f002e004c3988405080210f42e6827903ee0b946a6803b00f64e0422b80310d3a001c0068733006610e4032836b037605ec0088739000a24f2018c0230722151c179803080f717c413a865500460e4421c80010a8e3c4415f86b68077465423185f104ea195401183910075013e00b801303ee4dac2e6898305ee0b2c29a8729009e0f1445c80230722169c1da8546809f1cc41e784590471004e00b85cd0a6a004c4c1872903aa0b2c17b82090416425c1148139029e33cc1da87128027005c1fb803503ee14d40278013237210ec16583cf00e30c340564013802e00d40fb85351306004c0f0821e8027005c02783c3078a053c4c183430b9a01c4408867f024a08fc009865a80e3005c2e68279080a10040088d4d000a0f0c1e2814f0a6a0db4344834304f200f417982f70cb618cc9568071013e0d6c2d284ba809f0fdc01a85cd0a6a373c24591eb1306374416582f3024a076c33f814f0d3e196c1c18013a55a004a00bc673009e01ec2d986790cf60b2c043827100460e9c4c181e10066045c08e84050802356c21c8391268e005c1ae84951ca1021e2d980231ab633043018a9a80f719ec027809d074d013e02791b901ae033433c81f70a6a15d404586550992134c057802504aa023400384391982171403d808727261b5203dc54d00f606840db813e811b154c27180070872023476b40af89a619e42ba91b9019a16cc29a8401130602bc6ad84390b960bec01e919300d61014123854f1e6a3d1c1b48538815f172c37c408b8cf207dc2ba804f2372035c1d4867b0b6602bc7f384c50802260c32d831f016208fc0ea8405268e001c2488d4d1ab610e404540b19a9a16cc37c84051ab610e43db93470117022c7c183d501561db47b384ea815f033426b865909ce139401285cb23260bea027c67b0b6619cc33c81f70de633542ba80ad1af6196c02783d301f2172c17d40ad8de60f14027c0231eae013a055ccf50c5235b203ec74700f902a62a68992814b4e4c2c140a1800601140fb84730bca167204fccb1061e378412a83ef074102163148d5e802718cc14382e5013e0d0c009850707fa19b42ac9205072e042409d8477178a05ec202840b0c8e0c3c2b194070a7a001c0964013813e0a1c14480a105a6004c23b86f3130619d2009c09f01420b4c13c80110c9635343198085000b008c20b80050026132c6734085814a01c433285f50f9e0212052c5a5005d01c604d86c50a161e747b3800700e227a2050c653009a11dc26782f70955027e143828905ca0e5c0bd80630a0e10141fe866d0816158c6b585591246501c084816b024e0d2492793070a7a001c54d4063800e00bc4ec8d3d002209e409983570e9a1e8c031407982e201e2033cd45214613041d9833b0ee61d3c36983d507ae2dd47e580ed042e019a04ec1d50861026601182b280570d0c6ec802b0309003e007872c812f003ca134067801e4be2020c00f26410036020840900ce4bc4145869d000e4bc427880411e8616cc13a82ab07ee10246b5920500ce371409083871a6210040c2892d012e027409285cf01320f149a2905705ee10e47888db31e56))) (q (ReplayFast.packedGroup 6 0x2fc2038c00119e901be0008d3480db00046b1406980023462033c0011839019600089a480c700044cd40618002291202fc00113d101760008afc80b7000454440438002287201fc00114a900d60008a32804f000453f402395320052003c4fb0029000600380010df209e401380230a620006003803500860e449278077000100d60118645006a001c02d81b1018600fa02dc0230b76001c97085ee806b008c2dd92f1006a4234009d43707c64bc41348645059a0bcc32d84c309463e1c00980a280b3102c04d4043800e010a01cc3f9007101562ba801480a74d0400a403d807a0812027c08f1b3a00ba023c2cd0869010634383ca807704cc6274039881a0e3a014d065005d009e2e9808e801b005400680290b6a00e431280a3004e0fdc9a985b5007209a43128481062a004e2da8035017a150c0098dd10f0500e62da924f00720c7401a86472a0a00ec2989258807715dc47b83c921fa12340b686f48073009c01485b5006a4d4c32380a304d202f46e2857b0aea07742d140278bee00a401c80270b6a00d46e38c59008206ba013c029007216d401d857526a615dc136869f0052009c01c803b0aea16d401a801326a615dc136924f023a1a841c1403ba6a600ec711404189021c9201dc029007200ec013856705a616d405186a110220f2201dd1cb0af607746788392805316d401a935307f611f42e3831704d202f401691d5238e01840f08de3079a1622006c015001a4de42da80350a6a02f401d80290f5614ba01dcdc7286d003600683f70b6a100400a803526a64b84992842f04d202f4016803b22fa2c6402085df0f0601ca020c3d1014500ee3109165024615ea00ec6a30d0e007200acd3f009e34f4011801505ca4de469b4015809e34dc01d80531a7a011c011804102e2031c1698391002a2ecc51e924f0d8e000201dc053009e015401d8d371a7a008c0208171018e284c00a8601171901560278d3d0046010463e8171018e293400a860118fd014e0278d3d00464de4580403b808e00ec69c8d3d0c0228a401d8d391a7a18040278a8f067a01bc3ae8fd080770eb419e804f1a7a011c2e78fd111621d8c3ad8279104e1dbc37c92e7094241dca318be70982085c04b803a809f4ff469e4047800e34f2010c2d30009007600e8020808334f401789cd008e0104004897d009e3f8c29d8d1a809f00bc4e68d3d008e013c37c827910021d1c5ba800717c9013e02080090c0a34da020c405000e0102023c0111c1e346a020c03f00fe2f9a01fc35900fe321c1ac807f1aae0d64011807f008200fc18f80470cb6041c6a8404786b2008c03f80410c8a354201fc61925a60d6403f8d5106b214bc3b888031ebe1db47b3835900fe066c3ee860d0bfe0ad4134803e80830d6403f8601152900eea2b80530ea500ae27d80d0801f0ecc3a9876f10423f2c7f0805d07aa428c6a2830701da164c00740218fca1acc4108066803b1a0c359874f0fca20843a986930b5232b46a292750766519c85190cb0dd2044431d863902fa148c020400980422ff40048007198100266608bcb003a1be413c802b005e0cec0378b750ee21d1456c8751001215ac7f78a5e80572d04660803b003a2f2c348806f1046102c015800918c215ac93f80728057297c297802a80772f2c01d804704f24d4a023ccc11682440c4bc403b803a2f2c660802f00de330c411805b1a8a2b6418f86330012196c8e584a300e500766608025003a2f2c01785b50b9a09e49c98978803b102c5e5802f196a1a0464a806f003a326a01bc1d907d500ce2c3803680130b4c004402b8c02182c56d4017802e001c0044017802e02146734017a81e001433480090a6a00ac336802f0d0e1acc3b1804913c6034c09482790b9a101420880171ba6154c6898a9e80570014553802f19ce00ac621809b010a278c6388031875a01b2015caa718aa02ac4f489cf1a31005e00280170056520a00bc0171fce00240058005006600c401485b707fa0fec1f183e5272600ec1ba917f1b6e15f4023403b9f3602a483d81c28063005c01980050062008c9c9803b01322a6a01dcc13135a2d6c0bc8ca88063002429a840b0822248c018802d06ea36a2019c023072e051a018cfe71b6e0082015c53501960b8a010c0231981005e00485350b664bc434e8035002e0e5c01082750bde0de422a864b080a00ac0318637030900ae2d9838918f20e8a010c535000a002c0048017072e1a742d9838906ca0da40108731080a00ac03c866702d21162015c00925e216cc01a869d0a6a06140314021802e0dbc1b292f100b20e5c2d98279006a1a740038025030a10e4242805f0a9a4e4c39981bb11d20c3c30940178b6600d434e800725e200341bc802500b2003434e85b300be01542a693930e660c640c28546801300149d2802b051209e400283910046002c29a83c911363c8c21c8079017a002400b80210802028c2ba402187220084a418267153500861c88001019a0cd4a228f090c66008200bc3fd07c60fdc7cd80550afa15348ba830480130f24004869f0dbe005a015c0050722008c29a92f10b9a0ac42db80178002356c1e4889b0012366c00b4021857e00ea00bc5d51e49002e00580050a6a0354171400b802e001429a8ff70b36168c8b380d909a213544df8079055e008433c86730aa245d41c6800a8043) (q (ReplayFast.packedGroup 6 0x1b403a86a3005600a405d400d80720022005c27d00e90026017809d0016026c00493470d520f2c825833d1fa201b2005c00b007e0122005c009002200cc042400980160024318807480130024046400b8012004c00680810016005c0118430801b007c00681eb0012027400d9353017618b403883ad005e010c139401b84f20034358802f067a0d443a687a30146004409980be801b004c004801b011e0034032401b8012006c9a98004803709e400d805f116200ba00dc01300120234006c0090c5a02ec0128045001a260c1cb8391006e01aa00ac055002a01640288046802700040248009002601c4034862d0c5202ec03d802f00364d4c02f8279194a0bdc0948c35277d004e00480410119002601080270026002405d862700f61ac4017833d005a01a487f81532356017c0948131014e0b3405c8c67041900b60138399001202ec0278027075a0272013c009017618bc00f80748043002405d862f00e9004e00480bb0c5e01d4009801f80020122009c0a30022002405d862700f61ac400f802f171e02e404280a7059a319c1d88012803f13a400480bb005e189c03d86ab003e1bf405b876f0c8a02740368ffd20ed007e19e84f303562d32009c4e924ca100c1688dc6801305c40088013001201ec315802f00ea028c005806d010a0274024804d075a385c01d80350159004e004807b0c56000403a4009a6f210040098021016e00bc004817100c2022c013840f169a006c3a2807720960b448d481c5003e020c01a802c808b00d44c191d880030b4c2b28001004202ec03d8627005e011404280110122322a022c2d30151010e04c8133010d010604e862d0c5202ec03d93530f7a00ba01fc00100ae00f6020803f0176011401e86a70051010601e80b100e6004427a809b000204ac02280bb0c5e1a0c02085bd286d010605b8073002202ec02285fd0082010a039c3ff000204ac0aa943705b211ec126403f8136000409580af007d012e3178683050600745b3809e807f00fc3f0803f003e0b6409e945e808b000403a4041807a15fc353804120ca02ea020c00100ad00f601f8001025600f402c8045010613545bb403d800204ac00f82d90fc2374401687830045007e01e804b0105000600f802101760b4c03d85ab008200fc34186f100020e9c007867d01364df40414041803e0234036804105a601ea020c021017618b400f80af0d4601cc3d98041005d01ce23593710145011601f80aa803f0b4c04480730596030405081f7008a0d2c99c801f072a35bc3ac40c1814e0b2c0b886230956035c0e884e904161d6463c861680e70b4c03940bf89e6144205ac0bb050200ba058c0b100d902be2c0808c815b071400a40098c06002200ac577002902ae2bc8014810715ec00a407788fa005202cc481002901460e980148097120c00a403f83b2005201ec501002900d62818014805700ac02c80aa805702ec055802b0135007604b828313e9001605d80038c5a0232000c00100060bd41d2805104120b4c002808100060c7c03d83a90d4a337c0558f830139000e169807b074a000400280bb0006005400e80ab04964e9c31984690cb604bca42401d8002007401a400385a6000400280bb00f6155c0578e2d0119000616983a500a21d6400180ad00f61a9400280730176337c31387f91faa1e840178011000249aa01ac2d3000a003c209401d85a601ec1d28051000a02ec66f86270b5600742748759000602b4061401d85a601ec00280bb0b56189c66f83a5062a0074055807b057a476c319865b09da1eec37280bf00290076169807b000a02ec2d5862719be0b3c18a8051006a003c04d801d078a053c061401da5c20e44770801d008500d617b8291009600f200ec035007e007403b4051819208a405a80c104760ea4953802105a602ec66f808300f61594007862700a1032611480b501820c7c1d492a705a6008405d807b0aca003c313809b07ce0272060c8a9016b08a405a80c121fa196a060c0b505a601ec00280bb0b56189c66f80c1018749dc15e40c18152026a05fc46b011902d618a82290206095405a8021029e059c20982d3001d02d611491ba8153003c03980ab00f602f405d862719be1a943fc802f083a0246140807880e702f401cc0bb00570ffc004860900f1003e00780a70056000c2cd81f72912024401c402b801e00ac04e403783ae0052015c049005e1f04036400f80f602f405d862719be00ac01b809d01460234017806d0ba62d9c00a80730ba607ac19d80a90092185411d823d001d00de04e802b00f602f405d862700da01cc017801d006e02ba015c02f00da01ec015809d016a02bc02484fb05aa0e6c05b869d0f0e1c143e88264816b01ec05e80bb0c4e00ac04e86a500620122015c0bd19be01ec05183430056005405a84f71f02023205ec40b018e005a000c0012919013e000804e817700046aa40b98002254a00cc001003102de0008d5a816b000421c40b380023402058c001278902be00087b6815b00049e040ab8002503a054c00111c502960008c2e81470004694409f80022e1204ec001191902660008cd6812f00045b540938002336a047c00118d102360008ce6811700044b24087800226ca042c00113b1020e0008b4e80ff000459e407b8002357a03cc001153501de0008aac80eb000458740738002) (ReplayFast.packedGroup 4 0x50006002405e935304f202740518005000200bc03e800500da0004004882100920eb49d981c50025001604e806d005e01d400280070c620232002c6a300ea001401586870d661dcc3fd873700f2002c25e832720f20bc40f98084800f000c2058008800b000c0638008800702ec006809d00da000c0038011007a00142c0801d13ea019c00d8096800b01b4001800f000e004401e8005013a1a8c05d8683278e0b7400c87cd00fd003e0038011007a0014001809d00da003405d809300420174052809f0b02012c069400780020014001809d00da1a8c00680af0049000e00680bb0006007c00080070056027403686a3001a02ec0178085002e0122003c009003e003c017800100da027405d804901460eb40038695004609e400a858b189500960248031005d0016006800480471fdc20e81c51046004a010c50f00dd007e008803d009201b401780bb00ea0a0c04e801b8012417c3a28f67067a0eb49d98591038a016c009c6950e92162c2c6805280230274008802f000202cc006802b0176004c02f808700c618b40184013802200bc006802b0026000405980bb002e01c431680c501a5005e23f80950119004e008802f000202cc006802b01761a0c033862d0ff2018405a841c8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39239 : (runProg 6 (evenMask 217) (s39239,get4 s39239 0) p39239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h69 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u34 := (R u98 Z1712 98)
  have u116 := (R u52 Z2666 52)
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
  have good : Claims4 f s39239 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z683,(R Z5068 u84 84),Z683,Z683⟩,⟨(R u98 Z1750 98),(R Z5516 u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u52 Z2675 52),Z6985,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4286 u48 48) u90 90) u112 112),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z879,(R (R Z5156 u84 84) u127 127),Z879,Z879⟩,⟨Z1911,(R Z5628 u96 96),Z1911,Z1911⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7243,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4749 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z5286,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z5762,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z7614,Z3424,Z3424⟩⟩,⟨⟨Z550,(R Z4948 u90 90),Z550,Z550⟩,⟨Z1387,(R (R Z5385 u90 90) u107 107),Z1387,Z1387⟩,⟨(R u62 Z2356 62),Z6728,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z723 7),(R Z5088 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R (R Z5544 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u85 Z2761 85),Z7048,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z290,Z4391,Z290,Z290⟩,⟨Z940,(R Z5179 u84 84),Z940,Z940⟩,⟨(R Z1950 u34 34),(R Z5661 u124 124),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7293,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4806 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1183,(R (R Z5312 u124 124) u127 127),Z1183,Z1183⟩,⟨Z2198,(R (R Z5795 u107 107) u127 127),Z2198,Z2198⟩,⟨Z3472,(R Z7737 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z581,(R (R (R Z4984 u48 48) u96 96) u112 112),Z581,Z581⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5406 u90 90) u124 124),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6807,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4138 u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z772,(R Z5109 u84 84),Z772,Z772⟩,⟨(R u52 Z1824 52),(R (R Z5568 u48 48) u112 112),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2850 u56 56),Z7094,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4511 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u52 Z980 52),Z5210,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1997 7),(R (R (R Z5691 u48 48) u112 112) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z7440,Z3318,Z3318⟩⟩,⟨⟨Z479,Z4863,Z479,Z479⟩,⟨(R u57 Z1250 57),(R (R Z5340 u90 90) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2256,Z5823,Z2256,Z2256⟩,⟨Z3550,Z7819,Z3550,Z3550⟩⟩,⟨⟨Z597,(R Z5019 u124 124),Z597,Z597⟩,⟨Z1578,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z6875,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩⟩,⟨⟨⟨Z141,Z4207,Z141,Z141⟩,⟨(R u1 Z821 1),(R Z5133 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u98 Z1857 98),(R (R Z5597 u96 96) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2939 57),Z7173,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4659 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5257 u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5732 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z515,(R Z4915 u84 84),Z515,Z515⟩,⟨(R Z1364 u28 28),(R (R Z5364 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R (R (R Z5849 u48 48) u112 112) u127 127),Z2310,Z2310⟩,Z3595⟩,⟨⟨Z644,(R Z5046 u127 127),Z644,Z644⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5475 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2652,Z6906,Z2652,Z2652⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z5074 u84 84) u90 90),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1754 98),Z5524,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2682 52),(R Z6998 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨Z247,(R Z4294 u90 90),Z247,Z247⟩,⟨Z909,(R (R (R Z5163 u84 84) u107 107) u124 124),Z909,Z909⟩,⟨(R Z1921 u69 69),(R (R (R Z5633 u48 48) u96 96) u112 112),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3018,(R Z7253 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R Z4759 u84 84) u107 107),Z387,Z387⟩,⟨(R u7 Z1149 7),(R (R Z5292 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2149,(R (R Z5769 u48 48) u112 112),Z2149,Z2149⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z4953 u96 96),Z557,Z557⟩,⟨Z1391,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1391,Z1391⟩,⟨(R u62 Z2368 62),Z6744,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z739 71),(R Z5094 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R Z5550 u127 127),Z1790,Z1790⟩,⟨(R u62 Z2780 62),Z7061,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4414 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z958,(R (R Z5188 u84 84) u124 124),Z958,Z958⟩,⟨(R u98 Z1963 98),(R Z5670 u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7303,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4819 u48 48) u112 112),Z440,Z440⟩,⟨Z1196,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1196,Z1196⟩,⟨Z2209,(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),Z2209,Z2209⟩,⟨Z3498,(R Z7750 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z585,(R (R Z4995 u48 48) u112 112),Z585,Z585⟩,⟨Z1553,(R (R Z5413 u90 90) u124 124),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6829 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4159 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z783 u48 48),(R (R Z5115 u84 84) u96 96),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u52 Z1828 52),(R Z5576 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u120 Z2855 120),Z7121,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4562 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u52 Z989 52),Z5230,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2013 71),(R Z5700 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3323,Z7468,Z3323,Z3323⟩⟩,⟨⟨Z488,(R Z4871 u107 107),Z488,Z488⟩,⟨(R u121 Z1279 121),(R (R Z5346 u90 90) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2264 u48 48),(R Z5831 u127 127),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3566,Z7831,Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z5025 u107 107),Z620,Z620⟩,⟨(R (R Z1601 u96 96) u127 127),Z5444,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2585 u34 34),Z6886,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3763⟩⟩,⟨⟨⟨Z161,(R (R Z4226 u48 48) u112 112),Z161,Z161⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z5139 u84 84) u107 107),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1871,(R (R Z5606 u96 96) u124 124),Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z7183,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4669 u48 48) u112 112) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1089,Z5262,Z1089,Z1089⟩,⟨(R u120 Z2068 120),(R (R (R Z5737 u48 48) u112 112) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3376,(R Z7527 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z520,(R Z4921 u90 90),Z520,Z520⟩,⟨Z1372,(R Z5369 u90 90),Z1372,Z1372⟩,⟨Z2320,(R Z5859 u127 127),Z2320,Z2320⟩,Z3611⟩,⟨⟨(R Z651 u69 69),(R (R Z5056 u124 124) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u65 Z1698 65),(R Z5487 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6913,Z2658,Z2658⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z707 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1758 98),Z5528,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2722,Z7024,Z2722,Z2722⟩⟩,⟨⟨Z270,Z4315,Z270,Z270⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5170 u84 84) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1927,(R (R Z5642 u96 96) u127 127),Z1927,Z1927⟩,⟨(R u57 Z3022 57),Z7260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4777 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5297 u48 48) u112 112) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u34 34),Z5775,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z573,(R Z4964 u124 124),Z573,Z573⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5395 u90 90) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2417,Z6780,Z2417,Z2417⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z746 71),(R Z5098 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1803,(R (R Z5558 u107 107) u127 127),Z1803,Z1803⟩,⟨(R u62 Z2792 62),Z7068,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4450 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z967 u84 84),(R (R Z5195 u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5674 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3191 62),(R Z7353 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z456,(R (R (R Z4831 u48 48) u96 96) u112 112),Z456,Z456⟩,⟨(R Z1207 u56 56),(R Z5328 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2215,(R (R Z5809 u107 107) u124 124),Z2215,Z2215⟩,⟨Z3506,(R Z7756 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z589,Z5008,Z589,Z589⟩,⟨Z1559,Z5419,Z1559,Z1559⟩,⟨(R u57 Z2525 57),(R Z6844 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4167 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z806 u112 112),(R (R Z5121 u84 84) u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u52 Z1838 52),(R Z5582 u124 124),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2877 u127 127),(R Z7134 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4622 u48 48) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1056 85),(R Z5241 u96 96),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u71 Z2021 71),Z5711,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,Z7475,Z3337,Z3337⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4884 u48 48) u112 112),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5351 u90 90) u96 96) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5838 u48 48) u112 112),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3572,Z7850,Z3572,Z3572⟩⟩,⟨⟨Z628,Z5032,Z628,Z628⟩,⟨(R Z1605 u127 127),(R Z5453 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2616 52),(R Z6891 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3783⟩⟩,⟨⟨⟨Z165,(R Z4259 u90 90),Z165,Z165⟩,⟨(R u65 Z851 65),(R (R Z5146 u84 84) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R (R Z5615 u96 96) u124 124),Z1897,Z1897⟩,⟨(R u57 Z2948 57),Z7193,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4730 u124 124) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1102 u30 30),(R Z5267 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,(R Z5748 u124 124),Z2083,Z2083⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z540,Z4931,Z540,Z540⟩,⟨Z1376,(R Z5376 u90 90),Z1376,Z1376⟩,⟨Z2336,Z6031,Z2336,Z2336⟩,Z3616⟩,⟨⟨Z657,(R (R Z5060 u84 84) u96 96),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2662 u116 116),Z6928,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z716 7),(R (R Z5083 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1762 98),Z5536,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2743 u21 21),Z7038,(R Z2743 u21 21),(R Z2743 u21 21)⟩⟩,⟨⟨Z286,(R Z4367 u127 127),Z286,Z286⟩,⟨Z924,(R (R (R Z5174 u48 48) u84 84) u112 112),Z924,Z924⟩,⟨Z1939,(R (R (R Z5652 u96 96) u124 124) u127 127),Z1939,Z1939⟩,⟨(R u57 Z3032 57),Z7279,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4797 u90 90) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5305 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2177 98),(R (R Z5788 u124 124) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3458,Z7727,Z3458,Z3458⟩⟩,⟨⟨Z577,(R (R Z4972 u48 48) u112 112),Z577,Z577⟩,⟨Z1447,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z1447,Z1447⟩,⟨(R Z2425 u48 48),Z6793,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4127 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z754,(R Z5103 u84 84),Z754,Z754⟩,⟨(R Z1816 u107 107),(R Z5564 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2842,Z7077,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),Z4494,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z973,(R (R (R Z5201 u48 48) u90 90) u112 112),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z5685 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3233 u64 64),Z7407,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z467,(R (R Z4842 u48 48) u112 112),Z467,Z467⟩,⟨Z1235,(R Z5335 u90 90),Z1235,Z1235⟩,⟨Z2246,(R (R Z5818 u48 48) u112 112),Z2246,Z2246⟩,⟨Z3534,(R Z7767 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z593,(R (R Z5014 u48 48) u112 112),Z593,Z593⟩,⟨Z1564,Z5426,Z1564,Z1564⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z5127 u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1849,(R Z5590 u96 96),Z1849,Z1849⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7163,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4651 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1067 85),(R (R Z5251 u48 48) u112 112),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z2030,(R (R (R Z5718 u48 48) u107 107) u112 112),Z2030,Z2030⟩,⟨Z3352,Z7485,Z3352,Z3352⟩⟩,⟨⟨Z503,(R (R Z4905 u84 84) u90 90),Z503,Z503⟩,⟨Z1341,(R Z5357 u90 90),Z1341,Z1341⟩,⟨Z2296,(R (R Z5843 u48 48) u112 112),Z2296,Z2296⟩,Z3589⟩,⟨⟨Z635,(R (R (R Z5040 u48 48) u112 112) u124 124),Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5467,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,Z6896,Z2625,Z2625⟩,Z3801⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4271 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z864,(R Z5151 u84 84),Z864,Z864⟩,⟨Z1902,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7198,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4743,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1114,(R Z5275 u124 124),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5756 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R Z7593 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z545 u107 107),(R Z4942 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,(R (R Z5381 u90 90) u127 127),Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6555 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R Z673 u30 30),(R (R Z5064 u84 84) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1743 98),(R Z5502 u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u52 Z2668 52),Z6942,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z689,(R Z5069 u84 84),Z689,Z689⟩,⟨(R u98 Z1751 98),(R (R Z5519 u96 96) u124 124),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u52 Z2676 52),Z6988,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z882,(R (R Z5157 u84 84) u107 107),Z882,Z882⟩,⟨Z1914,(R (R Z5630 u96 96) u124 124),Z1914,Z1914⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7245,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4750 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z5287,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5763,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z7615,Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z4950 u90 90) u124 124),Z551,Z551⟩,⟨Z1388,(R (R Z5386 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u62 Z2358 62),Z6735,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z725 7),(R (R Z5089 u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z5545,Z1787,Z1787⟩,⟨(R u85 Z2764 85),Z7049,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z291,Z4399,Z291,Z291⟩,⟨Z941,(R (R Z5181 u84 84) u124 124),Z941,Z941⟩,⟨(R u98 Z1951 98),(R (R Z5665 u48 48) u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7298,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4812 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R (R Z5314 u90 90) u96 96),Z1184,Z1184⟩,⟨Z2202,(R (R (R Z5796 u48 48) u107 107) u112 112),Z2202,Z2202⟩,⟨Z3475,(R Z7738 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z582,(R Z4985 u96 96),Z582,Z582⟩,⟨(R u85 Z1484 85),(R (R Z5407 u90 90) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6808 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4142 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z779,(R Z5111 u84 84),Z779,Z779⟩,⟨Z1825,(R (R (R Z5570 u48 48) u112 112) u124 124),Z1825,Z1825⟩,⟨Z2851,Z7096,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4526 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z982,(R (R Z5215 u48 48) u112 112),Z982,Z982⟩,⟨(R u71 Z2007 71),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R Z7449 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z481,(R Z4866 u124 124),Z481,Z481⟩,⟨(R u121 Z1274 121),(R (R Z5341 u90 90) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2257,Z5824,Z2257,Z2257⟩,⟨Z3551,Z7823,Z3551,Z3551⟩⟩,⟨⟨Z598,(R Z5021 u107 107),Z598,Z598⟩,⟨Z1590,(R Z5438 u96 96),Z1590,Z1590⟩,⟨Z2560,Z6878,Z2560,Z2560⟩,Z3754⟩⟩,⟨⟨⟨Z156,Z4211,Z156,Z156⟩,⟨(R u1 Z825 1),(R (R Z5136 u84 84) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1859 98),(R Z5598 u96 96),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u57 Z2940 57),Z7177,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4665 u48 48) u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5258,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5733 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩,⟨⟨Z517,(R Z4917 u84 84),Z517,Z517⟩,⟨(R Z1365 u28 28),(R Z5365 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,(R (R (R (R Z5852 u48 48) u112 112) u124 124) u127 127),Z2313,Z2313⟩,Z3596⟩,⟨⟨(R Z646 u69 69),Z5047,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5480 u107 107) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2655,(R Z6907 u28 28),Z2655,Z2655⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1755 98),(R (R Z5525 u48 48) u112 112),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u52 Z2686 52),Z7016,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨Z267,(R Z4298 u90 90),Z267,Z267⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5164 u84 84) u107 107) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u69 69),(R (R (R Z5634 u48 48) u96 96) u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3019 57),(R Z7254 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4761 u48 48) u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5293 u48 48) u112 112),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2157 u34 34),(R (R Z5770 u48 48) u112 112),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3441,(R Z7690 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z559,Z4954,Z559,Z559⟩,⟨Z1392,(R Z5391 u90 90),Z1392,Z1392⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4022 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z740 71),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1791,Z1791⟩,⟨(R u62 Z2781 62),Z7063,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4419 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z961,(R (R Z5189 u84 84) u127 127),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5671 u127 127),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z3181 62),Z7304,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,(R Z4825 u127 127),Z450,Z450⟩,⟨Z1203,(R Z5321 u90 90),Z1203,Z1203⟩,⟨Z2210,(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),Z2210,Z2210⟩,⟨Z3501,(R Z7751 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z586,Z4998,Z586,Z586⟩,⟨Z1554,(R (R Z5414 u90 90) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z6839 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4161 u48 48) u84 84) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z785,(R (R (R Z5118 u84 84) u96 96) u107 107),Z785,Z785⟩,⟨(R u52 Z1835 52),Z5577,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u120 Z2857 120),Z7124,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4567,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u85 Z1051 85),(R Z5233 u124 124),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u71 Z2016 71),(R Z5703 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4874 u107 107) u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5347 u90 90) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2283,(R Z5833 u124 124),Z2283,Z2283⟩,⟨Z3568,Z7834,Z3568,Z3568⟩⟩,⟨⟨Z621,(R (R Z5027 u107 107) u124 124),Z621,Z621⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5447 u48 48) u112 112),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u98 Z2596 98),Z6887,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3776⟩⟩,⟨⟨⟨Z162,(R (R Z4227 u48 48) u112 112),Z162,Z162⟩,⟨(R u65 Z845 65),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5608 u96 96) u107 107),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z7184,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1097 u21 21) u30 30),Z5263,(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u120 Z2072 120),Z5739,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3380,(R Z7528 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z522,Z4926,Z522,Z522⟩,⟨Z1373,(R (R Z5371 u90 90) u124 124),Z1373,Z1373⟩,⟨Z2321,(R (R Z5868 u124 124) u127 127),Z2321,Z2321⟩,Z3613⟩,⟨⟨Z652,(R (R Z5057 u84 84) u90 90),Z652,Z652⟩,⟨(R u65 Z1700 65),(R (R Z5488 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6918,Z2659,Z2659⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z710 7),(R (R Z5080 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1759 98),(R Z5530 u124 124),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2731,Z7028,Z2731,Z2731⟩⟩,⟨⟨Z271,Z4322,Z271,Z271⟩,⟨(R Z915 u90 90),(R (R Z5171 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1928,(R (R Z5645 u96 96) u124 124),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z7261,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4785 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5299,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R Z2162 u34 34),(R Z5777 u124 124),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3449,Z7701,Z3449,Z3449⟩⟩,⟨⟨Z574,(R Z4965 u127 127),Z574,Z574⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5397 u48 48) u90 90) u112 112),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2418,Z6782,Z2418,Z2418⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4094 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z748 71),(R (R Z5100 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u107 107),(R (R Z5559 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R Z7072 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4462 u96 96) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z968 u84 84),(R Z5196 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R (R Z5680 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7358 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4836 u96 96) u124 124),Z459,Z459⟩,⟨(R u120 Z1212 120),(R Z5330 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,(R (R Z5812 u107 107) u124 124),Z2242,Z2242⟩,⟨Z3527,(R Z7759 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z590,(R Z5010 u124 124),Z590,Z590⟩,⟨Z1560,Z5423,Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5122 u84 84) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u98 Z1845 98),(R Z5583 u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7152,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4623 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1058 85),(R (R Z5245 u96 96) u124 124),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u71 Z2022 71),Z5712,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,Z7479,Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R (R Z4887 u48 48) u112 112) u124 124),Z493,Z493⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5353 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R Z5839 u48 48) u112 112),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3574⟩,⟨⟨Z629,(R (R Z5036 u48 48) u112 112),Z629,Z629⟩,⟨Z1614,(R (R Z5457 u48 48) u112 112),Z1614,Z1614⟩,⟨(R u52 Z2619 52),Z6892,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3793⟩⟩,⟨⟨⟨Z166,(R Z4265 u90 90),Z166,Z166⟩,⟨(R u65 Z853 65),(R (R Z5148 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5616 u96 96) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4737,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u85 Z1103 85),(R (R Z5270 u48 48) u112 112),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u57 Z2086 57),(R Z5749 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3386,(R Z7590 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z541 u107 107),(R Z4935 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1377,(R Z5377 u90 90),Z1377,Z1377⟩,⟨Z2339,(R Z6363 u28 28),Z2339,Z2339⟩,Z3619⟩,⟨⟨Z663,(R Z5061 u84 84),Z663,Z663⟩,⟨(R u98 Z1739 98),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2663 u116 116),Z6932,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z719 7),(R (R Z5084 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1763 98),Z5538,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2744 u21 21),Z7042,(R Z2744 u21 21),(R Z2744 u21 21)⟩⟩,⟨⟨Z287,Z4374,Z287,Z287⟩,⟨Z926,(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),Z926,Z926⟩,⟨Z1940,(R (R Z5656 u48 48) u112 112),Z1940,Z1940⟩,⟨(R u57 Z3034 57),Z7283,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4798 u90 90) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5306 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R (R Z5789 u48 48) u107 107) u112 112),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3469,(R Z7734 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z578,(R Z4977 u124 124),Z578,Z578⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R (R (R Z5402 u48 48) u90 90) u112 112) u127 127),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6795,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4131 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z758,(R (R Z5106 u84 84) u107 107),Z758,Z758⟩,⟨(R Z1817 u107 107),(R Z5565 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,Z7078,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z310 7),Z4498,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u52 Z974 52),(R Z5202 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1993 7),(R (R Z5687 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3234 u64 64),Z7412,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z470,(R Z4847 u124 124),Z470,Z470⟩,⟨(R u57 Z1239 57),(R Z5336 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R (R Z5819 u48 48) u112 112),Z2250,Z2250⟩,⟨Z3545,Z7777,Z3545,Z3545⟩⟩,⟨⟨Z594,Z5015,Z594,Z594⟩,⟨Z1566,(R Z5429 u124 124),Z1566,Z1566⟩,⟨(R u121 Z2544 121),Z6866,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4195,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z811,(R Z5128 u84 84),Z811,Z811⟩,⟨Z1851,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1851,Z1851⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7164,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4653 u48 48) u112 112),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5253,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z2052 u48 48),(R (R Z5723 u107 107) u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩,⟨⟨Z509,(R Z4906 u84 84),Z509,Z509⟩,⟨Z1353,(R (R Z5361 u90 90) u124 124),Z1353,Z1353⟩,⟨Z2299,(R (R (R Z5845 u48 48) u112 112) u124 124),Z2299,Z2299⟩,Z3591⟩,⟨⟨Z637,(R (R (R Z5041 u48 48) u112 112) u127 127),Z637,Z637⟩,⟨Z1659,(R Z5471 u124 124),Z1659,Z1659⟩,⟨Z2630,Z6897,Z2630,Z2630⟩,Z3803⟩⟩,⟨⟨⟨Z189,(R Z4275 u90 90),Z189,Z189⟩,⟨Z869,(R Z5152 u84 84),Z869,Z869⟩,⟨Z1903,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1903,Z1903⟩,⟨(R u121 Z2962 121),Z7199,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4744 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5278 u48 48) u107 107) u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5757 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7594 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z546,(R (R (R Z4945 u48 48) u90 90) u112 112),Z546,Z546⟩,⟨Z1384,(R (R Z5382 u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),Z6713,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R Z677 u30 30),(R Z5065 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u98 Z1744 98),(R (R Z5508 u124 124) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u52 Z2669 52),(R Z6949 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z700 u110 110),(R (R Z5071 u84 84) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1752 98),Z5521,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2680 52),(R Z6992 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z887,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z887,Z887⟩,⟨(R Z1919 u69 69),(R (R Z5631 u96 96) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4754 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5288,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R Z5767 u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3427,Z7627,Z3427,Z3427⟩⟩,⟨⟨Z553,(R (R Z4951 u90 90) u127 127),Z553,Z553⟩,⟨Z1389,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1389,Z1389⟩,⟨(R u62 Z2365 62),Z6737,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z733 71),(R Z5091 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,Z5547,Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),Z7050,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z292,Z4402,Z292,Z292⟩,⟨Z942,(R (R Z5185 u84 84) u124 124),Z942,Z942⟩,⟨Z1954,Z5666,Z1954,Z1954⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7300,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4813 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1187,(R Z5315 u90 90),Z1187,Z1187⟩,⟨Z2204,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2204,Z2204⟩,⟨Z3489,(R Z7740 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z583,(R (R Z4989 u96 96) u124 124),Z583,Z583⟩,⟨(R u85 Z1487 85),(R (R Z5410 u90 90) u124 124),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6811,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4147 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z780 u48 48),(R (R Z5113 u84 84) u124 124),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u52 Z1826 52),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u120 Z2852 120),(R Z7097 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4527 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u52 Z983 52),Z5216,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2010 71),Z5694,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7450 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,(R (R (R Z4869 u48 48) u107 107) u112 112),Z484,Z484⟩,⟨(R u121 Z1276 121),(R (R Z5342 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z5827 u127 127),Z2258,Z2258⟩,⟨Z3563,Z7824,Z3563,Z3563⟩⟩,⟨⟨Z599,(R (R (R Z5022 u48 48) u107 107) u112 112),Z599,Z599⟩,⟨Z1591,(R (R Z5441 u96 96) u124 124),Z1591,Z1591⟩,⟨(R u52 Z2564 52),Z6884,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3756⟩⟩,⟨⟨⟨Z158,Z4215,Z158,Z158⟩,⟨(R u1 Z827 1),(R (R Z5137 u84 84) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1862,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1862,Z1862⟩,⟨(R u57 Z2941 57),(R Z7178 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4666 u48 48) u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,Z5260,Z1076,Z1076⟩,⟨(R u120 Z2059 120),(R (R Z5734 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z518,(R (R Z4919 u84 84) u124 124),Z518,Z518⟩,⟨Z1369,(R (R (R Z5366 u48 48) u90 90) u112 112),Z1369,Z1369⟩,⟨Z2316,(R Z5855 u124 124),Z2316,Z2316⟩,Z3606⟩,⟨⟨(R Z647 u69 69),(R Z5052 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5481 u48 48) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2656,Z6908,Z2656,Z2656⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z5077 u84 84) u90 90),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1756 98),Z5526,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R u52 Z2689 52) u56 56),Z7019,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨Z268,(R (R Z4306 u90 90) u124 124),Z268,Z268⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1923 u69 69),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z3020 57),Z7258,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4767 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5294 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,(R (R (R Z5772 u48 48) u112 112) u124 124),Z2159,Z2159⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z561,(R (R Z4959 u48 48) u112 112),Z561,Z561⟩,⟨Z1393,(R Z5392 u90 90),Z1393,Z1393⟩,⟨Z2413,Z6757,Z2413,Z2413⟩,Z3675⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z742 71),(R Z5096 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R Z5553 u107 107),Z1794,Z1794⟩,⟨(R u62 Z2789 62),Z7064,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4422 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z964 u84 84),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R Z5672 u107 107),Z1977,Z1977⟩,⟨(R u62 Z3182 62),(R Z7310 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z452,(R Z4828 u96 96),Z452,Z452⟩,⟨(R Z1205 u56 56),(R (R Z5325 u90 90) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2212,(R Z5803 u107 107),Z2212,Z2212⟩,⟨Z3503,(R Z7753 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z587,(R Z5000 u124 124),Z587,Z587⟩,⟨Z1557,(R (R (R Z5417 u90 90) u124 124) u127 127),Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z6841 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3725⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z795,(R (R Z5119 u84 84) u96 96),Z795,Z795⟩,⟨Z1836,(R Z5579 u124 124),Z1836,Z1836⟩,⟨(R u120 Z2858 120),(R Z7132 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1053 85),(R Z5235 u96 96),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u71 Z2018 71),(R (R Z5707 u124 124) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,Z7473,Z3328,Z3328⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4876 u48 48) u112 112),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1282 u90 90),(R (R Z5348 u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z5834 u127 127),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3569,Z7837,Z3569,Z3569⟩⟩,⟨⟨Z625,(R (R Z5029 u48 48) u112 112),Z625,Z625⟩,⟨(R (R Z1603 u96 96) u127 127),Z5448,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6888,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3778⟩⟩,⟨⟨⟨Z163,Z4231,Z163,Z163⟩,⟨(R u65 Z847 65),(R Z5142 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z7191,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4691 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1098 u21 21) u30 30),Z5264,(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u120 Z2075 120),(R Z5741 u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3382,Z7548,Z3382,Z3382⟩⟩,⟨⟨Z525,Z4927,Z525,Z525⟩,⟨Z1374,(R (R Z5372 u90 90) u127 127),Z1374,Z1374⟩,⟨Z2332,(R (R Z5871 u124 124) u127 127),Z2332,Z2332⟩,Z3614⟩,⟨⟨Z653,(R Z5058 u84 84),Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5489 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2660 u116 116),Z6925,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z713 7),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1760 98),(R Z5531 u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2740,Z7031,Z2740,Z2740⟩⟩,⟨⟨Z272,Z4327,Z272,Z272⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1933,(R (R Z5646 u96 96) u127 127),Z1933,Z1933⟩,⟨(R u57 Z3030 57),Z7262,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4792 u48 48) u90 90) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5301 u124 124),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u98 Z2164 98),(R Z5778 u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨Z575,(R Z4966 u96 96),Z575,Z575⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z5398 u48 48) u90 90) u112 112),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2420,(R Z6783 u28 28),Z2420,Z2420⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z749 71),(R (R Z5101 u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z5560,Z1814,Z1814⟩,⟨Z2836,Z7075,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),Z4474,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R Z5197 u90 90),Z969,Z969⟩,⟨(R u7 Z1987 7),Z5681,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3231,(R Z7359 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z461,(R (R Z4837 u96 96) u127 127),Z461,Z461⟩,⟨(R u120 Z1224 120),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,(R (R (R Z5816 u107 107) u124 124) u127 127),Z2244,Z2244⟩,⟨Z3528,(R Z7763 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z591,(R Z5012 u107 107),Z591,Z591⟩,⟨Z1562,(R (R Z5424 u48 48) u112 112),Z1562,Z1562⟩,⟨(R u121 Z2538 121),Z6852,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4186 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1846 98),(R (R Z5586 u124 124) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7153,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4627,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 Z1060 85),(R (R Z5246 u96 96) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u71 Z2023 71),Z5713,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z7480,Z3341,Z3341⟩⟩,⟨⟨Z499,(R (R (R Z4888 u48 48) u112 112) u127 127),Z499,Z499⟩,⟨(R Z1312 u28 28),(R Z5355 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R Z5841 u48 48) u112 112) u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3575⟩,⟨⟨Z631,(R (R Z5037 u48 48) u112 112),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5458,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2620 52),Z6894,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3794⟩⟩,⟨⟨⟨Z182,(R Z4266 u90 90),Z182,Z182⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z5149 u84 84),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1899,(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),Z1899,Z1899⟩,⟨(R u121 Z2956 121),Z7196,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4740,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u85 Z1105 85),Z5271,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u57 Z2089 57),(R (R Z5752 u124 124) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3388,(R Z7591 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z543 u107 107),(R Z4936 u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1378,(R Z5378 u90 90),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6409 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z665,(R Z5062 u84 84),Z665,Z665⟩,⟨(R u98 Z1740 98),Z5495,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2664 u116 116),Z6939,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z720 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1764 98),(R Z5540 u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2745 u21 21),(R Z7043 u28 28),(R Z2745 u21 21),(R Z2745 u21 21)⟩⟩,⟨⟨Z288,Z4379,Z288,Z288⟩,⟨Z935,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z935,Z935⟩,⟨(R Z1945 u34 34),Z5657,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z3059 121),Z7284,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4799,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5308 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z5790 u107 107),Z2194,Z2194⟩,⟨Z3470,(R Z7735 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z579,(R Z4978 u127 127),Z579,Z579⟩,⟨(R Z1470 u30 30),(R Z5403 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6796 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z761,(R Z5107 u84 84),Z761,Z761⟩,⟨Z1818,(R (R Z5566 u48 48) u112 112),Z1818,Z1818⟩,⟨(R Z2846 u56 56),Z7081,(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4506 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z976,(R Z5204 u90 90),Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R Z5688 u48 48) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3235 u64 64),(R Z7413 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z473,(R (R Z4852 u48 48) u112 112),Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R Z5338 u90 90) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,(R (R (R Z5821 u48 48) u112 112) u124 124),Z2251,Z2251⟩,⟨Z3546,Z7787,Z3546,Z3546⟩⟩,⟨⟨Z595,Z5016,Z595,Z595⟩,⟨Z1571,(R Z5431 u96 96),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5129 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1853,(R Z5592 u96 96),Z1853,Z1853⟩,⟨(R u57 Z2937 57),Z7166,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z334,(R (R Z4655 u48 48) u112 112),Z334,Z334⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5254,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z2053 u56 56),(R (R Z5725 u48 48) u112 112),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z512,(R (R Z4908 u84 84) u96 96),Z512,Z512⟩,⟨Z1358,(R (R Z5362 u90 90) u127 127),Z1358,Z1358⟩,⟨Z2300,(R (R (R Z5846 u48 48) u112 112) u127 127),Z2300,Z2300⟩,Z3593⟩,⟨⟨Z638,Z5043,Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z5472 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,Z3805⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4283 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z875,(R Z5153 u84 84),Z875,Z875⟩,⟨Z1905,(R Z5626 u96 96),Z1905,Z1905⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4746,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R (R Z5283 u107 107) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5759 u107 107) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7596 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z4946 u90 90),Z547,Z547⟩,⟨Z1385,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z1385,Z1385⟩,⟨(R Z2347 u125 125),Z6718,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨Z679,(R (R (R Z5066 u48 48) u84 84) u112 112),Z679,Z679⟩,⟨(R u98 Z1746 98),(R Z5509 u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u52 Z2670 52),Z6960,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z5073 u84 84) u90 90),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1753 98),Z5522,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2681 52),(R Z6997 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,(R (R Z5159 u84 84) u107 107),Z897,Z897⟩,⟨(R Z1920 u69 69),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z386,(R Z4756 u84 84),Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5291 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,(R (R Z5768 u48 48) u112 112),Z2136,Z2136⟩,⟨Z3428,Z7631,Z3428,Z3428⟩⟩,⟨⟨Z555,Z4952,Z555,Z555⟩,⟨Z1390,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1390,Z1390⟩,⟨(R u62 Z2367 62),(R Z6738 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z736 71),(R Z5092 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,(R Z5549 u124 124),Z1789,Z1789⟩,⟨(R u62 Z2777 62),Z7054,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,Z4407,Z293,Z293⟩,⟨Z943,(R (R Z5186 u84 84) u127 127),Z943,Z943⟩,⟨(R u98 Z1957 98),Z5667,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7302,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z436,Z4816,Z436,Z436⟩,⟨Z1193,(R Z5317 u90 90),Z1193,Z1193⟩,⟨Z2207,(R (R (R Z5798 u48 48) u107 107) u112 112),Z2207,Z2207⟩,⟨Z3495,(R Z7749 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z584,(R (R Z4990 u96 96) u127 127),Z584,Z584⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5411 u90 90) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2507,Z6817,Z2507,Z2507⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4151 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z782 u48 48),(R (R Z5114 u84 84) u127 127),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1827,Z5573,Z1827,Z1827⟩,⟨(R u120 Z2854 120),Z7106,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u52 Z986 52),(R (R Z5228 u48 48) u112 112),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2012 71),(R Z5696 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,Z7457,Z3322,Z3322⟩⟩,⟨⟨(R Z487 u90 90),(R Z4870 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z5828,Z2262,Z2262⟩,⟨Z3564,Z7827,Z3564,Z3564⟩⟩,⟨⟨Z609,(R Z5023 u107 107),Z609,Z609⟩,⟨(R Z1600 u96 96),Z5443,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u52 Z2573 52),Z6885,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3757⟩⟩,⟨⟨⟨Z159,Z4223,Z159,Z159⟩,⟨(R u65 Z840 65),(R Z5138 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1869 u116 116),(R Z5604 u96 96),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2943 57),Z7179,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4667 u48 48) u112 112) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R (R Z5261 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u120 Z2062 120),(R (R (R Z5736 u48 48) u112 112) u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3375,(R Z7525 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z519,(R (R Z4920 u84 84) u127 127),Z519,Z519⟩,⟨Z1370,(R Z5367 u90 90),Z1370,Z1370⟩,⟨Z2318,(R Z5858 u124 124),Z2318,Z2318⟩,Z3609⟩,⟨⟨(R Z649 u69 69),(R Z5053 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5482,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2657,Z6912,Z2657,Z2657⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z705,(R (R Z5078 u84 84) u90 90),Z705,Z705⟩,⟨(R u98 Z1757 98),Z5527,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2719,Z7021,Z2719,Z2719⟩⟩,⟨⟨Z269,(R (R Z4311 u90 90) u127 127),Z269,Z269⟩,⟨(R Z913 u84 84),(R Z5166 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z7259,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4770,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u34 34),(R (R (R Z5773 u48 48) u112 112) u127 127),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3445,(R Z7693 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z564,Z4960,Z564,Z564⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5393 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2415,Z6760,Z2415,Z2415⟩,Z3677⟩⟩,⟨⟨⟨Z35,Z4067,Z35,Z35⟩,⟨(R u71 Z745 71),(R Z5097 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,(R (R Z5557 u107 107) u124 124),Z1797,Z1797⟩,⟨(R u62 Z2790 62),Z7067,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z966 u84 84),(R Z5193 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3189 62),(R Z7322 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z453,(R (R Z4829 u96 96) u107 107),Z453,Z453⟩,⟨(R Z1206 u56 56),(R (R Z5327 u90 90) u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2213,(R (R Z5806 u107 107) u127 127),Z2213,Z2213⟩,⟨Z3505,(R Z7755 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z588,(R (R Z5005 u48 48) u112 112),Z588,Z588⟩,⟨Z1558,(R Z5418 u96 96),Z1558,Z1558⟩,⟨(R u57 Z2524 57),(R Z6843 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3727⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4163 u48 48) u84 84) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z805 u96 96),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u52 Z1837 52),(R Z5580 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2863,(R Z7133 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4619 u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u85 Z1054 85),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u71 Z2019 71),(R (R Z5710 u48 48) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z7474,Z3333,Z3333⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4883 u48 48) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1296,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1296,Z1296⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R Z5837 u124 124) u127 127),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3570,Z7843,Z3570,Z3570⟩⟩,⟨⟨Z626,Z5030,Z626,Z626⟩,⟨(R (R Z1604 u96 96) u127 127),Z5450,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨Z164,(R Z4255 u90 90),Z164,Z164⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z5144 u84 84),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1894,(R Z5611 u96 96),Z1894,Z1894⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4706 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5266 u124 124),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R Z2078 u112 112),(R Z5742 u127 127),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z531,(R (R Z4930 u48 48) u112 112),Z531,Z531⟩,⟨Z1375,(R (R (R Z5375 u48 48) u90 90) u112 112),Z1375,Z1375⟩,⟨Z2334,Z6029,Z2334,Z2334⟩,Z3615⟩,⟨⟨Z654,(R Z5059 u84 84),Z654,Z654⟩,⟨(R u65 Z1703 65),(R (R Z5490 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),Z6927,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z714 7),(R (R Z5082 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1761 98),(R (R Z5535 u48 48) u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2741 u21 21),Z7037,(R Z2741 u21 21),(R Z2741 u21 21)⟩⟩,⟨⟨Z285,(R (R Z4343 u48 48) u112 112),Z285,Z285⟩,⟨Z917,(R (R (R Z5173 u48 48) u84 84) u112 112),Z917,Z917⟩,⟨Z1934,(R (R Z5648 u96 96) u124 124),Z1934,Z1934⟩,⟨(R u57 Z3031 57),Z7275,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4794 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5302 u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u98 Z2171 98),(R Z5785 u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3454,Z7723,Z3454,Z3454⟩⟩,⟨⟨Z576,Z4969,Z576,Z576⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5399 u48 48) u90 90) u112 112),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2423 u48 48),Z6789,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4126 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z751 71),(R (R Z5102 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u107 107),Z5561,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,Z7076,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4486 u48 48) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z971,(R (R Z5199 u90 90) u107 107),Z971,Z971⟩,⟨(R u7 Z1990 7),Z5683,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3232 u64 64),Z7392,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z462,Z4841,Z462,Z462⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5334 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2245,(R (R Z5817 u48 48) u112 112),Z2245,Z2245⟩,⟨Z3531,(R Z7765 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z592,Z5013,Z592,Z592⟩,⟨Z1563,Z5425,Z1563,Z1563⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4187 u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u98 Z1848 98),(R Z5588 u96 96),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2914 120),Z7157,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4650 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1064 85),Z5247,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z2024,(R Z5715 u124 124),Z2024,Z2024⟩,⟨Z3351,Z7483,Z3351,Z3351⟩⟩,⟨⟨Z500,(R Z4904 u84 84),Z500,Z500⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5356 u48 48) u90 90) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,(R (R (R Z5842 u48 48) u112 112) u127 127),Z2295,Z2295⟩,Z3579⟩,⟨⟨Z632,(R (R Z5038 u48 48) u112 112),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5466 u48 48) u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),Z6895,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3795⟩⟩,⟨⟨⟨Z185,(R Z4267 u90 90),Z185,Z185⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1900,(R (R Z5619 u96 96) u107 107),Z1900,Z1900⟩,⟨(R u121 Z2957 121),Z7197,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4742 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u85 Z1108 85),Z5273,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u57 Z2095 57),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3390,(R Z7592 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z544 u107 107),(R Z4940 u90 90),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1379,(R (R Z5380 u90 90) u124 124),Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6411 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3642⟩,⟨⟨Z667,(R Z5063 u84 84),Z667,Z667⟩,⟨(R u98 Z1741 98),(R Z5498 u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2665,Z6941,Z2665,Z2665⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z722 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5541 u127 127),Z1765,Z1765⟩,⟨(R u85 Z2758 85),Z7044,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z289,Z4383,Z289,Z289⟩,⟨Z938,(R Z5178 u84 84),Z938,Z938⟩,⟨(R Z1949 u34 34),Z5659,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7287,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4800 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5309 u127 127),Z1182,Z1182⟩,⟨Z2196,(R Z5791 u107 107),Z2196,Z2196⟩,⟨Z3471,(R Z7736 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z580,(R Z4980 u96 96),Z580,Z580⟩,⟨(R (R Z1471 u21 21) u30 30),(R Z5404 u90 90),(R (R Z1471 u21 21) u30 30),(R (R Z1471 u21 21) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6805,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4135 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z770,(R (R (R Z5108 u48 48) u84 84) u112 112),Z770,Z770⟩,⟨Z1823,(R (R Z5567 u48 48) u112 112),Z1823,Z1823⟩,⟨(R Z2848 u56 56),Z7086,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4510 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u52 Z977 52),(R (R Z5206 u90 90) u124 124),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1996 7),(R (R Z5689 u48 48) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨Z477,(R (R Z4861 u48 48) u112 112),Z477,Z477⟩,⟨(R u57 Z1248 57),(R (R Z5339 u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R (R (R Z5822 u48 48) u112 112) u127 127),Z2252,Z2252⟩,⟨Z3547,Z7791,Z3547,Z3547⟩⟩,⟨⟨Z596,Z5017,Z596,Z596⟩,⟨Z1574,(R (R Z5434 u96 96) u107 107),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6874,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z819 1),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1855 98),(R (R Z5596 u96 96) u124 124),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z2938 57),Z7167,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4658 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5256 u124 124),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5728,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3357,Z7500,Z3357,Z3357⟩⟩,⟨⟨Z514,(R (R (R Z4914 u48 48) u84 84) u112 112),Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5363 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2304,(R (R (R Z5848 u48 48) u112 112) u124 124),Z2304,Z2304⟩,Z3594⟩,⟨⟨Z641,(R Z5045 u124 124),Z641,Z641⟩,⟨(R u1 Z1675 1),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,Z6900,Z2651,Z2651⟩,Z3806⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4285 u48 48) u90 90) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z877,(R (R Z5155 u84 84) u124 124),Z877,Z877⟩,⟨Z1908,(R Z5627 u96 96),Z1908,Z1908⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7242,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4747,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R (R Z5285 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R (R Z5761 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,Z7601,Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4947 u90 90),Z548,Z548⟩,⟨Z1386,(R (R Z5384 u90 90) u107 107),Z1386,Z1386⟩,⟨(R u62 Z2354 62),Z6720,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3649⟩,⟨⟨Z680,(R Z5067 u84 84),Z680,Z680⟩,⟨(R u98 Z1749 98),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u52 Z2674 52),(R Z6961 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39239 ok39239)
