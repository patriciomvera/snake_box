import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s39510 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7453205256490795139080) (lf 90117)) (node (lf 4228112407) (lf 9329115208) (lf 101165807894560) (lf 4228112407)) (node (lf 35738356244511) (lf 128650914381852) (lf 35738356244511) (lf 35738356244511)) (node (lf 14698569931) (lf 918839882200711232) (lf 14698569931) (lf 14698569931))) (node (node (lf 9731907717) (lf 116557561364487) (lf 6051225687487578062860) (lf 9731907717)) (node (lf 11611185285) (lf 83566776254488) (lf 104465953390654) (lf 11611185285)) (node (lf 112163408068740) (lf 963864884968865836) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076604459) (lf 1008926169741606984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 9328951324) (lf 7010483405318030360596) (lf 11879456909)) (node (lf 97318390243469) (lf 83569595187224) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 918833288083767348) (lf 5436448781) (lf 5436448781)) (node (lf 2007261) (lf 1008926170144309338) (lf 2007261) (lf 2007261))) (node (node (lf 118209782161559) (lf 981884783653765174) (lf 7305703369191469744150) (lf 118209782161559)) (node (lf 169328347856916) (lf 100062403674140) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430134467) (lf 8634040096878999814198) (lf 14430134467) (lf 14430134467)) (node (lf 3293473) (lf 1103490772168654896) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597573) (lf 3490135) (lf 6494019600652427411464) (lf 1597573)) (node (lf 35736342732817) (lf 116554944118795) (lf 765702102512386084) (lf 35736342732817)) (node (lf 35738356162593) (lf 7527091331768779194412) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101255839) (lf 918839885153534016) (lf 15101255839) (lf 15101255839))) (node (node (lf 80999653353768227677749252) (lf 83566776221707) (lf 720652912099065868) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 7527046284777389129752) (lf 936853182003937342) (lf 11208532105)) (node (lf 113263053914246) (lf 1053936878858616876) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 8265096220299510841420) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 918828891312324652) (lf 8781397857995132813332) (lf 10403094675)) (node (lf 4228243495) (lf 963853891194765336) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989720716) (lf 981883682867068980) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3350935) (lf 1103458883646619656) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233365) (lf 116557292929082) (lf 6272613645666841002010) (lf 48930482233365)) (node (lf 34638307680279) (lf 954868679756480540) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098995421161226388) (lf 918839882200645690) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326251) (lf 134704133767248) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7674728314962298044424) (lf 1409392645)) (node (lf 123708011454609) (lf 117656804851798) (lf 891813892429758502) (lf 123708011454609)) (node (lf 869299194305118368) (lf 94566053527596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101304993) (lf 8634058116775067467840) (lf 15101304993) (lf 15101304993))) (node (node (lf 385055) (lf 83571944226840) (lf 909828289194442764) (lf 385055)) (node (lf 828759099600830600) (lf 810731502521712664) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101460473106039078920) (lf 981883680853540916) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974899) (lf 112158239932492) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 819754091852234763) (lf 101165002588180) (lf 46732801187861)) (node (lf 1369121227842879504) (lf 819749693805658140) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695943) (lf 100062269489206) (lf 1695943) (lf 1695943)) (node (lf 3326221) (lf 1103469879031496716) (lf 3326221) (lf 3326221))) (node (node (lf 828750302635278484) (lf 9060679738) (lf 7010528444612839030810) (lf 828750302635278484)) (node (lf 105015642742935) (lf 954875276826345500) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108003719927611542) (lf 8053653562) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3391803) (lf 5903624711100845686792) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3408249) (lf 828743704692031500) (lf 1105927)) (node (lf 11476983971) (lf 9060532324) (lf 882806693443436586) (lf 11476983971)) (node (lf 15235375299) (lf 94566053642284) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 112156897542216) (lf 6778560549) (lf 6778560549))) (node (node (lf 1695903) (lf 105562444922908) (lf 7305586274501646270484) (lf 1695903)) (node (lf 1417261) (lf 981868287690752024) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 918833285130944564) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 1053958868151615572) (lf 2007253) (lf 2007253))) (node (node (lf 7822230218758660702340) (lf 1008905281637974068) (lf 693636811892932630) (lf 7822230218758660702340)) (node (lf 12953460881) (lf 954862082686615580) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 1053942375476953142) (lf 14027432081) (lf 14027432081)) (node (lf 3293463) (lf 1103475377931894816) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 112159246352456) (lf 828752502127362080) (lf 981871590588432522)) (node (lf 106115288703129) (lf 1053959967663112220) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426865689) (lf 1008923970718318650) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260741) (lf 7674521149379438624776) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 6493992579054663139336) (lf 155655)) (node (lf 1319071) (lf 112157031759883) (lf 7453376406470775062560) (lf 1319071)) (node (lf 34638576148511) (lf 810742495758942252) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305051) (lf 1008911876090298432) (lf 15101305051) (lf 15101305051))) (node (node (lf 1138699) (lf 83571943637016) (lf 7010456379322219577356) (lf 1138699)) (node (lf 1368103) (lf 963853888912588824) (lf 107764488273988) (lf 1368103)) (node (lf 1630279) (lf 981879283478380588) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 119854821228616) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 9060679708) (lf 720657310145576980) (lf 14026940553)) (node (lf 792728653582860428) (lf 8633995044390051610648) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 954862083760619572) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023663) (lf 119854821310554) (lf 2023663) (lf 2023663))) (node (node (lf 7895918115861830975622) (lf 100062403674123) (lf 936849887629803542) (lf 7895918115861830975622)) (node (lf 103915996995733) (lf 4832313372) (lf 103915996995733) (lf 103915996995733)) (node (lf 8043744303020015894674) (lf 8634058111277509328950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3309861) (lf 134703463465030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3391835) (lf 7231916385199915925512) (lf 1204363)) (node (lf 53330676293649) (lf 1053958870366240852) (lf 792723700276658212) (lf 53330676293649)) (node (lf 175926222913568) (lf 819749696892747820) (lf 175926222913568) (lf 175926222913568)) (node (lf 1794255) (lf 954868680830386240) (lf 1794255) (lf 1794255))) (node (node (lf 95117487743109) (lf 83572212432920) (lf 7305658327697637818380) (lf 95117487743109)) (node (lf 1450151) (lf 8264916047727113371672) (lf 936856480538820676) (lf 1450151)) (node (lf 44535120453701) (lf 7527091336166825705524) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 963882477154910284) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 1008900883859898412) (lf 7231889370199221420052) (lf 12013723795)) (node (lf 11879702695) (lf 981868289704280088) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1008905280631341108) (lf 7449747535) (lf 7449747535)) (node (lf 3383707) (lf 1103469878763061256) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454856) (lf 117653516009483) (lf 7231844337501482516506) (lf 10330573015638421454856)) (node (lf 11437512784544503578646) (lf 105559961894940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106587207) (lf 105559827677242) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260721) (lf 5682227753418909384712) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 7674737322161552801800) (lf 4630683653)) (node (lf 1008911880453079184) (lf 119853613269003) (lf 1071957877524906022) (lf 1008911880453079184)) (node (lf 1597507) (lf 7896071249239915102252) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8634085138372831739968) (lf 1859683) (lf 1859683))) (node (node (lf 1187979) (lf 83571944390680) (lf 855760900920426508) (lf 1187979)) (node (lf 58827831877675) (lf 7084369463003828371480) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1053941275965210676) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 963886875201421396) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83418980840616371656237074) (lf 98965375107124) (lf 882786896731209748) (lf 83418980840616371656237074)) (node (lf 12953460911) (lf 918828887084204060) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412361) (lf 7527136373262611120182) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260687) (lf 1103464382010146836) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 954868683447631936) (lf 792718202718519322) (lf 1269787)) (node (lf 9076653869361651925158) (lf 112156897542172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 1008918473160097850) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244351) (lf 7305577260705321746440) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3506553) (lf 7453151215494289850380) (lf 581639)) (node (lf 15235113123) (lf 9060679780) (lf 882806693846089776) (lf 15235113123)) (node (lf 46734412161093) (lf 8265060173910305767468) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 963886874261880904) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1140957193) (lf 116553869918215) (lf 6051225691885624573972) (lf 1140957193)) (node (lf 24741897609229) (lf 83570937249816) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1008905279020531764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147479) (lf 981902373356781654) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650343447) (lf 1053941277911760948) (lf 6272631657866327261206) (lf 30238650343447)) (node (lf 3557187619) (lf 98962757812252) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 918834386253217846) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 134700912541728) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 116557561364552) (lf 828753601639006240) (lf 18143888187405)) (node (lf 34638576050203) (lf 119853613269020) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 119853479051322) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 6125012661583527231496) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3342673) (lf 7674584199774221926408) (lf 286739)) (node (lf 12819095703) (lf 963886877550231636) (lf 1071944679627096096) (lf 12819095703)) (node (lf 106115691372703) (lf 8043591158634331406380) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 105561169920064) (lf 15101305037) (lf 15101305037))) (node (node (lf 614411) (lf 810731499300257799) (lf 693631314334793740) (lf 614411)) (node (lf 10847144907794593103878) (lf 83569729044504) (lf 1071965575314260038) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 1008900881376870444) (lf 56630151028807) (lf 56630151028807)) (node (lf 129207784521898) (lf 123153356161096) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7674638256168252833928) (lf 810742494416699403) (lf 828752501322055700) (lf 7674638256168252833928)) (node (lf 1433647) (lf 8265096191712208519192) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 8265105214304626065460) (lf 121510062301381) (lf 121510062301381)) (node (lf 16510730430) (lf 1053965465221365856) (lf 16510730430) (lf 16510730430))) (node (node (lf 1253401) (lf 100064887242806) (lf 7305793441184017317910) (lf 1253401)) (node (lf 103915996881045) (lf 119852807700508) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531272257522515988) (lf 8634085132875273601078) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260711) (lf 1103490773510832196) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3318163) (lf 882806691161735176) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 981902375571374166) (lf 891802892078989348) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 94562832302124) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008926177661403294) (lf 8043744292016778559552) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 774698310208405636) (lf 954846693215076376) (lf 828755799320117260) (lf 774698310208405636)) (node (lf 11879620745) (lf 810731499703140376) (lf 1071965570348023878) (lf 11879620745)) (node (lf 44535120453641) (lf 8264961099116549947444) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 8634058123372137234508) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 94564845453323) (lf 7231916391796985692180) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 1008889887468552216) (lf 12819226795) (lf 12819226795)) (node (lf 12322920481182758551622) (lf 1053941275965571124) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 3260681) (lf 1103489669972656136) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 123154631229498) (lf 6493992588950267789338) (lf 101715094462613)) (node (lf 101717107957911) (lf 116553870278684) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104419557713788950) (lf 112155286896698) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3424565) (lf 6493884492663606050824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1071931485487562760) (lf 13221568645)) (node (lf 2617548835) (lf 119856096542810) (lf 7674737338654227218470) (lf 2617548835)) (node (lf 13356277955) (lf 864785694508711980) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 105561170149440) (lf 6913024035) (lf 6913024035))) (node (node (lf 1695889) (lf 94567328481308) (lf 891789697939456012) (lf 1695889)) (node (lf 129204361732267) (lf 819738701776470040) (lf 129204361732267) (lf 129204361732267)) (node (lf 99739700883462732043010058) (lf 7822284277342989189172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 981901273710936148) (lf 2007219) (lf 2007219))) (node (node (lf 117110136283283) (lf 98965106786356) (lf 909808494495481876) (lf 117110136283283)) (node (lf 11879686289) (lf 94564711235612) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 864791190724673590) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195157) (lf 1103490770289606676) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 1008911878976176192) (lf 909828290133966874) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 981901273039798300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 112158239719482) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408193) (lf 5682272789415183171592) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3416479) (lf 5682272791614206427148) (lf 1630343)) (node (lf 55528894341157) (lf 128652189450342) (lf 7305766433879904206896) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219110) (lf 1053958868151468104) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731785) (lf 117656804573212) (lf 7010456383720266088468) (lf 2214731785)) (node (lf 3288702989) (lf 864774698184474648) (lf 3288702989) (lf 3288702989)) (node (lf 1679437) (lf 98964100153396) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 8634085150467459645526) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 98965375615028) (lf 7305649325995941199894) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 100059450884124) (lf 12148170915) (lf 12148170915)) (node (lf 5839151123) (lf 7896161326730020814902) (lf 5839151123) (lf 5839151123)) (node (lf 3391773) (lf 134701180977188) (lf 3391773) (lf 3391773))) (node (node (lf 1279038238836817932) (lf 123154362794056) (lf 828759099197227040) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 123152148201500) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 1053965465221333050) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 7010456377123196321800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 7231871349203642138632) (lf 1106053)) (node (lf 35736342749213) (lf 1008922871206674439) (lf 7305658340891777351716) (lf 35736342749213)) (node (lf 12819292335) (lf 8633886968994110799916) (lf 12819292335) (lf 12819292335)) (node (lf 15101288655) (lf 8265060184905422045248) (lf 15101288655) (lf 15101288655))) (node (node (lf 1663115) (lf 819738704125280280) (lf 7010483400919983849484) (lf 1663115)) (node (lf 12282355879) (lf 6715389545532692463640) (lf 130854232637528) (lf 12282355879)) (node (lf 98531217821732469624815622) (lf 1053936877919043628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876589) (lf 8053899336) (lf 876589) (lf 876589))) (node (node (lf 5570207763) (lf 94567328596012) (lf 6494001592850987663380) (lf 5570207763)) (node (lf 7449485359) (lf 8043744270026546003992) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769924) (lf 8265123228703135580212) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3227907) (lf 128649974825060) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768329) (lf 9060286522) (lf 936831191771381782) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 128649974464540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 100063612010550) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195179) (lf 1103512763743715396) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3473761) (lf 101164197281800) (lf 872488965)) (node (lf 123708011454623) (lf 117654455762955) (lf 7305703377987562766374) (lf 123708011454623)) (node (lf 106115557171361) (lf 981879282807029804) (lf 106115557171361) (lf 106115557171361)) (node (lf 193520556769312) (lf 963875881427320896) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 918828891447050372) (lf 1008889885857349639) (lf 792710506137124876) (lf 918828891447050372)) (node (lf 1351817) (lf 7822230218754297856024) (lf 1351817) (lf 1351817)) (node (lf 48933166948361) (lf 864790088797077556) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040730801) (lf 8634085144969901506636) (lf 16040730801) (lf 16040730801))) (node (node (lf 29139004497941) (lf 94567060668460) (lf 855785094202769428) (lf 29139004497941)) (node (lf 16040583343) (lf 1053925882802782232) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 100060390441014) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 134699301928968) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 6845579275) (lf 828753601236353050) (lf 88520954912905)) (node (lf 135802102669479) (lf 6711476252) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 123151745351738) (lf 14430134423) (lf 14430134423)) (node (lf 3408183) (lf 7453115184498247565320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 6051198665889813790732) (lf 11074183301)) (node (lf 11208532131) (lf 1053965467436007520) (lf 936839987864404006) (lf 11208532131)) (node (lf 13624729795) (lf 981879282807144492) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 954875276826345544) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302663) (lf 100064618266652) (lf 6124994653782087483412) (lf 1302663)) (node (lf 8633859947400709554314) (lf 83567716024344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410416455883) (lf 864790091213045812) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 1008922872817385556) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 954862082686615563) (lf 6272586621870053474326) (lf 117110136283269)) (node (lf 11879686289) (lf 98959939239964) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 963870381587365942) (lf 14027448525) (lf 14027448525)) (node (lf 3162391) (lf 1103490770423824406) (lf 3162391) (lf 3162391))) (node (node (lf 86871821664394) (lf 1053947875249963072) (lf 7453376403172240179226) (lf 86871821664394)) (node (lf 12953526455) (lf 116556286296092) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 116554944118842) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 828744803935240200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 100064618266635) (lf 828744804203675660) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 128650914381835) (lf 7674737344151785357360) (lf 11611185315)) (node (lf 117111747289283) (lf 954857685848326188) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960491) (lf 117654455763016) (lf 7449960491) (lf 7449960491))) (node (node (lf 5436088337) (lf 123154631229468) (lf 6051252713483388846100) (lf 5436088337)) (node (lf 97318390292621) (lf 954846689523990552) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996997) (lf 8265060178308352278580) (lf 5167996997) (lf 5167996997)) (node (lf 206716307161176) (lf 117655798054998) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615582834835) (lf 100064618414134) (lf 747680007421476886) (lf 100615582834835)) (node (lf 819754100241744018) (lf 954863182198259740) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14698586323) (lf 954863184614424630) (lf 14698586323) (lf 14698586323)) (node (lf 3178785) (lf 134701315194918) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 9328951368) (lf 882806692772347936) (lf 2214846487)) (node (lf 105565801316524) (lf 128649974808604) (lf 105565801316524) (lf 105565801316524)) (node (lf 190221619118106) (lf 8053882938) (lf 190221619118106) (lf 190221619118106)) (node (lf 3490121) (lf 693629115311538184) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7674566185375712411656) (lf 155653)) (node (lf 10805829787) (lf 954875280517398604) (lf 7305793446681575456800) (lf 10805829787)) (node (lf 35738356211759) (lf 6715425585324827770924) (lf 35738356211759) (lf 35738356211759)) (node (lf 14698569883) (lf 954868679756546112) (lf 14698569883) (lf 14698569883))) (node (node (lf 10268778629) (lf 123154362793995) (lf 6272586616372495335436) (lf 10268778629)) (node (lf 12148056197) (lf 83567715778584) (lf 891820490707484740) (lf 12148056197)) (node (lf 116561454579844) (lf 8634040091381441675308) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407411962059) (lf 119853479051336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14026940557) (lf 6845333515) (lf 7231844334202947633172) (lf 14026940557)) (node (lf 103915728511117) (lf 1053925882802536472) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167947789) (lf 7896161325630509187124) (lf 5167947789) (lf 5167947789)) (node (lf 2007229) (lf 8634085152666482901082) (lf 2007229) (lf 2007229))) (node (node (lf 118208171532435) (lf 1008906381418037302) (lf 792716003695263766) (lf 118208171532435)) (node (lf 1387137825643986964) (lf 1053942375476805660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 963870383869182006) (lf 14430134419) (lf 14430134419)) (node (lf 3178789) (lf 134701986283568) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3227993) (lf 828755799051681800) (lf 1204359)) (node (lf 53328528777233) (lf 116557561495636) (lf 7010555471708161441828) (lf 53328528777233)) (node (lf 175926223028272) (lf 7822239236948668891180) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843407) (lf 7896161332227578953792) (lf 1843407) (lf 1843407))) (node (node (lf 81000833945388945089052676) (lf 83572212318232) (lf 7010501415318493364236) (lf 81000833945388945089052676)) (node (lf 1368229) (lf 7822194189957278826520) (lf 7674737355146901635140) (lf 1368229)) (node (lf 117661100425350) (lf 819754092120686644) (lf 117661100425350) (lf 117661100425350)) (node (lf 13503516619794991923246) (lf 954875277900152908) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 954857688331354156) (lf 6494019607249497178132) (lf 12013707411)) (node (lf 7449468967) (lf 8265123213309972791320) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1008905279289163828) (lf 1695823) (lf 1695823)) (node (lf 3449251) (lf 1103463281693196296) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 116553870163979) (lf 6493974574551758274586) (lf 48929945329673)) (node (lf 30239992635415) (lf 981890277923356700) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 954868679756480570) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178801) (lf 134706147213400) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 882780299661443080) (lf 2483134469)) (node (lf 864779649745617040) (lf 117657073287254) (lf 909828290939273254) (lf 864779649745617040)) (node (lf 869299194305052832) (lf 864785691287486508) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101206689) (lf 981890279936835648) (lf 15101206689) (lf 15101206689))) (node (node (lf 647199) (lf 83572212662296) (lf 936849886958714892) (lf 647199)) (node (lf 1400875) (lf 810731502655930392) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1008905279020417076) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 1053954471044661324) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 819754097556504628) (lf 855765298966937620) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 94561892663324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 100062403706934) (lf 16040714439) (lf 16040714439)) (node (lf 3162383) (lf 134702523580428) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 8053538827) (lf 7305676349792728727578) (lf 828746454143238280)) (node (lf 135802505322647) (lf 963882476215304220) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 954875276826345530) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440955) (lf 6124985639985762959368) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 3424633) (lf 7010429357724455305228) (lf 73735)) (node (lf 12013854883) (lf 6845923339) (lf 909828291207708714) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 112157031759944) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695919) (lf 9060286492) (lf 7453160227091591118868) (lf 1695919)) (node (lf 26941055131685) (lf 1008889885857628184) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 954862082686779444) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007221) (lf 116556286443604) (lf 2007221) (lf 2007221))) (node (node (lf 954862087049461892) (lf 1008905281906409524) (lf 828750302432985110) (lf 954862087049461892)) (node (lf 1466419) (lf 963869282075574300) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 100063611781174) (lf 15101206673) (lf 15101206673)) (node (lf 3424537) (lf 1103489671583268896) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236565) (lf 112159514787912) (lf 7231862355198526914592) (lf 18143888236565)) (node (lf 12416622745) (lf 117655797940252) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769417) (lf 117654455763002) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293509) (lf 675614716802023432) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 828752500516749320) (lf 155659)) (node (lf 10671579287) (lf 1053954472319729740) (lf 7674737335355692335136) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 7527082324569524437036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 105559827742784) (lf 14832853205) (lf 14832853205))) (node (node (lf 106507) (lf 83564762955787) (lf 7231817308207136849932) (lf 106507)) (node (lf 30239724199971) (lf 981868287690506264) (lf 1071964475802632260) (lf 30239724199971)) (node (lf 43435608825923) (lf 8634058105779951190060) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857656139978) (lf 123152013983816) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879587985) (lf 8053293067) (lf 8781370836397368541204) (lf 11879587985)) (node (lf 846773498580123788) (lf 918817894920978456) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849541) (lf 8634031088580233429044) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577847487) (lf 119854821326938) (lf 16577847487) (lf 16577847487))) (node (node (lf 7896026202252887867526) (lf 1053942377691824182) (lf 101165136805910) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 112155286781980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 981884782378696758) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 134704134553680) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3440987) (lf 7305703361494888349704) (lf 1335435)) (node (lf 87045020344130017658339344) (lf 116557293224020) (lf 101166076330020) (lf 87045020344130017658339344)) (node (lf 106115691421881) (lf 8633895976193365557292) (lf 106115691421881) (lf 106115691421881)) (node (lf 1794207) (lf 954868680964603968) (lf 1794207) (lf 1794207))) (node (node (lf 112709673787525) (lf 918817895927611416) (lf 7453232280287582666764) (lf 112709673787525)) (node (lf 1515687) (lf 774702705502683160) (lf 1071964470836396100) (lf 1515687)) (node (lf 48933166964805) (lf 7822239241346715402292) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943791) (lf 8634040108973627719756) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 94564711235591) (lf 765693306419363860) (lf 14161207443)) (node (lf 12819243183) (lf 1008889886126374936) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 98962892423220) (lf 5302214727) (lf 5302214727)) (node (lf 3178761) (lf 1103472077786349576) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421438472) (lf 117657073008698) (lf 7305631313796454940698) (lf 10330573015638421438472)) (node (lf 11437512780695877238806) (lf 1053947873035026460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426915254343) (lf 105559961894970) (lf 65426915254343) (lf 65426915254343)) (node (lf 3309873) (lf 5903588682303826657288) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 891787498916200456) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1053962168901124186) (lf 7305793449980110340134) (lf 8265006124671624741008)) (node (lf 4765294659) (lf 8043645201829859950636) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1008911877701107776) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187975) (lf 83570936971275) (lf 7305793435686459179020) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 819738699897421848) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 98964100038708) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 8634040113371674230868) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 864790093561856052) (lf 8781532965983954173972) (lf 83418980840614172431630340)) (node (lf 1450159) (lf 954857684640038940) (lf 1450159) (lf 1450159)) (node (lf 53331750395977) (lf 7822284278442500816950) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293455) (lf 1103475377126588436) (lf 3293455) (lf 3293455))) (node (node (lf 50029859676187) (lf 963875882702389312) (lf 855785094605422618) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 1053954470104891420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 112156897542202) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309887) (lf 7674512142180183867400) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 3539321) (lf 7674512144379207122956) (lf 1122439)) (node (lf 8338730055520019054755) (lf 8053882891) (lf 891813893100847152) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 918828888695078956) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 981901273039798344) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 2214731789) (lf 116557292929052) (lf 6272586620770541846548) (lf 2214731789)) (node (lf 3020251149) (lf 7822284261949826400280) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 98962757976116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147447) (lf 981902374564741206) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 1053941278180196404) (lf 6493992586751244533782) (lf 47832447000599)) (node (lf 3557187603) (lf 98962892029980) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 918834386387435574) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 1103512761327796256) (lf 3244315) (lf 3244315))) (node (node (lf 10477894764999764770828) (lf 117656804573256) (lf 7305658338692754096160) (lf 10477894764999764770828)) (node (lf 1414164371814629418) (lf 1053962166686400540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103971162662587912732344344) (lf 119854821228602) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227975) (lf 6272586614173472079880) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 738665111585325064) (lf 548883)) (node (lf 1302679) (lf 963886877818667092) (lf 6494001601647080685604) (lf 1302679)) (node (lf 12953575607) (lf 8264952087519248678956) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 7822338327135587500096) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155211) (lf 810731504870522904) (lf 6051252709085342334988) (lf 1155211)) (node (lf 10847144912193109417990) (lf 1053925882802176024) (lf 936859785516154954) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 8634085127377715462188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071985919098699946) (lf 6845923400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 810742500255236140) (lf 7010501419716539875348) (lf 1204243)) (node (lf 3288719403) (lf 954846690597830680) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 963869283015376948) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162371) (lf 123153356193888) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768341) (lf 105562176487482) (lf 882787996242837526) (lf 18143619768341)) (node (lf 9002857885867424759972) (lf 123151745237020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544182333624451366932) (lf 1008906380142968886) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3309863) (lf 1103492972534120516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3375457) (lf 891813890416492552) (lf 1597603)) (node (lf 87046201075363972785569808) (lf 1008923973335646294) (lf 936838888352776228) (lf 87046201075363972785569808)) (node (lf 106115691389089) (lf 918828887084318764) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 8265105220901695832128) (lf 1843297) (lf 1843297))) (node (node (lf 918813498284261508) (lf 963853892201398296) (lf 765688908372852748) (lf 918813498284261508)) (node (lf 1450149) (lf 7084360455804573614104) (lf 1071971067906162768) (lf 1450149)) (node (lf 48933166964745) (lf 819754094939258932) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 981896877006602316) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 94567328956460) (lf 7453277320681902964756) (lf 1220629)) (node (lf 16040452267) (lf 83569729634328) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 98964100399156) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 1103490769484300296) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 6711361547) (lf 828752501724708890) (lf 88520954929289)) (node (lf 105015777091751) (lf 117653516124188) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 116553870278714) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3506485) (lf 828739306377019400) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 2885984291) (lf 123154362826848) (lf 891803991590617126) (lf 2885984291)) (node (lf 13624713411) (lf 918828887084433452) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1053947873035337792) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302667) (lf 98965106622492) (lf 936825694213242892) (lf 1302667)) (node (lf 129204227498147) (lf 8633895965198249279512) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 7896071253637961613364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 981901275053113428) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 98965375221812) (lf 8781559987581718446100) (lf 99516071190661)) (node (lf 1450157) (lf 1053936877918584860) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502292496) (lf 8633941017687197483062) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227925) (lf 134700107235348) (lf 3227925) (lf 3227925))) (node (node (lf 85232590831888008332066826) (lf 105559827677195) (lf 101165405241370) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 1008922871206674460) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 963886874261880890) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440961) (lf 5903633718300100444168) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3383707) (lf 6051207673089068548108) (lf 1122313)) (node (lf 55528894275589) (lf 9060679782) (lf 7305793455477668479024) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 8043735273822407524396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400238163494748198) (lf 116556286296136) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473609) (lf 117653515763723) (lf 7231817312605183361044) (lf 3288473609)) (node (lf 3020201997) (lf 8633941001194523066392) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023639) (lf 1008923972329013334) (lf 2023639) (lf 2023639))) (node (node (lf 84023517546404981246148614) (lf 100064886734902) (lf 738672808166719510) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 864791188308672540) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 8265096208204882935862) (lf 6107586627) (lf 6107586627)) (node (lf 3440925) (lf 134702523793446) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305586188) (lf 123151745351691) (lf 7305703374689027883040) (lf 1279039888305586188)) (node (lf 12953559221) (lf 1053965465221333020) (lf 12953559221) (lf 12953559221)) (node (lf 50033349713947) (lf 123153356161082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408201) (lf 7305604282303086018568) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7305658325498614562824) (lf 1138821)) (node (lf 53330676293663) (lf 1008922873824018516) (lf 828755800930730020) (lf 53330676293663)) (node (lf 12819292319) (lf 810742498980167724) (lf 12819292319) (lf 12819292319)) (node (lf 1843419) (lf 918839883811356736) (lf 1843419) (lf 1843419))) (node (node (lf 1155085) (lf 819738704393715736) (lf 7231844329804901122060) (lf 1155085)) (node (lf 819750800901554310) (lf 774702702684110872) (lf 7305793463174249873470) (lf 819750800901554310)) (node (lf 98531217821735768226848774) (lf 94566053871660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827469) (lf 128650914381896) (lf 827469) (lf 827469))) (node (node (lf 1812127763) (lf 864785695783780396) (lf 828753600833699860) (lf 1812127763)) (node (lf 3154468903) (lf 8265105198911463276568) (lf 3154468903) (lf 3154468903)) (node (lf 936861435992506508) (lf 981883681524891700) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260675) (lf 8053899364) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233367) (lf 4832313355) (lf 1071939182068957206) (lf 48930482233367)) (node (lf 9002857885867424645268) (lf 8053538844) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 100063612026934) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244331) (lf 1103496271203270726) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1071957875511640072) (lf 1409359877)) (node (lf 106113677861009) (lf 117657073123414) (lf 792724799788285990) (lf 106113677861009)) (node (lf 106115557105825) (lf 1008900880973905964) (lf 106115557105825) (lf 106115557105825)) (node (lf 193520556703776) (lf 8265123235300205346880) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 253969) (lf 1008889888475185176) (lf 855785093665898508) (lf 253969)) (node (lf 1515697) (lf 7896017195049270280216) (lf 1515697) (lf 1515697)) (node (lf 48933703852041) (lf 98960878813236) (lf 48933703852041) (lf 48933703852041)) (node (lf 1712305) (lf 1008918474770874444) (lf 1712305) (lf 1712305))) (node (node (lf 46731190542357) (lf 94566053412875) (lf 882806691967041556) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 83570937610264) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 918834384642457654) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 1103512759717183496) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 128649974464523) (lf 7305658335394219212826) (lf 101715631349909)) (node (lf 135802102669463) (lf 6845693980) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 6711476282) (lf 16577650887) (lf 16577650887)) (node (lf 3424567) (lf 630578720528236552) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 6124985642184786214924) (lf 13221666949)) (node (lf 11476967587) (lf 123154362990688) (lf 1071947978161979430) (lf 11476967587)) (node (lf 14161600707) (lf 1008900880974020652) (lf 14161600707) (lf 14161600707)) (node (lf 128658095751330) (lf 963882476215304264) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 1433735) (lf 100064886702108) (lf 6272568606372032331796) (lf 1433735)) (node (lf 1053937981860438154) (lf 918817891968040984) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129206509478091) (lf 864790091347263540) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 116555078467668) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 954862086377865268) (lf 828747003898052630) (lf 810731505810817156)) (node (lf 12953460881) (lf 864790088797028380) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 981884780365283382) (lf 15101206735) (lf 15101206735)) (node (lf 3211543) (lf 134700241453078) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 105562176946240) (lf 7674737332057157451802) (lf 981871590588432522)) (node (lf 106115288719513) (lf 981902372551442460) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1053958868151468090) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178821) (lf 7010438362724686807048) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760533807327459983364) (lf 9328607239) (lf 7305586270103599759372) (lf 79791760533807327459983364)) (node (lf 12148056227) (lf 128652189565034) (lf 891809489148756016) (lf 12148056227)) (node (lf 117111747289221) (lf 8634031084182186917932) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459531) (lf 117654589980744) (lf 7181459531) (lf 7181459531))) (node (node (lf 5436219409) (lf 6711115783) (lf 6272613642368306118676) (lf 5436219409)) (node (lf 103915460059301) (lf 963853888912949272) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 918833286741590068) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 1053959967663243350) (lf 25233924214) (lf 25233924214))) (node (node (lf 118207768879251) (lf 100064886849590) (lf 6494019608349008805910) (lf 118207768879251)) (node (lf 1482805) (lf 963870381587218460) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 8265105215404137693238) (lf 14295916739) (lf 14295916739)) (node (lf 3211553) (lf 134702523826218) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 9060532296) (lf 891813892027105312) (lf 4228128799)) (node (lf 1564735) (lf 8053882908) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 128649974825018) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162443) (lf 828750301493461000) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 720650713075810312) (lf 286725)) (node (lf 10805829783) (lf 963882479772155980) (lf 7674728328156437577760) (lf 10805829783)) (node (lf 35738356211743) (lf 810742494819418156) (lf 35738356211743) (lf 35738356211743)) (node (lf 14698504347) (lf 963875879145504832) (lf 14698504347) (lf 14698504347))) (node (node (lf 10268844169) (lf 9060679691) (lf 6493947545257412608012) (lf 10268844169)) (node (lf 99517413499013) (lf 918817891967795224) (lf 909834889216999492) (lf 99517413499013)) (node (lf 954875284410613892) (lf 963864886311043116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962027) (lf 119853613269064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715081) (lf 128652189450268) (lf 7305631310497920057364) (lf 10805715081)) (node (lf 103915460010125) (lf 83570937364504) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 8043735278220454035508) (lf 114912724082885) (lf 114912724082885)) (node (lf 1810621) (lf 1008926171352268890) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 100062269456395) (lf 855785094336987158) (lf 118209782145171)) (node (lf 169328347742228) (lf 100063611633692) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569923) (lf 8265123229802647207990) (lf 14698569923) (lf 14698569923)) (node (lf 3195173) (lf 134702926594110) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3277145) (lf 765686709349597192) (lf 1335431)) (node (lf 53330676293661) (lf 116557293076564) (lf 7231916400593078714404) (lf 53330676293661)) (node (lf 175926223028256) (lf 8043600165833586163756) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843359) (lf 8043735284817523802176) (lf 1843359) (lf 1843359))) (node (node (lf 81000834017446539126980612) (lf 864774700399067160) (lf 738667310608580620) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 7895981166252251250712) (lf 891820484265033796) (lf 12416589991)) (node (lf 117661570228358) (lf 7084369478396991160372) (lf 117661570228358) (lf 117661570228358)) (node (lf 1648378493358686254) (lf 8634031101774372962380) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161191059) (lf 963864887586111532) (lf 828755799856988180) (lf 14161191059)) (node (lf 7449600047) (lf 981868288362102808) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1008905279423381556) (lf 5436465227) (lf 5436465227)) (node (lf 3514795) (lf 1103464381204840456) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 116557561364538) (lf 828750302701420570) (lf 48930482233353)) (node (lf 34638307581975) (lf 1008911876090232860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653250196) (lf 981890277923356730) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211569) (lf 5460866824533992112136) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 8781532959386884407304) (lf 4630618117)) (node (lf 1008894837821472912) (lf 1008926172627337306) (lf 936849888703545382) (lf 1008894837821472912)) (node (lf 869299194036617376) (lf 7527136367765052981292) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709890896033) (lf 1008911876358930496) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647215) (lf 83571944243224) (lf 101164465717260) (lf 647215)) (node (lf 32438747504683) (lf 8633886957998994522136) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 98962757861428) (lf 50033081294923) (lf 50033081294923)) (node (lf 811059) (lf 8043744303011894837332) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 98965106671668) (lf 7305793440084505690132) (lf 83417800140907063963435012)) (node (lf 1369129474381430800) (lf 864785690750451740) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1958095) (lf 1053942375476838454) (lf 1958095) (lf 1958095)) (node (lf 3211535) (lf 1103490769752735756) (lf 3211535) (lf 3211535))) (node (node (lf 828750302635278472) (lf 9329115194) (lf 828759098794573850) (lf 828750302635278472)) (node (lf 135801968320663) (lf 981896874993221660) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 963882476215304250) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506491) (lf 828743704423596040) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3449251) (lf 7231790286609372577804) (lf 188423)) (node (lf 15235080355) (lf 128652189450340) (lf 101166478983210) (lf 15235080355)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1053954470104891464) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7600842271574581133446) (lf 9328721948) (lf 675621313871790100) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 83569595072536) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 963869282075738164) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 1053958869091172436) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 98965107015732) (lf 7305631311597431685142) (lf 954862087250813060)) (node (lf 3691421747) (lf 981883680853491740) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 7822338321638029361206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3490073) (lf 1103490771094913056) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 116553870278663) (lf 7305649331493499338784) (lf 18143888236557)) (node (lf 12953526425) (lf 1008926169741606940) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 1053959967663112250) (lf 53332287234073) (lf 53332287234073)) (node (lf 3342661) (lf 5903651732698609958920) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 7231862342004387381256) (lf 286731)) (node (lf 12819095707) (lf 112159246712908) (lf 891800693055733792) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 7822230229749414133804) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853197) (lf 105559961960512) (lf 14832853197) (lf 14832853197))) (node (node (lf 221195) (lf 83572212072472) (lf 7305604284502109274124) (lf 221195)) (node (lf 56628540203047) (lf 1008889885857382424) (lf 936857586492899398) (lf 56628540203047)) (node (lf 47833655337027) (lf 981879284820557868) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857656139946) (lf 123152148201544) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14027071633) (lf 9329115164) (lf 6272631656766815633428) (lf 14027071633)) (node (lf 846771849111306380) (lf 7896161310237346398232) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 954862085102796852) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023615) (lf 1053962167626055770) (lf 2023615) (lf 2023615))) (node (node (lf 7896026205551489900678) (lf 100064618807350) (lf 7305766419586253045782) (lf 7896026205551489900678)) (node (lf 103916265447573) (lf 116553870163996) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1008906378800791606) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211559) (lf 16443179096) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3490139) (lf 7453277314084833198088) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 116556286296075) (lf 7305766427282834440228) (lf 87046200935750735069642768)) (node (lf 106115691421873) (lf 819749698234925100) (lf 106115691421873) (lf 106115691421873)) (node (lf 1761487) (lf 8634031095177303195712) (lf 1761487) (lf 1761487))) (node (node (lf 112711552868493) (lf 918817896196046872) (lf 747674509863337996) (lf 112711552868493)) (node (lf 1368201) (lf 8633850929201975492632) (lf 909835982286176326) (lf 1368201)) (node (lf 40136939708425) (lf 7896026217641687826484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958095) (lf 963882478497087564) (lf 1958095) (lf 1958095))) (node (node (lf 12013756563) (lf 94564711235595) (lf 828759098391920660) (lf 12013756563)) (node (lf 16040468655) (lf 1008889886260592664) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1053941275965554740) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 1103478674856214536) (lf 3211529) (lf 3211529))) (node (node (lf 88520954929301) (lf 119852807700491) (lf 720660608680460314) (lf 88520954929301)) (node (lf 105015777091763) (lf 105561169854492) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 1053947873035026490) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375413) (lf 6051162634893771505672) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 909801897425715208) (lf 10000343173)) (node (lf 1008911880453030032) (lf 119855828107354) (lf 882796792335859750) (lf 1008911880453030032)) (node (lf 5033730115) (lf 864785693166534700) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 105559962189888) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302673) (lf 83572212826136) (lf 882782498684698636) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 7896026202248525037592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033081278531) (lf 864790089333997620) (lf 50033081278531) (lf 50033081278531)) (node (lf 2007267) (lf 963886876543598676) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 864790088797028363) (lf 7674737328758622568468) (lf 99516071190675)) (node (lf 12953460911) (lf 981879282806915100) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 8043645207327418089526) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326223) (lf 134702523645972) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 981890277923356679) (lf 882806692369694746) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 112158239719452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769431) (lf 112157031759930) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 666607517547266056) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3187075) (lf 666609716570521612) (lf 1237127)) (node (lf 1351717) (lf 9329115236) (lf 936849889374634032) (lf 1351717)) (node (lf 55531042054213) (lf 8633995055385167888428) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1008922871206674504) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 116553869918219) (lf 6493947549655459119124) (lf 3288473613)) (node (lf 26941055082509) (lf 8043645190834743672856) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 98962892193844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798679) (lf 1008923970986836054) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 98965107179572) (lf 828752501456273430) (lf 47832447049751)) (node (lf 3959873587) (lf 1053941275965161500) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8633995060882726027318) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 134702523777060) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635348) (lf 119855827861576) (lf 747685504979615776) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 119854821228572) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103972048106303450790821912) (lf 123152013983802) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260743) (lf 6493947543058389352456) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3391829) (lf 6494001586253917896712) (lf 548899)) (node (lf 1564831) (lf 981901276059746388) (lf 828753601907441700) (lf 1564831)) (node (lf 12953575599) (lf 810742497637990444) (lf 12953575599) (lf 12953575599)) (node (lf 1008927827197329612) (lf 7896125303430559924288) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 1269899) (lf 810731499300257803) (lf 6272613637970259607564) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 83570937004056) (lf 111063023157322) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1008900882584829996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 128649974808648) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 7305649324896429572116) (lf 1543675923)) (node (lf 3288719399) (lf 8634031073187070640152) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 8634040095779488186420) (lf 121510062301325) (lf 121510062301325)) (node (lf 3187075) (lf 123153356210272) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 105557411708939) (lf 7674737329858134196246) (lf 13745439023113)) (node (lf 9002857885867424759956) (lf 6711361564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 100062404050998) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326247) (lf 1103496271069052996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 909828288926007304) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 1008923973604081750) (lf 828755801064947750) (lf 106113677910169)) (node (lf 106115691323553) (lf 954857684640153644) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 963875880085143616) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 981868287690473479) (lf 828759097855049740) (lf 7527046280383705464964)) (node (lf 12416491657) (lf 810731500642664472) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 819754095073476660) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958097) (lf 1008918473428697164) (lf 1958097) (lf 1958097))) (node (node (lf 29139004465171) (lf 1053936879865249836) (lf 792714904183635988) (lf 29139004465171)) (node (lf 12819226791) (lf 1053925882802765848) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1053941276905127988) (lf 14027448519) (lf 14027448519)) (node (lf 3326217) (lf 1103492968507588616) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349911) (lf 9328951354) (lf 7305649328194964455450) (lf 101715631349911)) (node (lf 105015777091735) (lf 119852807815196) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713690646) (lf 117653516124218) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3522869) (lf 7231754255613330292744) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 5682263784414951669772) (lf 11074117765)) (node (lf 6644080675) (lf 123154362843232) (lf 8781541983078813581350) (lf 6644080675)) (node (lf 14161584323) (lf 954857684640268332) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 105561170165824) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433739) (lf 98959536390155) (lf 5682272796012252938260) (lf 1433739)) (node (lf 129204361715875) (lf 819738703118647320) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291233317385788735498) (lf 8043645206227906461748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 1008922871475208276) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 918833289358835764) (lf 936830092259754004) (lf 117108257235077)) (node (lf 106114751766673) (lf 94566053412892) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 918834384642572342) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3277077) (lf 134702523662358) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 105562445217856) (lf 855768597501820954) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 116554944118812) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 981901273039798330) (lf 66526426882073) (lf 66526426882073)) (node (lf 3506497) (lf 6051207670890045292552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852209157) (lf 83571943604235) (lf 6272568601973985820684) (lf 40133852209157)) (node (lf 10773132750418740527108) (lf 8053899275) (lf 882802289893998640) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 981902372551442504) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 117657073008668) (lf 7305604288900155785236) (lf 5435957257)) (node (lf 97318390292645) (lf 864774699392434200) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 7896125296833490157620) (lf 5436448843) (lf 5436448843)) (node (lf 2023607) (lf 117654590095446) (lf 2023607) (lf 2023607))) (node (node (lf 84023517546408279848181766) (lf 864791193073483830) (lf 828753600967917590) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 100060390408220) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 954863183272247350) (lf 6107586579) (lf 6107586579)) (node (lf 3490077) (lf 1103489671985922086) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 123154631229512) (lf 792721501253402656) (lf 1302559)) (node (lf 12953559213) (lf 123153356161052) (lf 12953559213) (lf 12953559213)) (node (lf 190221619183690) (lf 6845923386) (lf 190221619183690) (lf 190221619183690)) (node (lf 3424585) (lf 7453178234893030866952) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7674593206973476683784) (lf 1204357)) (node (lf 35736342732825) (lf 1008922871206674443) (lf 7010528450110397169700) (lf 35736342732825)) (node (lf 864796144030826654) (lf 7084369473998944649260) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101288607) (lf 918839883945574464) (lf 15101288607) (lf 15101288607))) (node (node (lf 24740957888517) (lf 83566776221703) (lf 7305631306099873546252) (lf 24740957888517)) (node (lf 11879637157) (lf 7084324427007554584600) (lf 882809986475393086) (lf 11879637157)) (node (lf 98531217821735768159698950) (lf 1053936877919060012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827437) (lf 7896161338824648720460) (lf 827437) (lf 827437))) (node (node (lf 5570224147) (lf 94567060275244) (lf 7231871355800711905300) (lf 5570224147)) (node (lf 4228243499) (lf 963853889852588056) (lf 4228243499) (lf 4228243499)) (node (lf 990906280989769868) (lf 981883681659109428) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3293443) (lf 128650914381924) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 9328721978) (lf 6051252716781923729434) (lf 48929945346057)) (node (lf 1499191) (lf 105557948629020) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1053942376416755766) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260715) (lf 134703462678598) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 855758701897170952) (lf 2483101701)) (node (lf 123705863905425) (lf 117654589980683) (lf 855785095410728998) (lf 123705863905425)) (node (lf 106115288670369) (lf 94564711350316) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401054597152) (lf 981890278594658368) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647185) (lf 1008889885857349643) (lf 882806691430170636) (lf 647185)) (node (lf 1450121) (lf 8043591147639215128600) (lf 1450121) (lf 1450121)) (node (lf 12101460473106039095364) (lf 918833285130829876) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15973613744) (lf 1053954470105088076) (lf 15973613744) (lf 15973613744))) (node (node (lf 46732801155093) (lf 94567329103916) (lf 891813891221798932) (lf 46732801155093)) (node (lf 1450033) (lf 1053925883742339096) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 963870381587251254) (lf 1695947) (lf 1695947)) (node (lf 3260685) (lf 1103463281961631756) (lf 3260685) (lf 3260685))) (node (node (lf 6789122479188201341064) (lf 128652189450298) (lf 6494019610548032061466) (lf 6789122479188201341064)) (node (lf 105015642841255) (lf 128649974579228) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430036119) (lf 6845694010) (lf 14430036119) (lf 14430036119)) (node (lf 3522871) (lf 5534689829625983565832) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 6272559594774731063308) (lf 13221798021)) (node (lf 12013838499) (lf 123153356161035) (lf 828759099868315690) (lf 12013838499)) (node (lf 15235342531) (lf 94564711465004) (lf 15235342531) (lf 15235342531)) (node (lf 6778806341) (lf 981896874993221704) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695879) (lf 3892543499) (lf 828744804740546580) (lf 1695879)) (node (lf 1053936882281627786) (lf 954846689523875864) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 120410282221763) (lf 8633941016587685855284) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1053958868151599188) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 981883680853491723) (lf 7010456384819777716246) (lf 954846693886673028)) (node (lf 1581233) (lf 98960878764060) (lf 1581233) (lf 1581233)) (node (lf 15101206733) (lf 1008906378532159542) (lf 15101206733) (lf 15101206733)) (node (lf 3227927) (lf 1103469879971020826) (lf 3227927) (lf 3227927))) (node (node (lf 119857371897994) (lf 105561169854475) (lf 891797394520850458) (lf 119857371897994)) (node (lf 12416639129) (lf 1008923970718318620) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 116556286296122) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195205) (lf 7231799291609604079624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 9060286475) (lf 675616915825278988) (lf 9740205138888510980100)) (node (lf 99517413499043) (lf 774702701744455704) (lf 936845485422542896) (lf 99517413499043)) (node (lf 116561924366530) (lf 954857687056285740) (lf 116561924366530) (lf 116561924366530)) (node (lf 7181459499) (lf 1053959967663112264) (lf 7181459499) (lf 7181459499))) (node (node (lf 9731940489) (lf 9060515868) (lf 6493974571253223391252) (lf 9731940489)) (node (lf 103915460059277) (lf 981868287690866712) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996941) (lf 918833286875807796) (lf 5167996941) (lf 5167996941)) (node (lf 206716307161176) (lf 1053959968602800214) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100615985504407) (lf 954863185621057590) (lf 828755799991205910) (lf 100615985504407)) (node (lf 29140480991253) (lf 981884780365135900) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 963870382527004726) (lf 14295916691) (lf 14295916691)) (node (lf 3244321) (lf 134702523875376) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 128651921014856) (lf 909828290536620064) (lf 2080595991)) (node (lf 35738356244535) (lf 128649974824988) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558295504352788506) (lf 8053899322) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195211) (lf 7231844327605877866504) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 6272631650169745866760) (lf 548869)) (node (lf 12819112095) (lf 112159514984524) (lf 882793493800976416) (lf 12819112095)) (node (lf 34638576148527) (lf 7084360466799689891884) (lf 34638576148527) (lf 34638576148527)) (node (lf 990912328639266970) (lf 981890277923422272) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 684626317392527492) (lf 83564762955783) (lf 828747003226963980) (lf 684626317392527492)) (node (lf 810742502000967812) (lf 954846689523630104) (lf 936856486981271620) (lf 810742502000967812)) (node (lf 116561924366468) (lf 8265123224305089069100) (lf 116561924366468) (lf 116561924366468)) (node (lf 131407411765419) (lf 1053962166686400584) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456905) (lf 8053293063) (lf 7453205263087864905748) (lf 11879456905)) (node (lf 846773498580123812) (lf 918817893578801176) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301387) (lf 8265096207105371308084) (lf 121510062301387) (lf 121510062301387)) (node (lf 16376365244) (lf 1053962166686482522) (lf 16376365244) (lf 16376365244))) (node (node (lf 6715326495144419672198) (lf 100064887078966) (lf 891813891356016662) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 105557411708956) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 981884781036519478) (lf 14698569875) (lf 14698569875)) (node (lf 3227941) (lf 134703329247300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3359067) (lf 828759097586614280) (lf 1597575)) (node (lf 53330676293657) (lf 116555078336523) (lf 7305703376888051138596) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 8264961094718503436332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794263) (lf 8265096213702441074752) (lf 1794263) (lf 1794263))) (node (node (lf 81000834017453136196747268) (lf 83571943997464) (lf 828753600296828940) (lf 81000834017453136196747268)) (node (lf 11879637129) (lf 8043555118842196099096) (lf 8781541999571487998020) (lf 11879637129)) (node (lf 963883583311200390) (lf 819754093060210740) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958123) (lf 954875279242330188) (lf 1958123) (lf 1958123))) (node (node (lf 10403111059) (lf 981879286095626284) (lf 7010528441314304147476) (lf 10403111059)) (node (lf 11879702699) (lf 8634058094784834912280) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 8634085131775761973300) (lf 5436465223) (lf 5436465223)) (node (lf 3547567) (lf 1103466580228128776) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454868) (lf 117656804573242) (lf 7010483408616565243930) (lf 10330573015638421454868)) (node (lf 11437512784544503578662) (lf 105559827677212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1008911876090232890) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 5534653800828964536328) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 7453376393276635529224) (lf 2483200005)) (node (lf 1008911880453079192) (lf 119856096378970) (lf 101166210547750) (lf 1008911880453079192)) (node (lf 869298094524989600) (lf 7822284272944942678060) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709823778976) (lf 1008911876493148224) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 81605370723245044590002182) (lf 1053925885017407512) (lf 7305766414088694906892) (lf 81605370723245044590002182)) (node (lf 32438613270563) (lf 810731503863889944) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829174317131) (lf 98962892079156) (lf 58829174317131) (lf 58829174317131)) (node (lf 679987) (lf 8265105231896812109908) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 98959939239947) (lf 7453367392674450538516) (lf 83418980732527781374738436)) (node (lf 11879702701) (lf 94562832187420) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 100063611666486) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 134699570364428) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635262088) (lf 105562176553024) (lf 7305703371390492999706) (lf 828750302635262088)) (node (lf 7010591510958326464662) (lf 1008918473160097820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 981896874993221690) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522875) (lf 7231790284410349322248) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3473785) (lf 7305577262904345001996) (lf 319495)) (node (lf 12013887651) (lf 8053882887) (lf 891806190613872682) (lf 12013887651)) (node (lf 46734143692867) (lf 8043699245025388494892) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365607) (lf 112158239719496) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187857) (lf 112159514787868) (lf 8781325800401094754324) (lf 1187857)) (node (lf 3288703019) (lf 1053925882802421784) (lf 3288703019) (lf 3288703019)) (node (lf 129207314768067) (lf 981883680853655604) (lf 129207314768067) (lf 129207314768067)) (node (lf 8121147495) (lf 981902373222563926) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 98962757812235) (lf 720658409657204758) (lf 1237015)) (node (lf 3959857203) (lf 1008905279020367900) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8265060179407863906358) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 1103492970118201376) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 116557292929096) (lf 738678305724858400) (lf 15944730714125)) (node (lf 864792845495992472) (lf 119853479051292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 66526963769369) (lf 1008926169741606970) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162439) (lf 6051225685288554807304) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3293521) (lf 7305649318299359805448) (lf 548875)) (node (lf 1302683) (lf 112158239719435) (lf 936836689329520672) (lf 1302683)) (node (lf 106115691372719) (lf 7896017206044386557996) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 1053947873035092032) (lf 15101305045) (lf 15101305045))) (node (node (lf 352267) (lf 774702708119928856) (lf 7453178237092054122508) (lf 352267)) (node (lf 10846928735012479320070) (lf 83569594826776) (lf 108863999901766) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 1008900881242652716) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857655943338) (lf 1053965465221333064) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14027202705) (lf 810742499986800684) (lf 6493992585651732906004) (lf 14027202705)) (node (lf 846773498580074636) (lf 8043735262827291246616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 8043744285419708792884) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958079) (lf 123152148234336) (lf 1958079) (lf 1958079))) (node (node (lf 7896026205551422750854) (lf 100063611633675) (lf 855766398478565398) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 117653516009500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522516036) (lf 1008906378935009334) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227943) (lf 134706147819630) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3539291) (lf 792708307113869320) (lf 1335443)) (node (lf 87046201075363972919820304) (lf 116557561659476) (lf 7674737337554715590692) (lf 87046201075363972919820304)) (node (lf 106115691421857) (lf 864785690750566444) (lf 106115691421857) (lf 106115691421857)) (node (lf 1761439) (lf 954868682172563520) (lf 1761439) (lf 1761439))) (node (node (lf 112711552835717) (lf 954846692946640920) (lf 6494019602851450667020) (lf 112711552835717)) (node (lf 12416589989) (lf 774702706844860440) (lf 936857580050448454) (lf 12416589989)) (node (lf 48933703852103) (lf 8043600170231632674868) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958063) (lf 981896875664425036) (lf 1958063) (lf 1958063))) (node (node (lf 14161240211) (lf 94567328940076) (lf 7010555462912068419604) (lf 14161240211)) (node (lf 11745452199) (lf 8634085116382599184408) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 98964100382772) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 134702523547656) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 119856096297018) (lf 6272631660065350516762) (lf 84122774184073)) (node (lf 101717107957927) (lf 112155286896668) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713788998) (lf 105561169854522) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3391797) (lf 6272523563778688778248) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 936823495189987336) (lf 11074084997)) (node (lf 1335331) (lf 119854821228555) (lf 7453376409769309945894) (lf 1335331)) (node (lf 5033746499) (lf 8633941012189639344172) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1053947873035321408) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433745) (lf 94567060045852) (lf 7674737324360576057356) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8264961083723387158552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 7527136372163099492404) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 8265123246295321624660) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235091) (lf 864790093830291508) (lf 891794095985967124) (lf 117108257235091)) (node (lf 12953460909) (lf 1008900880973791260) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 8265006136212335362102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 1103489670777962516) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 981890281211904064) (lf 891813891624452122) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 963886874261880860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 1053954470104891450) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375425) (lf 8781316786604770230280) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8781316788803793485836) (lf 1368199)) (node (lf 55528894275619) (lf 128649974824971) (lf 101166881636400) (lf 55528894275619)) (node (lf 55531042086981) (lf 918828890037256236) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219142) (lf 116554944118856) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 116557561364508) (lf 828747003763834900) (lf 5435957261)) (node (lf 3288703013) (lf 864774698050256920) (lf 3288703013) (lf 3288703013)) (node (lf 8634058124478159274122) (lf 1053941275965325364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798647) (lf 1008923971121053782) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 98964099989515) (lf 7231862349700968775702) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 98964099989532) (lf 12282405043) (lf 12282405043)) (node (lf 5839151171) (lf 918834387595395126) (lf 5839151171) (lf 5839151171)) (node (lf 3375389) (lf 1103489671851704356) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 119856096297032) (lf 828755800662294560) (lf 1279039888305635340)) (node (lf 1414164371814563866) (lf 123152013983772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 103972048137830297449857048) (lf 123152148201530) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293511) (lf 828747002958528520) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 828753600028393480) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 981901276328181844) (lf 7231871364596804927524) (lf 1318945)) (node (lf 12953575583) (lf 810742497772208172) (lf 12953575583) (lf 12953575583)) (node (lf 15101288663) (lf 8043699256020504772672) (lf 15101288663) (lf 15101288663))) (node (node (lf 1400971) (lf 810731505138958360) (lf 828750301761896460) (lf 1400971)) (node (lf 12282290339) (lf 6641602569237720039448) (lf 114361558040656) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 94564845912108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876621) (lf 8053882952) (lf 876621) (lf 876621))) (node (node (lf 1812111379) (lf 94561892663307) (lf 6272640663966070390804) (lf 1812111379)) (node (lf 4228259887) (lf 954846691940007960) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 963869284357554228) (lf 121509793800333) (lf 121509793800333)) (node (lf 3195139) (lf 1053965466160939104) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 105562444922938) (lf 891795195497594902) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 6845579292) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531272257522401300) (lf 1053942375477182518) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162411) (lf 134703328460868) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3440993) (lf 936849886690279432) (lf 1089541)) (node (lf 123705863954585) (lf 117654455762951) (lf 828759099599880230) (lf 123705863954585)) (node (lf 106115557171377) (lf 963864884029112364) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556769360) (lf 8634040102376557953088) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 918828891648401546) (lf 981868290979348504) (lf 7305703363693911605260) (lf 918828891648401546)) (node (lf 1515685) (lf 7527082313574408159256) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 819754096281436212) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958065) (lf 1008918473562914892) (lf 1958065) (lf 1958065))) (node (node (lf 46732801122323) (lf 1053936880133685292) (lf 8781442893991406600212) (lf 46732801122323)) (node (lf 16040452263) (lf 83570937593880) (lf 16040452263) (lf 16040452263)) (node (lf 1712335) (lf 864791188308705334) (lf 1712335) (lf 1712335)) (node (lf 3178765) (lf 1103496267042521096) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 9060532282) (lf 6272640667264605274138) (lf 101715094462601)) (node (lf 101717107859607) (lf 123151745351708) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 119852807815226) (lf 14430134471) (lf 14430134471)) (node (lf 3359031) (lf 7305541231908302716936) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 5903624713299868942348) (lf 13221601413)) (node (lf 2886000675) (lf 123152148201483) (lf 909818390100131878) (lf 2886000675)) (node (lf 15235326147) (lf 963864884029227052) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 1053947873974894656) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695883) (lf 98965375057948) (lf 5903633724897170210836) (lf 1695883)) (node (lf 783720904639398026) (lf 864774695634288664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813212455107) (lf 8265006135112823734324) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 8634085149367948017748) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 954862086109429812) (lf 1071938082557329428) (lf 117110136316053)) (node (lf 12953460909) (lf 819754091852234780) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 954863182198407222) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293461) (lf 1103489670912180246) (lf 3293461) (lf 3293461))) (node (node (lf 120407194820755) (lf 105559961894923) (lf 7305793443383040573466) (lf 120407194820755)) (node (lf 101717107974297) (lf 1053958868151468060) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1008922871206674490) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522881) (lf 6493929528659879837704) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 9328361479) (lf 6493929530858903093260) (lf 40133852274697)) (node (lf 10773348923200854310916) (lf 9329115238) (lf 7453376415266868084784) (lf 10773348923200854310916)) (node (lf 97926681115943860034904068) (lf 954857685714108460) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7449960523) (lf 1008923970718318664) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288604689) (lf 119856096296988) (lf 693635712381304852) (lf 3288604689)) (node (lf 103915728511147) (lf 918817891968155672) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 8043699249423435006004) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577650871) (lf 1053959967663226966) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 864791193341919286) (lf 7305658333195195957270) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 918834384642424860) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8634031089679745056822) (lf 14430150867) (lf 14430150867)) (node (lf 3522845) (lf 1103490771497566246) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 9060515912) (lf 855785095008075808) (lf 2214846491)) (node (lf 12685058221) (lf 6845923356) (lf 12685058221) (lf 12685058221)) (node (lf 190221619183642) (lf 128649974808634) (lf 190221619183642) (lf 190221619183642)) (node (lf 3457353) (lf 7674539163777948139528) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 747672310840082440) (lf 1335429)) (node (lf 53328528777241) (lf 1008922874092453972) (lf 7305676355290286866468) (lf 53328528777241)) (node (lf 1581121) (lf 819749695013699628) (lf 1581121) (lf 1581121)) (node (lf 1843415) (lf 8633995066380284166208) (lf 1843415) (lf 1843415))) (node (node (lf 42334217805837) (lf 83571943882776) (lf 7453205258689818394636) (lf 42334217805837)) (node (lf 12416508069) (lf 774702703623634968) (lf 891817185730150462) (lf 12416508069)) (node (lf 963883583311200390) (lf 94566053888044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 630829) (lf 8043735291414593568844) (lf 630829) (lf 630829))) (node (node (lf 10134659219) (lf 94567328710700) (lf 7453232284685629177876) (lf 10134659219)) (node (lf 7449468971) (lf 8634040080386325397528) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 8634058110177997701172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3318163) (lf 128650914381926) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 112155286781963) (lf 6125039693076896153626) (lf 18143619751945)) (node (lf 34638307680295) (lf 918839882200645660) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269653364884) (lf 105557948629050) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3309867) (lf 134703731114058) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7305793433487435923464) (lf 4630585349)) (node (lf 123708011454617) (lf 1053959969877868630) (lf 882806693175001126) (lf 123708011454617)) (node (lf 869299194305118384) (lf 1053936877918699564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 981890278728876096) (lf 15101305041) (lf 15101305041))) (node (node (lf 253963) (lf 1008889888743620632) (lf 891813890684928012) (lf 253963)) (node (lf 1515657) (lf 8264952076524132401176) (lf 1515657) (lf 1515657)) (node (lf 12101460469257547055112) (lf 954862082686664756) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974931) (lf 112158239916108) (lf 974931) (lf 974931))) (node (node (lf 29139004465157) (lf 819754097288069172) (lf 936849887495585812) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 810742494416699420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 1008906378532044854) (lf 16040714443) (lf 16040714443)) (node (lf 3293453) (lf 1103466580496564236) (lf 3293453) (lf 3293453))) (node (node (lf 720660063086346376) (lf 8053538823) (lf 828755800259641370) (lf 720660063086346376)) (node (lf 105015642841239) (lf 8053653532) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577650839) (lf 128649974579258) (lf 16577650839) (lf 16577650839)) (node (lf 3359035) (lf 5682263782215928414216) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 6493920523659648335884) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 123154631426144) (lf 792726998811541546) (lf 15235063971)) (node (lf 14161633475) (lf 1053936877918814252) (lf 14161633475) (lf 14161633475)) (node (lf 6778806309) (lf 1008918473160097864) (lf 6778806309) (lf 6778806309))) (node (node (lf 1433759) (lf 9328607260) (lf 7010438369321756573716) (lf 1433759)) (node (lf 1053937981793255562) (lf 963853888912834584) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129206375243971) (lf 864790092555223092) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108019663920054450) (lf 116556286427220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087250813074) (lf 981883684142137396) (lf 7305604289999667413014) (lf 954862087250813074)) (node (lf 1450129) (lf 918833285130780700) (lf 1450129) (lf 1450129)) (node (lf 123709085556881) (lf 100062269603894) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 1103473178908606496) (lf 3277079) (lf 3277079))) (node (node (lf 119857170497674) (lf 105562445381696) (lf 7674755346455666966554) (lf 119857170497674)) (node (lf 12953526453) (lf 117654455762972) (lf 12953526453) (lf 12953526453)) (node (lf 48933972287513) (lf 981902372551442490) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227973) (lf 7305586267904576503816) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143287027277830) (lf 112159246352395) (lf 5903651734897633214476) (lf 9740205143287027277830)) (node (lf 12148121765) (lf 810731499300290584) (lf 891817192172601406) (lf 12148121765)) (node (lf 954875284410613892) (lf 8265105209906579554348) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181262891) (lf 117655797940296) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715085) (lf 6711115787) (lf 828750302298767380) (lf 10805715085)) (node (lf 103915728511141) (lf 1008889885857742872) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8633995059783214399540) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924184) (lf 1008926170010091610) (lf 25233924184) (lf 25233924184))) (node (node (lf 118208171548823) (lf 954863185889493046) (lf 765694405930991638) (lf 118208171548823)) (node (lf 169328347856932) (lf 100062269456412) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698602707) (lf 963870382661222454) (lf 14698602707) (lf 14698602707)) (node (lf 3277089) (lf 1103489672657010736) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 9060679752) (lf 936849888300892192) (lf 4228112411)) (node (lf 35738356244527) (lf 8053899292) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832853195) (lf 128650914381882) (lf 14832853195) (lf 14832853195)) (node (lf 3244363) (lf 7305631303900850290696) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p39510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x513e2b080e48e9b1d34063544d818e1d0c436872b00f9512e031819902e1512634084d4a88f4ff440554458e86031a9ced39d0521215643888550d9150aea158792a883018ca205443a7fa1e9a03fc06300fd510601e8078a87f06640788315275550f603193b8a7a310841a253ab80c64f444188793051e004400293aaa7a3018c399876127a14f0e9e18292a8771d743b553af802e031c9d787168f3f20c43cf53b1812e4ec23efc85d0fbd1fc63e687f0a7c74f8c06347458e8a031aa1cd427085150de9fe873aa86b046c0b742cb87d20b2aa19c08f05951f0643887c0a8631d743be479d909a1e72a17c8110f9a1d02a16c79f285720c439f53ad8126040418093aca85308fc323542790c61f4a38fc71f10215096a118ac51a1604ec5b65423a84604e409e8bd6a8472c540a08a92a84320c438e541f8ad617849c847258e4a2062a0ed3250c7120a64388828a6cb1d743cd47bfa6ca1efa431c86510c5506e3a580c6902b21c440a541986ce0e02a0bc0ff04851f3e1f684230f9e1efaa0ac29d0791504e9bf837ea823157435e540f86ce0dfaa06c35d087d502e2f48d60a8130aac1e8540781fe4ef23a8c75110de1cb2a02c36707da500e3df887310be1bea3c5c0fd0f154e4e06680d327254fe61b393f8a803031c9d787988f2f21b43cb478f90ba1e3a9ffc77d27fb217439753ef80ce4fba9fdc065018e4f140bb53f986fe09941f653f790e61efa9fac37f27e34dfc37d4739a7e21ce29f9c79927e34f2c1a05305809a4c129f7c03b00f14fb69c086faa7d721bc39c53e990de1e629e1d3c30f1d4f5603393d4a7cf024c08180b0a7cb07dc0f280c701464f8e3a1886d0e6d4efe07682ed06811e2e049804b01611c863f8871f818e1c843a647158f161e4c38a871f0e561fbc9df53e18a6e03929efc747018d4efe9df807ca7bb031c24b874727b721743f553d98f2620c43f753d78f560d029eac25705214f4e06387430e2a1e8e3d18340a7a301e4001816ea79f028419f93cd8e724f2e43787a4a793026429980e4a78f4f1406353c1a782031a3aec85d0eb94f163ae93c390ba1d1a9e0c749260605ba3d5c71f0f554efe0038496a77b024c9c9475990da1d629ddc065007a03c40cc93b980f24e5606393950e554e9e9d3878aa76f07f40b753b590da1e2a3b4c86f0ed14ece185830f012e0cc49d8c25b05bd1f9e43687e6a75f21bc3a253ad80aa02c23c8c11f030d1d7e3af884d0f214eae0b7807927531d649d3c86d0e554e963bd93a390de1d429d0c35d088d4e6e04b939aa5f7026497d539f8e3e1e4a9cec793018e1c7c3a5539b86620b6a0eec09503b9078604a81e0a733095c14741e1824e07829cbc33f018e1e8c9cac86d0e854e4e02980b0a6af151c28c47bd812a0782393c7270f7909969ab87be84c7098c13286dea72316449c7c8190dfa1c963928868a71b087c31c538b87da1b1c2fb538983020f329c3c6e70df14e160e781eca70720641b387250f660e029bec133037d1c8e37c932910c61c8c3e9937ca6874d0c3df538187024dfe43087af90e21eba9bac6e326e9207643187230fa6108a394c81d0e52217c37e537d8a8e1af49bdc33d08454de638a88070aa14dde37684930b5d4dd61b78394a6e704cc1c053718e4a20ec31c536f8d8e0e029b6c25d00691f3e39487cea6d720ec39287d508494da62b585f6a6cf089c21253658e521f3c2125363884a0ea49b0c7cf0f6f21cc3db535f902a21c441a535d844a10929adc56d0bed4d6637586fa8f631ec421287230fa54d5e43987aca6ab0d941c053538c1a1c1a9a8c5cb09264ac29a7c16b0751215e42b86c8a69b158435e534b8ee6205e4328816904f209c439876e8ecb1c943b2534990264d1e4398826a68b209c9a1c87310bd4d0639187bb07514cfe2fb86c91056219442b533d8b5e4cee409933990e6207299bc773266b21943d8533386c20d361a680e4a66300bc018865aa65f1bc42e7816b0b614cb619882d6a65718342708518a6531be4993c637264b218c4328836a6471714990c5690b1d4c7e00e803108fd4c762de85b702614c66382860f26314c6e38286112633091c1228207087d4c5e1c5812302b54b8e22c92e2a62b06b4989c11f02b54c461a0930f8f1621b43d1530d8a82084c2de8630a6170fd4383530981a203841225301a5e24c042e0530780e21282982c06b020a06e40435303909a1d7a980c6f325e14bfe06b80dd0069097612e825f0dbd4bf6038853b0941127e038853b093d4bee29e84eea5f3041410281b304854bde2a280e4a5eb184428e52f38a6e4bc61048630a5df041410281b304894bb60d692eb823e0572974c6110a41093606580d90491091e12680cd048d4b9e06f8248a5cb053413e8034a5c7026429d84e8a5c3191438352df8c7e1c1a96ec209048a190438352d38132114c96952db8a6a4b66038845109414b5e035853509414b560358109010d4b4e282853309d14b4629a849ea59f1bac2f386fca59b0ccc16d52cb84c20b5a420c87110814b2636792c78c221c1a962c6e90baa1bf20edc12f03b54b0e37586fca58315ec2be8034a57f0db41fe83eaa57b0984197829aa57715b42fa52b9a57217342e88e08a57338142f18e329ab34ae46ac85e31af54ae62e685d11ab94ade71c8e4b0b96384295ac4930979) (ReplayFast.packedGroup 6 0x84407254f78c86092a21bc4370e0d53d602c811f071e53ce0d8815aa9e3084c0c354ef8d222412a76c211065610c41da841ca9d71a9c34754e9835a090aa41c06d2905539e07494e5807201e2a71c31f27bd538610a841ca9bf184c38354dd86560854a3c54db842a4bdaa25c253059a512c13b54d98c6a153aa6bc44b0929535635480e4a9a7047c0c754d1831200c425354cfa7d61deaa66c4550905532e2a094aaa5ef0ce497b54c98a8216f425254c78ea61ceaa62d3ff045951b69fe87530eba51b403d542d81ee07a4020942ca9870d9c1f554c189fe028aa5fc6130b3d50b6172942ca97b18d411654bb8a6a1592a5cc3050e0d52de08194b58a2a02caa59c033090152c60b887590e9d52be2c68146a87705c4a1d81d28e37051c3aa871aa95b1144253545585ca00e4a2a54ab8b7a129aa54d3fd00f9529e2a192d8a94b1c743d64807907a201aa51c44b092d528617080b0a93f190c124549d823e061aa4dc05501fe526618280b0a7e70c4c9f9482190421b22a4bc11b03ee1cec39e875d0efe05bc115839d292b107c20e548da7fa01e2a44c1030a2602d2a42c451090551ee9eb8732a8ab0b34a2a8078a85b0284a1682cca8db051c2e28170a8c70434122445588ae115436f545d80f24ea49db54578f6e1eb2a29c31305c6094c9f9d3f30599512e3c3879aa79f03b402182ed279d51260868564879f0f3c0c4544581da1ce4050543f83324eda1e7c6f707910f1e1e386d7079d501617084f101694f669ec8496a7cb012c07e8086a7c70084a4653cf81164f3a9e8c08b27c54e76033939ca787019c9e153bb8dd6501297ec0eb27c91c560348714a5cb07e49dd52b788b24bf2439c15325c90b2e04782ca90e303d4a31486f862e4f42436c09128912196048946c90bb0c84a2e485ba5724ada42cc1f92911215e038947a90a707e4a25485183f250fa427c52728a52136045945680fb018c03e407980c601e203dc06300f50a3e033828e814b022c05240a78116029a166c08f0599074e04681d283ab02340ea449980d2126224bc069092d028604580a089a70244269449580d2125224ec0690939126e034849a852b019c14a429380ce0a4a0bbc06502ed05c6032817082e701940b9417580ca05d20b7c06502dd134604884d08147022c05142cf811e0b3a26ac09109a9212e0da94849093219442b484790ca211a40fc865103d1fd643287f48f7721943dd476390ca1d8a3b8c8710ee11c6642e871890472174411478790ba1e1a3a9c85d0ea520f643694448e2721b438947fb90da212a3ecc86d0ff51f5e3ec87d68f8f1f643e347b58fb21ed23bbc7d90eed20ee41e883a905b20f44164821907a208240cc83d10311fe641e87f88eeb20f43ba484390a221223fbc8510fed1c76439871c8a6321cc298481190e6210a3e6c7cd10211f963e687e4906320c4427478990621e22412c84d10491dfe426877e8e2f21bc38b47dd90de1f723c2c86f0f091b2642d86c8900b2164364471d90a61b22298c8050a61005e38e80168e371c6c00b47198e32005a38bc717002d1c4e389801688170fa40ff831d08154e660339398a76f046c03293b683a307dc0e8532d812e4cb298bc059262d4b4603892d089d3026427440b9812602e205ac09301690e5e371839687331b8c1cc44eb813213aa14dc06f05350b7e04b82de85af025c16b42d9812e0b6216dc09705b54b2e04b92ca85bb025c16e459f8dc2167a0c3c06d030d0636036818c831f01b40c740b3812602ca058c093016102de04980b6831701b40c5418980da06222d2c6e10b49168637085a08b3b1b842ce45a38dc2168a1cac6e307290e6e371839a87271b8c1c941db812a076a0ecc09503b1077e04a81de894701c425144a580e2129224fc459093d4af603792bca92701b410281b5030d1e46102806d035a1e420e8c08d022e078c0e854918cae00d2397c72f10ba1e9c1a253ef81e64fbaa1ac06d040a06cc0c353cba79607940f19068a797427c0f3910686870c5c07b83428f334f2c3cc543183fe50d4a18822aa91f03b4033825105da4c44147543583fe019c1d29434a5e7190c979434388420d0aa46c033050d201e40385528943008c01884a08f3b1cbc42e87a727a1129e03884a68edb1e743b647cb90621f2aa45c705087d200e3e688028ecf21b43b35421811603b4176804301411e4e00b94210f25522608a819302dd521e04a820f28f152160378205076e061aa41c20501c952060d785c0a8ff05fc2e05401a8020b3a966c097259951f602892d4810f01ac043429180ce0a423a4c5370d79031e3a480c6a8f7043c29a80e4a8f3043c9f053e3a7c602923aac84d0ea951de210822aa8eb023c9fd53798fce1caa3a1c0c726f21d0aa39c34b01c951c60da8242a8df151435e546d889e51229e1d3c3018d4e6618d9398a8d71fa43fec86f0ff951a604b832701c913b604c84eca8cf0d6407253c5821609123f5c0c7278a05c23a3c0c70e861d1c436885d0e561fac03d80070929518606387430e8e21b442e872b0fd6518424a44ef813213baa32c06f06520392a31c4b70a9d51760ff808d28b95186003807ca8bf0e949d5545d8236516e1d293faa8b30aa435e5457807202923a5c0c70e9620c442786a4a8ab4ff43cd54518a4a018c2279450a8a7018ca28c4b1092d)) (q (ReplayFast.packedGroup 6 0x1f0a4bdc6e32ab1254e8d681e921210bae0698029031e575c0c3816701aa04cc0d887912be60bac1fd841d0c3e57dc0ab895312f6515caf388d692f757d4985891492a7254c4c185e312f5254ea2b89630bc6254aafbd5f30052006caac816285d700a406981870362063caf895d705d6576c30f8a450bc627baafac69d130d0bae01480d3030e06c40c795d72bea073c0698029030e06c43c895d7035e064406b802d012a576c1758fef09664c1c8e755f5abb6187c47c85e311c91c863c8802901a6061c0d8818f13021c8447b55f38052006c37186e102c51c8639089ceabe3026404a857f0c0d57be47785d92bb50bae04c8093012e02548d291d1210e46fc7f784fd01d60bacaf6c03900f650dc42654578dd60db41c094570751285e50b85d91489296651485d914b125fe4bf85d9130557ae4e885d913920ff44bf49d193a20ff44c155db812e02548e9926507d24a02aecc6eb06da0ff49b155d791be034c014818f2bb6575caec557f87ea55faaecc61f2bb226c2af4c705088d57664e295d92bcf024c04a91d3218a079490055d781a600a40c395db2bae271411f879113625764af155e58d4e1af2af1c093012a4ea2aedc02901a6061c1f295daabc343c40f49088abbf078c0f29062abbb079c85055db932e034c014818f0c3e26c411295d7138a061c0d881b5012a576caec91acabb7024caed95d92141576e0f391092bb3178c4ce55d7938a265c4b9802901a6061c0c780d5083a575c3138720abaf034c014818f0192187c12450bba39642ec0f391388e43024caeb887b07fa1c844d7487ba17607948fb4721abae072c43d85a70132024c04484030c3e26c4112909723fa079c87f81af0b7a3fec90091fb01d2178c227852b0e421252aebc095234a472c11283fd0c3e26c29d4d14123a6079c862416fa75205baaeac0570169574e0c085770b3a1704ae8c54125b10bce3d782f30709573e13382690dbd51ae41488350c711356295844f093a51ac26a55cd80ce094438955cb8a5a113c336849c893719b424d55c982361faaae3c0ed01ee3eaaae2c25104e9570e33a82d8ab83042cadfc20701c956f608595bb84120392adcd289096e4a5aadbc543094956d619382f52b67096c16b55b1809e021a64fcf1b0d3a327aad7c9b9258549d693a8494a2af44ac3409156ab5b41b40ce9052ab5706540d19182ab53043407f906aab4f0c5418c9120ab4b1a04a2955a389ee028aad0c61f048d567e02c8160ab3b1a04269473981de010c39c559ba88e1542accd48d0e75496e91d925b01e614b43f554af809252baacbc09706620392acac0f300f11d4625c858d0ea201eaac9c6270f79564608a811b20a91d463a881468fd701943f5558f80ba00d2ac6c35507ea02b41855433889a112c93b479986260cfc3cc9432ab170c4c12982e305991ce627b82ed0e720292ac4c20b024e063aac3c54109494f1e0fc93c702e9561610683310839560e99a87d2ab0315a42e18590aaff0d3c223557d84fe0e4aabdc15707c20e52abcc60f0e0d55de307859c82cb04840ec415f82ca00740af5575a69607c2ab9c7711069121e324868a88fb11f40108486aae3040c05a556f80ae1434229847eaadb182c2bc859eaad7023404885f8aad315e42d155678d6a1a2aab2c3e10735558e1ae8444aac315dc2d0555f8b9a18e2aaec60f2ab715dc2cf555987e61c1aaabc36f072d554e3e193352831519e37b8181079529d62e3939094df205c3e14a63906a18da52bc7dd101128f641a8837102a218c2c886bf0df9240e1c086c10df917f64818a570c3e17f451e4a49868e519a2fec5fd1056218c53a86e90df5289e10681d894131abc07245fd920617f452b49d78dd21bf44dcd427084917f604680910c36187c5248a3d0ada17f24c4c14103e124c610b81ee9207298c4818989011a024434d8695141229bc30686130d4e292451387112a8620bc3e39552920726240468091011e240c4dc8a630d361a5434e8a0914de24c4353871107f60fbc3e28775105a552c2fc89d714924c2c27095558d9a1a2aaa9c08d011e0fec1f789b8aaa30d9c1f8554f84b60b62aa6c34f087d552e046808b2a9308940f749898de628f453a85cd0dea1b944c45547a6b6551c4154989931226e4046808f06da0fc43e1954790c61bf2aa2c5370ac60392aa1c56b0bf5550603387ef27b64e7c9ef800d052154fe048852d107954f604980ff01c954ee3828518aa73183430355378ce220164218804aa6b015c059553389da13bc22992e8a93f0434a4f5531892e4de403e552f8406076aa96c209021a4f82a95c7590e6d54a60f480a0a4eb4de403d509fa00249ec25c9272a00312b425992749f733ee480080e9213d3ee607880eb1f71549e02580b2aa4b0254311861b01ca548e01187bcaa43082c09381d8aa3f4bbc0d986170311076e30181daa99f0284a67822caa3b0f740c7551b84020e940b7545581e60c6c12b9454aa33071c0c3551784060762a65c45129954f5e9eb8760a9231964a4855158cb61b7aa89c0df0485544622e845b0dbd543e3f88494a803023c18e83e9280154360268086aa17184428c550984ea1e243b0443b88761c1aa83c535260d54162bb859caa07212441585f4aa03028434f80a2a9ff0944a2093a7051d53f61b78392a9f704049de54f980da) (q (ReplayFast.packedGroup 6 0x24c1f481cf139e10c421584c9058e257a264c099012a57c4303897f267628fc2b38a29131643c446342c7839e00a400d815b05c2024c01588b702720a1c5238271058b43e40f29058811300a400d815b10f60b1c16282c905d602245228a16811300a400d815b10f602640498089012a4d04458860f0c26468c847907120fe564403281f9032622fc4568897044604fc264897f116d132626284c9275d468e17282e903d2468c157919ca683024c04a905505ca0ba487682af21d1285e50b860d0d3e282a857c093012e42bc0f39122a677026404b80950c0e1b64349870f0885474643087af281d4216049809505d20b8c84250a3a1460b9491150958132024c2ae851c90f7025c43d909503ca079c87d509590f6024c04b905d03c6425250bca17120944062b58590a1bf0db48e8497f81320254305897e92b744048d0843321bd22c699d895b112e0504458495b827604e44ad533b911a235c09e88eea3a31bc40b591010751468686a905303ca435a880d0db07d243524c8c6f1269d10262b485c90b21101e4e28991081224340e78a51220218243058a5f145e101c1b6814107021ecc40c95810c4e290a880c9c5081224340e78a5113220db404c80952be2181c52185670af228bc87888cd07c225c40a083810f662064ac0861b14bd43c6378816b0b9204ec2d8933b0b2143262c890bb8702292e3da881a8813102448649d98126025c04a9081235e0b948d849d18126025c185497f8af2181a4bbc093012e0c32204c40912ee024c014801b012e02541f283df119a056c4b8813920aa43a417490ea92ef024c014801b012e02541f282af07be23340ad89710272415487682e521d5102649e8093012e25dc49e83f50126025c157830a880f0f7c4b842eb85d6264420386ef14ed101eaeb840905d6034c014818f121a26441b68627080e29424bbc34f061123e61fb88f888130bacaeb840913220ff44ef440981a600a40c782eb07f61bcc20487108e430fd452544098126025c3538a7b06ba1a6449e83f506150bae069802905d610241fd81870e420d74382948b036a110a48dc5e3123d21ee0498097012a420c8d081e921d51c864bf95d701a600a40c782eb081221ec1fd80c90c4e187c5228721049227440e7897707fa276434c891a92ef025c04a891512ee262c11282c9234125fe04982eb0e0a025c470c353061521ee3828093012e236c1fe88e114e225fa204c2eb081221ec85d497f92fe2342393c3a90e4e1bea85dca5921332344538c69d120129663828a4b8126025c4bf487b88120bac38295d70052034c0c3818f02ce189c43d81b10f22111c522835714965564afa89149497292c34c892693070db43758982942f073c5254881924e185c494487b85d61c1443d8880926729c434c89329103024c04b830b148a220449b869d14c9220634a8699125d21ee17580d32bae10244408a170052063c0b394ed086a29141b68099012621ecafc89530f72073c9e587c10c3e0fac33f8a590c16292a522c099012e53aa50bc7050126025cafa891512ff0d3c18548818052034c0c388810e0a06c43c88440910300a444094930126025485d487b8dd60ea2204c2eb2bae102443d897691f309fc186487b8e0a024c04b95f5122a0c2c186833d04da108c3e887af281e09fc4a1440985d61c14aeb81670126025c1b686eb081223841d487b90f761f043e992bf08460cf4173830b11a1102606980d5083a575c0148187031e032404984090e42185c1248881036221ec04a91ca9103024c04a89cf11011c8639088f888131bac1b6840782ce4d02175c0d30052063caf895d702ce0bacaad8409130223dc1b688f9080e0fec30f8a1712a71bacaf3440781a600a40c795f11302556c0c3897f0c3e291450b9099080e254a84cc093012e0fa485981e7225525fe049897f139e08fc50b914303ce43224e7d5df2202079c84c497f812602548ea90f12112285c0f4823f234d23e6aeb88f713021bac1b6816701aa034c049841d139e0ff4aec83a92bbe0fb43e087b88813034c014818f05d6556caeb80d50812107447c861f01a6032412495f291f300a4069818f11f225fc30f95ea92ff059c4bf81cf06da024c04a83ed21e242243e281e9105a57649b489c892ff1bac1b68099012e23bc470856b07fa0ea43dc87c110aa4afc324867d29dd23e6375836d02ce23e447083fd2bcd23e601481cf12a6524caf1440981a600a40c7861f08112206af091a68813034c014818f05d6556caeb816701260254af7949311f210244bf93a8881300a40b380d3031e556ca4988f9039e1024afb8095012e46fc049908707e60e6c371827f12520b9421d91c488131bac1b681cf02ce260c203c095005250d4a4980d3031e556c0c381910132024c04484070812578c2ec85e3110216f47f791d1210e43bc8e7803b01d201ec295939491f3236c47c88ef0bb257ecaedc3fb2bb557ee375836d2bcd57be0698029031e0bacaad95d72bde57ce46d897f039e254aaf7c0d30052063caad818702ce0f94af74953812602544a990f6abdf57cc1fd844107e657dcaf781cf2bf3024c04a91a5210e07a487755f7812a23e450f8963039e050487755f38dd60db4af9934111f157ce1b695590dd623bc2ec95e787521bf4393c72710d55566375836d2683073c4c1c3ed2682) (ReplayFast.packedGroup 6 0x243e0fc819102661ebc4878385070251041b2836b02dd243e4698965044a1a744a583f5121d22ae09995eb141a12ec42e854b01ba03640388f9d29da18c446488ab1166183437486ff0e0e218442f838d0f5e4ce444983810d8e16baaf9c19921c957c6038806d22ca065488255ef89c21a2aaf5ca0d096e12ec42e8071004e006495295e7abb6120a506c85d0a9601c403595e70bc6175c2f286350b9628345208a2b11923ffc30981bb2ab5579e42e806b00e2412aaf1c5790c61470612891c0abc3507437f485d895212c4257806b10ba410aa91c44f09a14ace0fe95c8a04b0364a9149b7804e0064241485d804e006424184b1095e15242a680dd01b60364037806d00d600947f1901f2bb618c4ab681651ff202340fe874b0d4e1c3c16f903d204a21741f48493136d1d2e037806b203e018482892b306461d2aaefc2bb0d79576e37993aeabb31ebc1bf488f911e1bfa7d5cfa91f823e940f28fbe9f533ea47d581e71fc93ea60f481e31f51531e05194c7028d575ea779032ab231ec4a0c5531802a0014a98513d892644f2aacc60d12f54d3e036806b269d53be25884b7250553b6038806d0962465c0cc920ca9535104395828d107950ee038806f00d612bc25d901aa56701c403590510cda412a950c07100da466495783a50cda4a8438792b2a86b01bc036806b203e45e40cc91eca7974f2ca1a8a330bca27aaa1ac5cf0ba627c29e5c8bb114e172c45953af80e201b42bb85c0a6c740e40cd8fd8a69f4d049a78fc500da01ac9b0c1931fb14d3e036934100d63fea9a0d3410332067c86e5341a1fe06548b1533f852a1d7c0bb533b81b2032c122495fa66a20da4abc95712bd4bfe46288a7092622ca948c06f00da0dbc1e648218dda20849bb528b80de01b420983c6a4c71cc43f684b1092a001c03d521d8dee54428e0c31527391c5638a8290a37b07f40ff9362a36f4d8421251af8db21b7413551a3889612ac24a517f97be17345f7515984a244be1918290a24f52a440550f18042009c016803325821682875c52509e6134423887df0ffd437e97f9306a193150c98350af88a613a2851c6f50e21425638c879b0599421618c80ed27bd200626986a31062200283fc1fd023605da838c0ff01613fde2c08f4b88c21b7a538c1ad0311285e30292e293b30c6c14a49cf8be2073c0ee8ff6935f08040bb49ab83fa046c0f1819328752696113898b93721bfa49bc9370f8926064c0898b151e04f45ea498b82720504589498195822da409d8d0892e7009c00c86470aba12024afc889115e0504449495792ae234c09e88ea92af04ec09c895692b701b40c4802901c9250e1b681cf267d24de41685f6904f17dc41381ee925f15dc494c6f70dbd249e35f86c121912496103959692470dcc0a8839892434a2c81d84ad2521247e91a92430d02492248cc4070126025c1a7827f0611132613f839a880f101c264891892374ce42d84407880e24f434e8a6c922b0fcc1c9491385da42c247ac7c307d9236e30890949187421c17491b2916f08fc223488d8132024c016801b11b5220636488190b1d101e20386990d3a2914532440781120bac48a888d124623441b686eb012600a400d8095116e24a420388c307e6244c4408163028208fc46fd0ff21de079483048c39252184446f48b78132025c2ec86fd10c2230c49088b710aa192434889370cf619f493148b7813202542b3856b2a72249a446c91501122232447c8610f5e5062446c8d112fe249c1b681cf111e21843e083ed111a576a447c6eb0dfa223648d89290c3e24942e8891e880f230c490408985d6101c04488b70e42223448a48819226223c1b680290036025c04a892302c2178409e83810f5a1ecc3da87b7103221ac86f8591259e24942b58880911b0f7c48983e5111e0db4375888d1246178409e88d6911b25fc49383df12260f94447836d012a23444468139039e0e0486a87b502d621ac49292cf2aba24a246fc099012600b400d88c30e0e248437088db8906147a46bc381118f1ed443586fc91871a6c49748bf87ea274245bc0890e422462456c36502720e02446c02900360b1e1f283df02b502262038089058e25ca264c69d13690b1e375802900360f941ef88a312920d940ad88df02720e043d687b30f6a4ce440c886b259e26c416389a512fe26bcaae89ab0baa05ac2b685b0858f17842c884090ad626ac30b89ae81130f7c1f2840705d6034c06480290036056c044843d086610e412282c7099222349a088b111371b84abc488d8052006c0ad8093039e0fa4446906305ca44ba264c0d30192091421c8433087a00a400d815b012e02542648943113604e47a590eb039e260443dc6090e0d1326014801b02b6024c04b80950992073c857888d20ba0bb443d488d916225fc45b813912bd21ee4ad9127221a0e9414f91168993420c8ac91bd23820e9417691b7053e46ba163c093012e025446d88d706da0b1c26483f1210646f43e182ed266a503a264c2e1003600ac842828713b10b1e44680d30192091430f88f50baa05ac26483e9058d132604b917e858f235c17080930036025c0158287120209c4851921c811329c401483e500360f7c0ad82e105d6024c015809510f602249a091a320e241fc0c98897050e230c138908081130f941ef80890052006c0ad887b0592)))) (q (q (ReplayFast.packedGroup 6 0x220e4af8883023a29542498fce92bf047452d806b143617744af89b712c2410a4afc11d14b6286c2ee8883095a286c7dc86fe9107047452d80711106257c50d85dd254a25862368a5292bf01c4035895f223e412a4afc88301ba03640658071223e4a9425b92af0aca184c8764883823a220c49a807100da01ac4b08547136e3f0c88f904b251e465c15b80f512be0aec93d831521ce4834a7681f925ca517c294929f0e1e4ac24b0c0270032120c08e893514b657d4883851108ca01c4370911f251e12f43f987f70e0e1ebc433838d0df225843608380a23f047452d85d11f9d446643087af26a9441e52d8071255e17742e88a1b1f9f576c5194fc380e201bc929943b24a1257e91884bb245d24d649a807100d63f244af914d0976453a7dcc861102a165a4afc06b00e224d47e4806d21c2032c00c895f0c86453c0df819d097245147e188b30b8a22bcab690251f723f1e28980b29f7301c487a8fb922093f0e03580711f9201b4870914f033a190c0df9105004e0064aae861708fe409428990f51f733f0c833495f823a24d42a3806b00e23f2406e80cb14b615945298a5512be12e42ee85d1228a286c51985112ab5257e52d86e70df2219c42f87f7267212f4232846d1436184c2d185670aee4ddc519493592be12cc2568fc71f9e3ee449a4fcf89663f2e25891549f8f257c25684b309623f1c8aa806d00d6190c8729109037e066497f4fc7aaba185c8aa806b00da009c00c86432292439488481bf08fe0664289902520da43dc7e1c1e51111257e08e806b12be3f1c7e78fc31f953f3e036806b220e06fa7e1c06b00de3f0c35a8fcf0cda29527e3c06b223212ac7e3911d117617a452d511daaba26da88cc06b1f99257e035895f22324f2c7e6511980d601b47de91071f82442c7e651178df2445638e885ea217066c2d688b2a20f190c7e5cfcd095e3f2a4afc06b00da3ef408e895f1f823f3425785ad1f96190c519495f80d601b410b81be823b01ac319811d2bd6257c7e650fd8fda4f6c98193df001605c24afd5eb0c660474038806b12be412a539c97b02b5257e08e885d14e6257c0359039200a43f499d495f8bc6175c2f285cb119228ac5208157275e25b437b898d0c76257c9aa50fd83764012871c6d90da61702539c0dd01960474539856500d6008c00c90e321f61b84309870702b60e341f990390bc643f287dc02300320572871c11d14e61ad442e90fb21c6178c2eb8a2aa1c701bc0359051203e19b487150fb80da01ac10b81c501ba032c2b2885d0c260f9487d846521fa178c37f84c10ff31fe443450fd921208944ed50fb81ba0364876c59d0aee578a539c85d00d657ac827490f811a4bf208ec85d121e12cca63811c910b0c84a2f47f5857649f2335d2a10521047648784b3095a1fd4afd885d004e00645398493023a2904af38665a5521ad4955411d8a5e1a8444284b3095a0374065806f092619b4332866b1ef2496492685650d76144428287072476495c1c6831912da0474464933b28690476037923b01e601b48bc8061032206ec8f681f9278e496c1b2811d294a0e02487d5eb2bf61fd442e80d9019601c495786b50d764ac493d94c721da243c90650ed80e201bc92980f3064601b48cb80db01b206640fc88511192517c1ce83e5083a4a7a873c1bb2675438ea638a72a1b31ebc1c247f5abf6217406e80cb00e243648a685650fea178c2eb85cb1456290486dc6132ab51fd686d94c714d218dc41b87f50cc212f286dc0712229436642e84ad09663ee449a91549f73009c00c86e109063d3a49ac0dd0196159435a893500de44748a5866d064614bc27880db004a3ee48a3844f100219d434082df22513ee6037911d0d7644c4079914b064613c406d80250a0e142438390650116436416b912905ca4f54a15884c926b13c435d85050a261444383893522a2036c01280910a56436416b8fb92676064489a906d22ae515489550d981b2032c030802305c20fd40ec824921b243f482f913721da00e419192fca1b301b403080f3062a4f4c1a087a527d62134842d05703f2414a49ac0d9019601bc03680610046446486c911f20b603ccad3852b007224d417083f527a2076412481fd03f2467a49ac06f2242447c06d802505ae1a3c88b82e50d0224d27dcc06d00c23ee487391372216454c83780f3062a06640fc80910a5600e49dc4fb980da01ac030852f21b63ee488390e3226641a40cc81f9011600e484250db8cda0c8c29780db00da01840128091089e200433a868105b2436c82e912321f600e4074819903f2421603c93fd210957ee42e80dd01b6032c038806f004a57ac923928f252e12b42b286b5251213c494c85050a5e0c8c3369295089e200433a868105be4992af5c5e30bae172c51595db1481531e99386fe915712b4943485d80e201ac42e88ab206612ec9475115856e4452506c1e9298d22ae50695eb10ba22acafd508da11a46ac0f3909ca11b07a40f1908cabf712dc25d80dd01b201c40138019254a57e631895f7aada120a455c0d9019622ac487c1bb048922ae50684bb10ba153403888ab241a243caf580dd01b2283425d863110ba01c425b92a52bea18347ce8706921f01c40369197071a243aafac02700321202487c90f10c21bfc4848a69044a1a744ed83f51271259636386c10b5d) (q (ReplayFast.packedGroup 6 0x32c2b284f1033e03c401d81e9142a1ceca36925290df03740658fdf0aca13c4053811d033e01c403791c30d7621bc9209239056e44a2437c6bb033e03c401d80db01b201c4036806100f21cac39687330eb24fac3d58a1520f642dc42c886f062a0d141ce9495218d470e06e80cb1fbe1594053811d033e03c401d80190a26142403c872b0e661eaca4c80cb0032470c927c3530161470e078803b00e201bc03086b5238649cc9279255063254fa939c0f10196006418a925ba9420d028e1c07124ee0244038806f00da48e48c09273244e0454a1995cc9fbf029c08e819f01e200ec7ef91b5a91a1df27efc633014e04740cf80f101b201c4011822d1fbe411e0ec908c9fbf067c03880cb003202cc28985091fbe411c7c892dea08f032c00c80b30a261844099806d00d606fc2d288af08da23027efc0cb003202c40f1819f01e200ec06c807100de01b4030802305fa0c140ec91d9236a470c8eb91bb22be1134a2081151f6e1cb2053c07100d60474819929d014e412a50ac1e914293ede04782570e2d285607580a293431bdc1e840a780d601c40368fdf004e00640cb89a10b16175c2c685dd207e11fc50a80a70c22296a50ac06b00e201b47ef81970266036401181bf286a22cc45d8ff30c2e1ef2053c06b00e23ccc383806b00e203640118439255a4aac035807100da3f7c08a81710eb64e8c9f58027003211fc278806f2036032c04680a71f6e55bc28980b1208e412417e83030a4a40ac92d80fb2b91029e08a804103ce029c0a282e106f60fe24d0c06b00e204cc06c8023145626843de8ff2934301ac038806d1fbe065c0998a2b278e3edc0658019016650ec4d08a31039e269a4d0d0db142a073c4d0543b91e2436c475543580d601c40368fdf032e04cc7ff81bf03c622229e3c06b00e201b47ef8115204a3fcc0fe94b1279528aeab68a110c2e286e50d85e314554a760358071253a412c2e893c6a79701040f38146a78f01ac03892fd1fe6186c5268909039e270297fc1470ea61daa97ec0d900460762956c06b00e201b47ef80d9004607f4955c1d91fe5406601380190c1e4062950c04101d6283294ec06b00e244c482547f98df21fe425f52838c2615dc2d1525b862a0c6c8105257874a214291dc1992433531403c520585da02928eec39d2785467e128828ea2af0b2495f51538e4a1bfa8a8c81b0f6a0e128a6d14b206612e4941514b896612ac81851458dd21bf289bc0f3062a20f43f5872b000601e2899ca332263172c2e88a5a946728cc2f18a40a1fb0aec7fec6bb1f6b01c47fe8935926a12cc4b9c4b1252d24d6947888389764a323f9cf9d09723e4208ec93511063ed408e84b1095a12cc4b987f30d760aec94b505185764a224b9d0510c7e4aa23f9cfb5023a12cc258893511061fcc4b9929721fa191a4b9c8831f6a04743f984b3095a036c06c806f00da190c4b992072512464c926900101e206640fc8851062a517c1ce929d08561072873c257273925ce87395f48fe712b4259870712c23e5a08ec93511063ed4038811d0fe612e425d92a3251a3e6c89847f380e24a3c9578f9d096e44c4952427586364f5208ecfb500da01c44b991971106190c906819901e24a3c08e8275254a00fc03c806d00e2465c321920d03f20664078806f24a6037406d80d901960184013872b0e621dfc1168231057649ec18a8421253e1c3c30d952525624774a9f81e5255a434428484e884eb01b40388973232e220c7da8643241a0664078806f24a64a3c2a38465056e12f491887f3007a0944a2087af0e5a1e1415d927b10a24d54177827492e7220c7da8071097225cc941855d2be925ce7da84b91106190c31f9133226e25cc8a251478dee574a8a2c64301b60364038806f00da480c8c8924b10a20e941ce841d253544de038806f00da25cc901919124963e4442883a50e0e10ac94d51338d7601c44b9909ea25303cc038806f243242a401e82ed2b32213288fc20128bd3ed6441893500e201ac7da8ffd2252412c82484b5207e01ac03890511e66447a894cffd00d644a479c904f0952410c898d051223d44a67fe806b095e12ac820905100d63cdc88fc6470e0e43f60dd802300320e340ad5051804e00642cd90198c2211fa7fec07100d640cc81c84af206d3ed6441807100da01ac3218fb520663f6481c8ffb038a187c8854fb5910624d408e90e720a201c40358ffd2bea44847db84ab1f693ff6828807100de01ac01380191ffa406c255848120313ff68288027003212047fe504586821e143d2502985da4f4a7fec6430c7e01c4035911f0d761ad43838ffd071a40a481f866d208940a6038806b095644a48154ffda23e190c31f807100d61aec35a8707071a3ff481484ab20553ff604d808b00e201b40358061062a571c894903f1fba3ff482285ad033607e429787eb21fa004c24e512980d6026cae3807100da12ac0228fdf1ffe066c0fc9129299e0bb415b900ea2530364038806b004600640f281631fe6076cabb50518c8601c4036806b20963f8c80281f922423eec04580eb0d6a4144297874aa243032c00c80b2a23f01c40358f391e6612ac798510787ca056a876c19b03f208c2873c55d11053f3e3758fb9a7e24d5252ac2e505da401a529c2e92041258601380190dc2120a463c8c72831257e90184b12409) (ReplayFast.packedGroup 6 0x436c50d85d70bba296a3a5c1970b5a04cc036806b037e22cc43786170e963f1c812885c90df22ec2f188c890bb01ac7d488888e9722cc0999561115e17744644491823a029c099806d00d621bc43c81bf0e961244462474b90de01ac08e813300da21e40df8875200a0a2c3a5885c90ff07a4444485d80d60474099806d037e029c82784a910ba410c45d90190c8d1d2e0fc806b057640bc07b86b50e9521e6437828b014e0474035887f209e12a42939043126a21e449f895f022a01ac03093c1011602447dd904d0a1a44824afc06b03fa4bf47fc487980d6029c43f904f10f2149c037901f01b6036406583a5207a1c3ca928ff9011a43f40fe902f01f61d2a43cc28b014e21fc08e811510de01ac827852710f2093249ac06f00d6407c18a8934927f01ac07d8935857640ba43cc06f00d6407c030843d086640bc81e831501f60e9410093c110ea0f6c43c487f80d63ce4037901f0516047406e80cb0c8615944b08433087240f499d8707074a0f6c1f0861312fa23640a0893e90df01ac14580a7023a036406581910326401443790430952413c1218133267619142d28f4490df01ac08e8193200a064406c80cb10de09121e8c6d50dba0f42437c11d051601ac0c990051e72406443784390e0d21be035811d0322064c80287f381b2032c121428b823a01ac14587f3032a065c81c47f3814e01b40358fd90966462a145cfb500d60a2c05387f3229640e23f9c11d00d601b41458fd9022a029c7e38fb300821fcc2788505206a14ac227887f0eb621bc0fe92fd1fdd21fe045806f00d6405c06d8061004a1ff49f587171f6e134c12890230cea402c16c82e105ea0294076902690df0a2c035811d00da3f64053811502e216b481c48598eba05c23f9c11d0266037406580270032159423f955d0c8601ac036828b1fb2029c08e8133037a3fec885903885170a2c07980e9014e12c42568ffd24da49a47e390b48517047401d80791f6a1fcc145806b023a04cc036887e85171cac3ac872d023a00ec05384b3026601bc036806b00c206f443a886f2402462c92390a910b207e408a92950a56113c145486f80d60474099806d037a21d439587590e5a029c258803b00de01848ff9189248a21640fc811502e21234247828b8e2e0a2c41e47f3814e12b4037923f09624a1c39987ab0e561fec9da80db00e201ac01286b50d762484934852f0cda0c641a093d50d460b84ae19260814f029c08e806d00e21fcc437806b026624d443fc1c30c864cea3f9c0a7023a01c4036802700320aec3f9887f2b5649ec25d9279090201c47e390b701d200ec278895f0e5a01e24afc0e900e201b48c0806f247200ec01193eb01460adc0f39227238e3d64a7f8a27074a49c243fc7f310de047405380f320f6065443f8fc71f860c549f787330f56257a854c0270032427e28292d32ada11fa43fd07b032a03cc01d8071213e3f0c9f7872b0e5a1d649f582b710fe433c25d90d090ff009c00c887f09e2120284fc027003212042788115032a03cc01d807101b201e4395872d0eb24fac15b91292a3621fc8638433293d21fe0388025014a481417082e510fe4cb490f507b81e600ec038806d232e12ec0d1919500f21cb49f58fc720f657d427880a505da0adc8b84fc7819600647e3509d85da094418a93cf208e107c39d87870f1e5714147837b073a0f9a823c2ed014121fe038806d22e248b408a951a8fe721bc05380710fe621fa7a2c23f07be255a3f9c0710fe60aec4b08433087201c406c80cb00de01b497082450322427c0799047097246449258f452535411e079807100de01b48cb9253253e3d1618a911e92c3190c126487f90fe12ec25c92a290ff4a9425b92ae90df01c443791fb10fe0aec8f9487f823a01c443791fb014e0364011887f208e0474053886f00e204ccaf8806f23d64fbc39987ab062a03cc4afc0cb0032496a43fc07100da459408a81332be201bc8f593ef0e561cb49d193eb01e600ec0a3858b12be482c4b0920308d2119c051909d056e4794ae6809110fe1424904496180e2009c00c847f09e2144c051909c92bf01c401380190a8e12dc241895e90df029c038806d10de3d144b090a903f2465425d9196a153029c08e819f01e200ec038806f00da42a4928919524f204549f7872b24761d64319885322624aba854c0a7023a067c078803b10ba48624b0cf45014e03c408e803b00e201b4854885d057625848c3485d8c662172854c86f00e20aec9464f4590de047406c80710046078c7a281d923b53f7e10c833e9e8b008c06c811d014e12dc0ec8f449eef183428e4f5980e2008c18a8321144e49c27a2c1e3033e03c403880cb00de01b40308019211a46ec8e7915f23ae02cc0fc850d23b20aec0488525238e28369f78315272925860fc923a91fb1ba4394c7290b5d23ae078923a90df0364038806d004621bc0fc81f703b2457a437c0a7023a067c078803b01ba0364065807100463f7c2b284f110de3ddc85489610e0e184c30685110f7a423447588fd01b60364038806d219646448eb8a15022a525c39d929b0eba546a4b0c07100da25847ac8f911e8a04540f48a0d11fb11b447e50a981ba032c2b280710a2614543f987069eef03740658565014e01c408e806f1eee45dc85491c38a2a1c1a8bbc06d00e201bc8bb811501ba))) (q (ReplayFast.packedGroup 6 0x5716136837eab8713ac92dc53324b5570667d86971a594dbe9b78594ab731a6c70f55ab8b8e177473e4ec38d363b0aad3c69b1795566634b8ebeaadf55bcacacd2d0d3633faac9c6951dd955ee34a8697179155be34b869519f554c62b585691dcd54a62e38bdcaa4f0d94a0955258de61b7aa8fd41907020d946a0551b844a087459551ff87ea47faa8cc2f70d794bde97b86fca6ff4dfc37f5199a3322e9aa76d4e91d1617a459554e98bc6179c58054cf89de156429054c7844a2a4a992c639264a1be2a62c22528d553061ec83c6a96f218c37d54b58bc6174477854b1844a52961fe95aea94301844ff49c780c2271aa4fc06113f9298e4148a62a93300c40108160a91b523477254978b0200d2a46c6951dbd50e6a1c86f8a8ab0d4c187543b8aba4e02a1aca490d7950ce32786e7023950b629f833305be00cc277542b8bb21774747541f86ca52949aa540184160782894c6fd10c21ebc40a9128a7df4aec9a49580a7ab504c37f53cb9fee13ba9e3c22503e545962ed9164a7030d4c35e533b8b9a178c73452f7a1b22182965c5830dbd4ab602e8482a5574d54ac18428a53f0ae4088529d81f61d0a8f9c56923e54a6eadc9038a4f31a5471452778d2a3912419d347106549ce09d941ea4e31b2c38352638d2a348a930c55924b714fc35e4a758ad229d292acfa9038948ee02c830ea47318f4916d3250dfd4866aa88265281d4826327871ca40b1bb4424520388da4c8a8ffc34f061d47ce0a08a758dd229d28f5c5c723c9446688c92c2a3cb0d940a093812585476e1ab86bca3af04f40a08a8ca38f175c2ec8bbea377175c2ec8e96a337175c2ec8e9aa333087c5775197966e1a5459e519580c2238a8a8d1510b2d464603089e6a31308940f651798d2a38b28bbc261065e0b7a8b8c5d70bb2170c73f51658bae170c57d514b8d2a2602899c281061d44c61a8830ea25f3b5434a8ed6a2534dbc2c851219a5e1a5469a511f8d2a336288ec06112a144562eb85d919e120062968800934b179c4d2510b81d6533a87ec2132a3143ae0ff94009f8701247e1487581ee21d2867c0f524c5432e22690eaa18f03ec1a250b7840a547a855c31328593d163748f449463024c51850a9822e4f2a850c043240924be370892ea13b00f4ae2449b8a5e126a848c0ef298141f619595c0a0f70104a9442cb863a0b2a436c52d10d9219629588648cd7083c3354a1580822852828c611111929c61028a70a09b03ccae3504787e655ea81ec103016540d6104949ea04b03fca5a484d81d221320edc20f03b5406602994b6a0170cbc96549b39ffa26ca800c66d0e293ff6046808f2aa13f862a2833301c93f7699b83808e4b1c949624409827a10227e3c41321453f0e2c6814a8e8f1d1c000800f24e93ede37987109f6b1b741e64fa9831a534c0e34fa7820602da7acc2e306851c56a98871493b3095c4ec4f458b8e15a42d94a5b82822ad42ee8ac694af2a1c54185dd152929363fd95dd23592906307859e946733ac7378141177128c603580fd25ed28ae3af817494370944190828e941b03f4a9349cf809a047c0d7815c934f083c0b2497d88a24b424b0c20d076a049cac9818e92bf081407f94e8927f195c26f868a926b00ecaca48f184b20a6a462c7850f1922ee02b80b090ff12d427f804501de149c225887f23461fa49ed87dd101611c42ed854e90ff12d427f804501de17242e7847114ae153a43cc051010d11fe98582428517192c08ed1150df5029e336912e80c30374065806f00da0474053828b00c211fc259803b095a12c48bc919323323f1c15d907d230603a443c85650d6a13c48cd866d056e45cc902942b22b121e6036806f00c2029c08e828b08fe12cc8bc806b0962466425691930576460c7e3907d01d200ec0998643037e459c15b81e9213a45ca23fc06d00d604cc7f184af09563f847ee8fc71f4e11fc036806b1fc604cc32181bf1fa6068443f447f88fe44ca43ac1e9208d21be39d878704ed217630985a28feb15ac2c746a5903a1bfa335c6050f7919960fc80f70fd512461ce95848527022c04890aa80c3029c24884b10966018408e828b0fea01bc92c819501e64fbc18a872b276a0adc91994ff04a219aa030c665023a12440ca813300da01ac35281bf00c2187c4594061823a12440ca80a700d604cc03686a5037e21d425684b300de01842478293249a4144903900101e207e45064293814e123c249811d09220654035813300da1a940df887509660a2c03780611f8e217485091ed01d20aec8fa93ef062a1cac9da883d02da0a4a42ec19525fa01ac099806d037e22243fdc1e903c64242352c6430ccb217408e8491032a029c25884ad096601bc35d886f2002493433293ef062a14bc336872b0ff61a92437c0dd019621742b2811d0266036428889b72ada556c318485d8922029c25884ad09664aa442e95db136d21760538491096212cc25692a9023a04cc06e80d9004e0064afc474b907618f2248c0a7023a04cc0358491095e12ac2d6874b208221bc519847f804e006442e95db08fd21be0538491095e1d2c2d6886f00d603645208617121229344e789c090df029c24884ab095e01ac3a59041023a16b409985dd1456447406c806b146223c44e789a68e97047424880a70b5a04cc3a5864301ba032c2b28a3310bb) (q (ReplayFast.packedGroup 6 0x5c52494c92924be42e41749228925324a417182ed216524a685282e52441200622786810cda20022bfc57f12515c76193832d0d195c6e19382d6ad170334b455719a4564314176926e8417082c0c45091808a4242b8bc20b024e061ab8ac45300695c4e229925b09d15c0eb818db90bba375ab81c5d92e0557ce7f191092be63f32b88c11502e13f8eb2b8fe3033e459ab2bc193032a40126c2d6571b095c3e2ac86bcae1b0cc416f570badfa306a22fc45f09d159961e683c9042206226abd6650bc6355a3d8c7b106fd5c262a09306ae0f0dbc49443cf879e0f1ab5dc17b037d5896b5d96251da5357692d84ec9aaf355c6ae85d91ac55c1608a81f90fd5597e87e81bcacb7597cb2d57038bc636cab80c3cd2dff04ac36f56fd99960b2469a52cb8dee4b2ab7dc6910d560b5ab7ccc5b0bb23152b7bc7f5190d5bd61b8837300695bb61ba96eca913015ca4456f398c232542eb8c7cade3084c0e256ef82f606f2b76c37700695bae29b8564ad1b5a3457c85e71cd95a362f085d915fd44de0339136acdf152c31e5663acde598cb468ed8add31bdc2c183770dbd5b9e6f98ddd2dcb175c6e053898dee4e22b71c181078d5b8636e83c8acdb59b46bc5667acce384471785d71c95599eb3385dd0bb238228b2d28124de10849004e77a2ca39da3a3c0690e8d5b7e09181250dbd5b5e1bb83c8adab0d9c1b28d3e9d8b095c8754b199d8a171c2f08b18ada75b5c2e385e1163d3b1658785d51d891726b6a96d30bbe172473f44d7a5ea54cc26b92faadbb5b742ee85e1153d5b7662a85e915455b6eb6d85dd0bc22c0ab6dce710bd22c52b6cc5dd0bd22c32b6bcecb0baa2c52ad5d5ab1ce21744765437d86fa1652b6acecd162e174c73956d3960a171459056d1a9e21702b67c29707995b3622884a2ad970f7c9d056c982d6462ab63c64d26ad5b16b568392ad8715ac2b48e30ad7b11bcb5e56c185460f32b5fc55d2c095af62368e66ac5715acb1549398d3a24e2b5dc56b0ada3b32b5cc69d19195ade2af855701c95ad62e68ec8ad671a6c67b56b1a666111ab57c4790b452c9e34a8b2698e317342ec8c709237246c42f55478b9a551ab56c27b050600d2b55c3e52741587637b961cad531a6472756a799361a6478e561fa68e4da2650c69d0d2a32829abc6eb2c3d205e5319357102d5a96b3f87acad471bc41b286c8ad430d9409e8380ad3f0d943788848ad3b192c42a569b8bae11b43fa56998c9e325aac1d367103f560c1c045b182d61bc42b6935b103e16c2b4bc53d0c615a5629f8ebd09dd5a4e0198588902f205c9b4569188aa1202b47d511094d42ee09e90baacf7014c0b04e77acf639a42e78af896372c6c73b85c915fd5a362f28e72aa8f1ba4aa3535788ca4d5ab45c0e10ac95a2607183332d0f3edc31856858256062a2c0c5812a495a0e29e84ecad03160436f567fa68e17dab3ec2270c712c6e2e285df163559ee2e585e51619205e41588170fe94cbe2b6932eacf314f4275567788d24c8ab3ac5470c6d482640986e7241158761ee93888e371784b0e44738e261f6c23945758ae615d438d56738dd64e3c3fa49a183022682b37d66f2cc559c62ec85dd0bc22bfab37c5db0bbe3a42b36cd930bae358ab35c3650dd60e9ab33d6671c4d59a6782856b1db1445688a8cf11a52175c6865115acd244542f18ce2acd333a42ee8d06accf178c70156659ae617746ae566396622c142eb8b16a67701844535171acca45c499d9662accb59a4b339664acd33b1c76c85d11cd9599e2e385dd1ced599674885c51de5598e76685cb1ce559862e68ce494c7298c9ad565f8bce17342f18afaacbb15dca92565bacb617542f48e76acb72bfc2e88b1aacb3034431854cfa99e147ab2bc56d1af559560718630aca7051c9d2822caca3152c2f18636a6e7159c36393728a87150c253564f8266235a9b9d3730b4559363e884288b5f16bc40fc81f10554dfe9bf8384ac971a6c6b656499d561a6c77b5647844a18e2b22c8ad1559590e2e685e31cf9313e34e8c4eac830d2c160563f8a9618dab1ec5d11dd93f761b281391fba07c2b1dc60b0af21674ab6963988a658de02d8480ac6b15e4305859cac67193cb0c56318d2e35a2b17c6971d5158b602e80590b4558ae2b68c70903b207437d56298d3633cab13cf112bea2fe2b12c5691dd5588e09e8590ac43175c236858eac3714ccb0d561f86ca445ab0ec13d124d586e2ae84ecac33124c2e896190df92046408885eac33219c421866eac1b1a54b06561786ca1bbc38e4c198d3a3062b0ac6e719694dee1fd937aac27584cb0a869d1db9585634c961398ee1a5463d5609ac121a54b075609ac122fe2b08c13d1505549ea9392c2ac1f1a745a9560d8d323132b05c6952c131a645a856078d3a3282b02c35d0d79580eaff960198321a74696547386be51caaffc6950d323052afcd5f918f957f637386faabf71a8435e40b980aa02e2afcc2711e970d941bf4ebd88be3d2a636c5c70bb23bb2635cc6b1d7a1a7434d8c6c9d7b326434f8ebc98d71a5c34a869918d557d62ec95f18282249aaf5c055016557161b295c4abcf3a9434d8edcabc71a5c34a8ea2abbb0cf418351298bb2249e4939128aba71a5c34a8eb4ab4f569c5fc55b9ab72393aae4c6970d2a3afaae3c6970d2a386a230c4610cb5) (ReplayFast.packedGroup 6 0x3acbe981e5042e468437089a726161c1c20f86330bde0fec0fd82310f021eac41197eb088a3fb417282ed1fd63f9c80594f51fd23f44a6083e5074a2b2abf5c6e12fd55fbe227852b092d208e41197eb886e3fba411c3431fd917be7f8842b1fdd027630797d323421b844d3897b26161c1c20f86330b1602744d381e50136085c20f85ef2f6606c49ff45ef832203ac10b841f0bde208c412877d0e6243b411881fb2fd606c47f797ed807201eabf5c1c50856457204ec05b03ca03ac0ad802f023e4ffc04e97e9834a066c7e8409d8b162a7c55a85ef013a2094bd48b010e6209c403d8fe6a7ff03ac7fc9161007207e40cc93ff046146868d08a40afcf2bdc04f8a9ea343085c07597d32fca55740f481e50136107c319857d03b63efc87b8039034a01ec398877f21da08c48d081f503115f96aae860f038e06fc2cf83db04265f8e095818eafc3085c85d57d9803a5f62befc36d07d95f7610781d8afb7084c0c657d3842e183cbe981090c8d1e6612982e30f31497608a925cafb300c424057d7806600c4beb525d83f2064c0f4804124ba08c2bebc37908a95f560c99060afa7183c10b97d10c8e0f94035956307ca14dcabf973f0e1e3f1c203527fa4820e9493f57d1a8fa191abe7c7e50e815f365f88a91044e2ea2a5ec0f92979082e093820aa627013498957cb831a062c066801d010d5f26aa08497001f003cbe3c0152739536625794d8af8b019403383aaaf870fd41a78306af834f9416057bf87ea5ef61f2940caf771384a9c57b983625ede08f818aaf6b08440c657b3a18a4804bd8c1e903ca45044d391d2af5f06040e2547b81e651ec03e57ada81e30cabd5c5250aa15ea602e8286af4f5bd401a814d07295e9629e84e8af435e8455485d915455e8e63e8c950bb62ababd0c5e70bc231d2402c8050cdd5e7e16194c2af3b496c354868aaf371c142cf5799846a5e5e2088444af270fccbc9579587a64dd2bc9c3d329f95e461fa835708855e3e1b6954907fa1dbc9fb83ec88770914121861108755e3607d8550a89b018ca2657218076045c0f180f103a65c8403d578b8a4e16b48d153e1821201ac10a93e0af1314ac2278494aeff045c0fb81d285b70b6c16b82690d15593e093866a8ea300ec3a8537d885e1c1a9b8c44b09561634238534f820614cc28480b3004213a28b9d78b0fa12636353868c81bb0374bbf48c1833245ca06ec0dd223a0d94378806113e25284453978311c5227e92383a525012266079807c81bb27c406e80d9019618c444c824b113e01b403585cf1fc644742e788c113b6270446cc227283223269b887b29183173c96288d310d220ecb3e8992913327c44ba8899131a173c962886910764e3446c489f91262324460889e92eb0f6494548d38dd2231a460c5cd0dd24514463886102661ebc40a956d281e22bc9908661118122264f8888929421734379977e91132224a5048a587fa5e12444c6f513e21b9437e886910762294b2388d313e21b94452978911121bf4434883b2c8e01b4035824d11b206fc1b2964e914b2224bc486e500da01ac4a5897506ca09349be88d691131bd437289f12f121bf4434883b01960364125934f114a591c444534f87ce008c00c815b269d5e2e3e09784af13528437989f12f121c2437286fd10d220ec31b85472c095e264f885cd2efd5e1e0a09354af0b0d9c1f657838bce5d12bc0d34307d95dfe03089ea9237246c8a2422b81e208ac9ffd3ff00f55df63e083eaaef7184c2ce57798bc650749c357778bb24c92bbac0230032058abb9c3e503895dc60a08596aedf1bdc1ea9290aedb1b6c36983ccaed70d9c38e49f180c227c2bb4c60b0e0d5d9e1b683fd074d586e059830eaa67586ca99576587ee0dbc1eb83948f2709443c98a1a90eb010443a50c78632431a93ac19324e95b2e1f996caa85b1a1ca164a31842a28c2850c0ed214141ee075907a94e3047c53854a980ce52a2a36c19728d94f0603293c0a37b07dc8de4a5b8276296ab26c2fb050d4f6633693d9014d49d60fc9710a19f12dc01f807a90a7066486784b12606214c009800324e94ace04692b285e70bc4179964ca177183c323440988120d9c85d531f80b64c7c0ae5763843a4d2abb0c27f061d55f61fb957c9b1336246ce575f8ada5d760e785f6a68b09b416183089b13187c5c18d450c3636046c486e90ada073c37d93450bed5d6e0a09418aeb30fdc3835757a6661af2baac18f06e60e52ba9c1e309e6483aba8d385266f4cdca0c574f84825cfaba6c6430d795d2e11e8a08ae9304cc52049b993721beaba3c3672e8b04e446b4a098d5a2822ba1c2b7061d4d2e2b5813b0b224d2c9c25741865a56f2b9fc417082a0392b9ec24108855cee1a48444ae7306040e15737a85639c42f18ed6ae6b450481c819523155cce04980990a3d5cc604a80990c0d5cbe0c290e2ae5b0614b8485c0ae5706141e652cbadda4b2ab94c179079902d607e80b4ae4f42cc30357258db61b4c1e55723852e09aab90c7690e595c7e37b81810b8159b629985649aaf355cb36571d819603742b2417b82f604c2b40c6f72d015c56186830f068e0b7a9d2d19100c217644f853618d565c7435e53418d561a3292fd3411ff64d847e2525da74a051a914c547256948863fa8c4aa4370b8c2114913a4ba244c90d50b38132))))) (q (q (q (ReplayFast.packedGroup 6 0xfec38894e58d4e534e34a9736a8ff487c36686cb0d9e1a34355930728fe0392a59c5e31da950c657c8ce327ff04e45d853f980a252129ecc6e129094f3e37086e31ce633c49b8c141177d4d8e34d8e66a67b1b843718d0d162e04e45ec52cb97b204f45b7525d8d363b02917c69b1add489e34d8d00a447059c0e1521f8d961b3c03680710b81484e76691d582822f8a8e5c69b1df147262f08b1ca36b08f43234b0d8dc21b8c55d8a8902822c328d8c04926e146a616483f0a3430f7ca06518f824219aa8c1c3fd257e108c16195dca30308543185161866253828afc6e107920f341089701125e06228aec3f50826553286ac9a72a71426e84d85dd21a9404680884b3245d442600f94b2a20f03cca2050f7839e4fe287ac105048943b6099955aa1ab167458850afa59600d2854c5452e81426e2ee965b0aee2c4284bc36907012b2e5659440a1175e6420990a3088a08ec50450878aee5c7a816c6e12ed140ae08a81f92ca5408e382830a816b012c05a47818aee556c2ce805b0f0140562ec9672a00355743078fdb80b61672437d3210ad24cf22f7cfdb0bde21ba7f9c2ed01da4c427f6c3d529f93f9e2ae950a9fb707a44374fd78dc61b7a7eac6d52dc13f4629790009f7f16b493a4f5d81d201f27a0c1fb01f21d3279fc33305bd295629a84a491d7184c2d248d191a23d740f48f3e91a3079c0f18f40919f233c0f381e32135233e84581e9235122a64549066918341b487b81e5221122a688281e521e921be84b81e3210d13ae10984ed09d6185c018818e8e7b12ac22582570a5e4f622f7c1e7234910de536893d04e225c21c7c04305da21bc85043498f121cfa119c03d00f5027630786e126160272117c77f0f510276be983490466031c04e838f1181031e9b181a50332462a04ec8eb04660d243078217018e191c04e97d30c661b8420f8043045e0ba40c8805b0e0e10dc1f9815b134e00bc454971b03ee17bc811422f81d6233c46880a129ba1cf43bf822f03f607e47ed81a5231d23ae1198349013a5f4c20f863314aa23ac10b80c70466064402d838f088e0fcc7df438f818e08cc0c8805b071e3efe0ad802f2f51295652a81a50332460a52aca551fad23ae7df88c191d606944604fbf81d650849e7873d01821dfc1174a55833640ba475d01303363f522f7c039034a23ac8c54233842e03acbe9809d018e0d2420f863304661df43bd93eb1fa23f9c7f986e10c1e1de49fe89a70bde0d7402d897b26163efcbb9815b14fa00bcbd4809b1252295480484b3244d29561728a550966487a7dfc60f0dc24c2c4bd8707042e03acbe9809d018e0d2420f863304661df43bd93eb1fa23f9c7f9877927fa269c2f7835d00b63fb421583e5201603ac0ad8a7d005e59341788fbe9fdb0714222815b005e4cb2529c02f02b517be1ae804301420b84a10808b215217bc5298fed205a40ac805811b089e573480a50a9a3063f5c2599180a13300b42404ff9807202827f9c60f042e4b6c3234feb823605c27f3c09d0692085cbe9977315053f4630782170c8e186c9694fc9adbe056a7dfd16b244646c4a1892128bdf010c03c4349842e031c04e97d30692047c02d81b129e20f4c0ad43498c1e191c109811f00da016c2f78441088a0fcc1fa815b06920cb484c947886931114109806d1f7e0604175834928f13efe85192548bdf047c02d889b07e617bc0ad4a538086508452980a08bdf084c30f841324a9123eae782d6818f5f4c10b97e5018e123c0d08fe72be5123e07597d3013a031c2c58633083e497424782172fca08cc3be8753215217bc7f38fd0891f18cc20f80eb018e010404e819f236a08ca063c2170c1e031c323422b8a7a42ba063c2172fa65f9404e80c7091e00e420f8fbf1fce17bc87290d5034a07dc1154fbf83f20664115448f9fce3f347de819b1505031e2f7955d12fa03acbe9809d083e18cc06381f7045e1dec9f58fbf091e3f227dfc09d2fa6557410b97e51f7e3f9c7f54fbf883e03ac04e86332fa655747df80c69fd73f347de819b0b5a2a227f3d55d0c1e084c2cf857d03113efe0fb822f0ef64fac247c0392a01031e4be848e813b07940f497e1013a031caae897d1f7e17bc87b84b321e93efe06397d303ca07a42f78fbe904717c43de45ef8c1e208a063d7e1013a5f4c0f280c7083e18cc4d3889b07e610ac2f794cb1fce3fba7f4d5cf26593f9e0f297b10966473a2f7c9a70a6e016c0f2809b042e07140ad8fef0bde5eca565d443067d17be01888a915964c1c2f74acb807203ac8da90ec91535fa47fc819922c1208e0ed859e818f085cab1809d2fc207a40f297d30c1e031caae859f12fa076c247d0f51f7e12cc87b40c7934e016c10b86e10c1e5f8404e97d303ca10dc22183f3083e441c3198113023e4b6c2f780c70332066c7fc40c781d6022c2f7806503f208c43be877f27fa1d740b888230b5a123c8ea91c9062e031a411d4e51fe517be7e891610966457a04ec60f2342016cbe9841f0c66269c4bd809d03ca06440ad811f2fd24ffa04ec09d0c1e03acbe981e5042e468437089a712f64c2c38397e100b607a420f86330b1617bcbf687310efe209411881f503f607e441197b10bd6169c8e588a9038a104ca6948a991525f9c4538ad9156a5adca2b840f1595208e215915d0f03047ca7945ef8c1e) (q (ReplayFast.packedGroup 6 0x7dc0fd905512c2418ac02c70f20dd600e0539066b0030afc830568d836e4182aa9c66d089614bc24e5405aaa65e122a9c0fb0a52154ca028340a55303945048748a09f413c82184b12551413e25484ad209d598eb319671ad1a59c42f485e31621426e2f1909aafff0e4c9ba805902b95ff65838bc91d5e3a8c70d97631b955feebfd8aab0d3e2c1abfdc69d0d362a82bfcd7f914f94fc62f085e71da9435e1a993f0902357f440890d6aff31a744c048df8bde237abfbc5b70b76098abfac0fb27e545ae9008ffb033a458a86bc64b0ce541de0ce81a3034a435a839d07305d20b8c83b5073a0e60b948b557f38bb2335c2ec814117495fc67178bad0282337abd1cc9b2f431a6c6374aa3af425e8a53eca7d15462d2c09e8b3e954704e409d8c0c94fb2a8c53e8141152d5fae2f790fea24f03d489397aaafd303dca2957e78a4e18d42578554abdb03a4af657d380a6058a404c4f32f561a0440487fd09a55eae27997aaaf6743e418657b181ea12ec2aa944700f550bea178550aee7015c9ec576988a6120aba0c45f09d20de436f57398c8a5122b73c1030a2a5baa910c69d08da4882b70c1092a1959ce34e8c42aca716342558af8ac9b1a7434d8c52abbb25ec0af55d9ad5a0e5aaa6c69d183d142e28585ff045554761129384837f071ca8e81beaa33034c06487210491299634d869714c9284e50985c70bb228d2509ca130b9a287a8cec5690b8e164289fc56b02761642526d2c326864afa47cc093012e23e2460ca4d118144b6014801b02b543e600d802b21f1443e89f9111225a449407d8798a1f30d4c14350938132024c28e508d8db25392804c2e905ca443a7d8c3f5080d0b1616290e89f5f424c8ce81e721f122a684688a89f5b3ebc8048fad05c63ec2804c2e505d24022a80c0d501a6101c20e54f58c12181aa78c2c91225539604c80970d2151fe0f2822ca0430d4c184500787ea5532044c3d901113ebe7d7900705da4082a1bc6a72a3226321bcc03300620de2a13c0310b0a5f74a9c53ff861a040405953f187ee09fc183537986d604d41c04f818dc23dfca428f80a6b30a9c0de533da86e2132927c4db0d15487e3908406a4272104aec86c50cc5433e37593f11e953e569bc978894b71a6c585417f8d36396206bc0d70dc205fc7ca933d0bd24ffc37086e319c505fe06b86e10dc6433c0bf8a5b157105fe06b90cf02824cf4370817f1622178c57c51c7a6ba509cafe417f81ae187c0bf50cf8dc2295a7cac6e30bc204f409d8b6e961b17a45d8417f8dc21b8c586817f0bc22f3c09c8d029f231a6c67c4f6b897212ec7ca4f67a7d628527b2ce6d02822eda7b0c5132a693d7e3259616940b0804b8841e181ea433a0bfc6e302fd035e38180d703c224d611f96aa83c3078430f80d689d71a545de41e189d6035c0f086cb126a1c4431286a71412281434a8a3a940b1b84ad58efc89d7035c0f086e109d60f7430f8935140a038c1a58331066a0ce425286bd1ee63e3c7c4855d08fa471a502c2150c46039446d8a3b0d362812275c2151ebe24d42754f5f81aa107249ac061243e27aa275c0d703c204cc27594db126a1af415d82bd038524d632182ea89d7035c0f094db09d6532449a44eba9b61b3429e94f92b2e0d2c34686bd0aba13aa49ac0d703c206443708f6110023d7c2c68f931f223e1cbc482bf05761fc47988f7f0e6a24d27b0c7010dc211f42ae851d0d7a015c927480190023e447c384b3057e3cc27afc61f1cd1200625584b91f120afc799417f9a2e1b8490940d783c204cc36586e10d9e45c490f80d702fe17042a082eb041203945048711082a092239ec6eb13710bae0df82bf038105fe0bf86e10c5a45c20bfd4c903c21b848b880d702fe487c072834b0d960bac7b388010d7a159439e95970e212006370917102fe3d7a39ec0330d9e1b848b886cb01ae05fc90f80e506961b3439e84631ec2200419a87109ec31b848b8817f01ae3d7e90f8a08900313c41a583110e061b8c35e88010a2606d40d9830b2f52590239ec0e50d96114c50486bd0e220cd420a90351eca3dac7b08f5f0e7a3d8a7b3c6e122e205fc90f80e506963d9a8e3cf7b0e7a3e1a7b3c6e122e21b2c0bf921f01ca0c4450486270d7a1c442b28331066a13c4a3f84ef100206d40d98f891e5e3df47c78f7301e612cc7e848019eca3dac7b08f5f10023d9a175c6e30dc244548b881811aae0d940bf816701ae487c0f086cb0e06085cb55966714121c441fd82eb0dd61c9a175c6e30dc24454a7286e1044a471c5ec40d78d961b3c01680d7260e17040c082ea83c3078438091b58ac646d20f0c7032ac60d7c04281330dc245c4b3395011aae078410b80ff26b21b841fe97032dcd4d6637186e1222a0d9438184250f621f4c1368863061e4d6437186e1222a5bcc13893cf9dbe46ec78941e1a79e1b84099808522e254046ab81e129e252ce2ee94b283c31b8c370911503c2539676c88d182822fd20f0d3cf010a04cc0df86e122e20d7c2eb94e5019a1b8435e81030c4e07844688bd8a9cb1b8476f86a70d2a3b929e7c08502661b848b895011aae53d4a7293cea6e34dc4739556384765aaaa80c3dd2e7153d637094f39d1646ec73754e58dc20d7c042813329e20434a7286bca9e31bac37186e1222a0d9436581bf02ce1bec42f87b70752) (ReplayFast.packedGroup 6 0x44cc0e983527f5285e195833120be4174c3190e68f3306d482980230052286c3cc479d80625c223ccd4dd021e418ca3283a520b5154601f9869224e154483484f1142d1a16c31807e8a872264002828e89436004c3242cf854a416a165c29b094e0e742d3907e84971dac3c78257036f0e9414741b58062128483781b50a86419a0dac1b7094241bc196905f0672418cc31981d20c20afc7d2824b032260240da807f0f3a415a125c1b7094241bc19b905b05960ccc82e80cf065a417c19c9063273241841ce812720aa0fa4c318a1b031a0adc82c8799083e108430f824b20ad0b2e0db84a120de0cdc82d8067024e415419c9063066641741f48257065a417cc3182cb01c60234c0e811300621e343c793e90ed24f7c16781d50a5619d476244a1a1d61e340db868520be0ca482d832720ba095c2509802a1d7049c82a81b70d0a417c1959063064e41741f4832920b6095c16580e3303a044c01893e90ed20b3c0ea86750d023b162f884ef20d11a1634284a120cd1a16342905b30023e94031812720aa06dc19a906330c60b2c067808d303a286c297941b0f563b1420f842120ae51c48304ec5b0c661724b0d8630cda4704c0d44a1836e038c25046a3a89a00fcc2d4685a63a618cc2c82cb00ce049c82a808d303a4f7c0db80e3006252ac83395a130450b2e0db80e3019e049c82a981d0062008c01480bb03fe418ca6d9801066a41bc7d2905b2956419cad08fd0836f0b2c0db84a120cd06de342906f0052008c50d82cb01ca039c0db9063304e416c0939055303a19b4297896120ae07dc351496181ce6004ad48831b0623f447d246a3811a4f0cbe4839d30191a160db84978e1e418a1dac3b520c10b2e165854120cd0b2e29b906b304e416c34282cb20ba60e412b80a70cda1e543f88497089e14f48344685b0d24772165c1b720c60b2c83083b512c1125e2919831092d0b2e0939055304e416c2a2802f05be41bc291808d303a019ca0d88310cea1504833866d0d4506de0db8545006206dcc29812720aa0234c0e81ff304e416c0338129025600a40118a1b01ca61cca0d879f005e1a1416f905d04ae0b2c34c90ea8d0b019c79e86750e121b7c3428ec520b961ce2a190670a4e41acc39852b20d161ce2b086a72cf1615e2de849eb0a7008c0148a1b01ce61a4072853920d506de0118029143606dcbe3c0e730d203948eec53720d506de837812720aa07fcc13905b00ce0234c0e931d27be4f6c0db85a70b7a419c33697c7093906de98e80310946419c830982720b619b4033812720aa0234c0e81ff27be4ff49ed91dd2fb606440db980930ae3e928eed82720b619b40939055011a60740ff91dca63b04a409380310a5214bc8359067263a4b42c13d82d005e0a6ac0ec311005e607414d981d054a417c18b9826b03b416c19090630646601242bc72b28811f26294852f0a5a41ac83390690132215a206d05703f20e7407380c920be286c0398199022241841d99063303a108420687c927fa0a7cc2958718a520c949ef586f81e2069403d49d9a73e2762c36c4bb20d961a607a9858b0b74b64832585780f6001c24b54d78952535abeac2bf2fa9286ec2c8a1b042a418a50dca1b0426414a50dd857301e416c1d283211436616c82b80f124ae53fcc34586b8566416250dc761273e603c82d83a503ea221450d80f330d34164159905eb0cf573c16f5865ab5a3e92c31c0f330b16186171985fa57a4172c2ec3190689616e102820320a64edc82a5827b04e418ac2cd8011f49615e83695ad034a081482b58558c1e168ac29d44120b10a961529060b0a308440c7581d862e0c9482f906f021e14e4a32533f8a4a113426942a7854e111214ad05f05764182005c20100ca0e9400593df27f61e3c00882948017002c006933ea61f03ec18883350662416c82e981d20b209d4987982e8ebf0c44194832b20b6418c12b83a5052a1d7c83f584f9d363c5c2eb8ee4adff04a4b7f45438b7a150ac26cf3d0a4a149c83490672fee127ac25c191033261260c39052a92b0c4c17194951595611e0178335304e0a6ac22c1a500fd610e830829f20b1606ec0d9058b08301ac08380e4837f07ec18b883c82fb05f40df93a7836a41820bec1b3274e05f4835568daa224b429d3c1810a4e1494833849f20d106fe0c085231e7a071c1dd83b102fa41ac293982a82fb06040bc817d274e04240df53a7830205f40368191073a148c8368f3d2d1a3e940e383b707760ec482d982b017a031429184b30a5614bc834906f01320394199905d04ae0a3c9d3807eb07f1164968583da0c20edc82d558f88aa563ac1dc213031160e62a2906eb06f0414ad48fa5306200f4c1958358b5a41b2c19c0f500f960c6257906cb05f0b8c1a0582d876e4182c15d68f20cd60a60be83cab04f0ecc83050e7811e439ac12d05d2b0a4152c0ed8213039608e336852f27b61e3c24b8015014d608607d832309623f42c0fc52b0a4e41a4835809927c160767d2981b856a4182a2fd0532b5a517ac0cc70f20c607fc10090552c9e414ac0bc96120c1605614f9060b027417c18c80fb09623f44c08d05b301f0aac830580d8422602c0c3801d20da12bc259906b25aa3e92c05d061301306dcc03cfa52b4312cc836496183ea258482b9493036a049c0c6905503fe418c21995a092c3))) (q (ReplayFast.packedGroup 6 0x19b41974007b0023e94ad0800720d60a54c07905b062a60047d298631fa20cbe35a906e800f122414a980f20b60c54c008fa530c6286cc10832f0962149c837800720ba025c19980e500da414c418887d00c620f49ef944d28c21cac3c7800500fe05ac1474831840220c48314007b01e416cc008fa5052a60848378007092d20c619c8a1b03fa415404a92fd01c9001ec07905b04ae023c29398011f4a12c414a831530c6018c0058a1b000e20f49ef94610e561e3c2d3807f051e06441d2818920a5001e29398011f4a12c414a980f20b60c54c31800b143608048298831051e1e549da872b113201fc00381910312169ca8748318402414c1ce98168fdf12c4c194799b096415a3c4c251007a60cc13b874d8f121cca3a3c07101ca00b4983468583b241521dbc5270952528a197d06720b61514837982130b10b2e152906d09761504037806314363cf482f8747094e16f4bfb90532b5a1a1439593fd0eb20cbc1659055012a0edc072432fb0d20cd4197833720c641748378201011e61c23a3c45120ca00fc22c906920da12ec893468387ba11121dbc6830016286c82f906104ea0644ad683b7030d09d614f90590e661eac005874720c61d3482983b7109609d40fd90568e9b1cac3a39063053e416439987ab0eb2034479e820104ea0e741dc83af02ea169c2d6982a84eb039c067827505364af4c26905d2b523d6482b4747819e0a7c82c80e714360ecc95e949520b91a0ec218523807a039c03e44d5862a618c0058a1b27fa1e3c03f8543032256b41ce8186881b419401f84bb224e0ca695b9068864f414c100945e855f12cc25c906725b6419213ac063257a23c482e9059011e0c7401e93b88497289c82a400fa0ae3e940cc800f092e02f4061806f036b221482d400f818a286c007812f865a51e2062c00b0056006c016809920d214ac86f9066801f415c7d2905f001e148c50d80e5025e416c387840d20c610847d28199017a0314c0a905930c22b2a097d257092d003e19b833920b6495c831400b9e7a00c43ce906704964154096812f0016148c297852b20de41a430284ef0d061c2436f400b849641540da9053303a044c011802914362584005800f20de1d342a280e504ea41acad494870212415c82f8fa50332199213ac00b001e41bc3a690e712c21e7483381b520a66074089827520ae07e442987eb2faa3e9213ac00b001e41bc3a690e712c20abc82d879d20ce06d48298065303a008c0149801215260c47d2905f28c209d43f787f1273e1cd42a1816900fd09d63ce90673062003c83798011f4a06d4829981d00ca258400590e70e9a5184bc4981920d1003e005802304964154007905f290e41ac3ce9067055e416c873981d300220c2007c79d20ce0abc82d866d0016439c4b081b520a660740118029001e07e482b98012a5a3e94c10906a80172584157905b0f3a419c0da9053303a0ca419384d520de19b4005906306560cc482f905d261e09d483587950fe2572caa9906925a64192193c0e312c20abc82d879d20ce06d48298113017661a4c31906b20be1e64196832702ee41bc82e87610cda276226ac961055e416c0da9053303a044c19c833320c6417410083a528e90ca64b082af20b6092c82a81b520a66074089860520d2024419484d520de0ce4831820128b51356194824b20aa181483485f112c20abc82d879d20ce06d4829981d0cda002c26a90630d020cc482e432981c625840da9053022602ecc34986320d6417c3cc832d064e05dc837905d0eb61ff412590550f3a419c2f8860510ca41a2157c1b520a61e74833983530023e943a3832920be618c0da9053066a418c100832f20ba023cc0e82ae8e8f06d4829981d022600bc87389610e8e41bc3a6829b073a4fec100984720c51d1e3a382ad1f4a1e7483382a5302525863ce9067036a60d48294747a1ce1e7483381b520a6008c0148a1b20d654b429b905701ca07e40848fa5033260d412590550f3a419c0da9053303a044c3f58747012212b483490650c0a4b4a3afc33505351d36017808f01224174834868705bd0abe08995ad0fd5003eaa0800f0939092e12582af20de603c82d81b520a607f4046879d20ce607408980230052286c19698530e9a0394c20810b021e3e9482b906b0332149c9e083a5092d1d361579838849706d4829980f20b6092c1d29063055e6012125d05f0496603c82d879d20ce06d482980230052286c3a690630ebe148c293981f01ca56a47d2885120ad1d7e82f98631d891d361259863301e416c762879d20ce06d482980230052286c291852701ca41ac08495a91f4a495c82b424bb0c60abc837980f20b606d482981fd0f3a419cc0e81130062038c19c833320c641741d283e904963b140ea852b0be241a435984ee855f603c82d81b520a607f43ce9067303a19b429782af0e9a417cc3190eb074a285c831474d855e1e74833980f20b619b40da9053064e4174c1a875e855f439c3ce90670a5e603c82d866d036a414c0fe808d00ca6074a0d874d273e1fc487582af20be25840538fa5002a001424e816b27710abe0da9053301e416c830879d20ce14bc0fe981d011a0194a0d939f0cda0abc8ac9058a1d71e74833852f036a414c0fe981d011a603c82d866d2785439e011802914365f1a762c79d20ce06d4829808d03fa) (q (ReplayFast.packedGroup 6 0x5a630681118dc65d62062c69b1bd9030e273868a817f1a546f6407f8ea6051a03ec76d03a50056270869080230a140ac8398801f1464006d3e70a3d002e19c95be800f0fccbca4005889a5672001d66322810006c08906100020c5415d905e8003005400380e730023e9400080032b5214a4005906f20b60c9c24b40038002600400680070222000c83480050651000e00a9053300214b4001400d8002030c00a9053000e039c06798011f4a286c087810b0f9241ac82b906f0016066482d870f110a418a005c00520ce60041658fa4800b005482980073002149c297906b2b52000e007906e800301f4000801520a607f482a80110016289a000c0110002416c002801520a6001c07398011f4a018c9dc8003007a4f0482c839d04b10016005800c8003004400a905330023e94005800120b24184002843320ae4b94006c08d04950016c008fa51436000482c8251000e039c0678011001a1cac9da828f073a0014062905f292a4174148801520a602fcac294a903fa4152002c01520a6000482c8251001a1cac9da828f20c2004400380e730023e94031819902d2415c41e843300090036000905930023e9401e8015000e039cad6807880030054c008fa52b5a0002002c08f011a003482e905509220a3a000c00701ce031482f817d083e1cbc00380e730023e9403c807f000200120bec0c520be004400a9053000e60047d280bf000a07e482b95a900fe1cd43e6817d20ce6084c02417d800e005482981f920ae56a40fe905501a2032c06498011f4a002c79e952f02fa06d42a89064836b0174228803504ba16eca56417d800e005482981f920ae56a4c00986d1f4901fe003801520a607e482b95a901ce60047d2986d00fd0016062905f002a414c00380e701a260047d28063107a4f7c9dc91370e561e3c00285a700fe0a4424984a520cd02fe00a9053000e039cc008fa5011e023405f905d20aa12449d540c580220054829800701ce60047d2810b20ae07e49d59061073a10c4062808f011a6092062c01520a6001c085905703f2043c83580e730023e94031883d0e5605f2008c01520a6001c07398011f4a418c100801120be042c82b8199053e06d2008c00701ce60047d28063002a414c831820104ea4f7c3c7875d107a1cac06280d1059e419414f905b074a22142a181b7054a01d400887ef135e419c2d394ac853f0314c008fa5053e00f482c825984b2001c067829a853f031400a905320c60804c008fa500c6001c0738275107a1cac16790650016286c9dc984b20ae418414f82af20b10b3ec008fa5007e001c07398011f4a002c50d829500f256a43cc4275802a418c00380e730023e9413a832720b509d6062808f30bd031683180c504ea416a157c00701a20aba13ac275011a41540058a1b03b109d61ce801520a6080400380e730023e94031883d27be1cac3ae82a504ea0a5483242a5802a414c00398011f4a002c50d95a920ae50fc3424275802a414c10098011f4a018c00380e7107a1cac06880cb0192002c79e8547054a044483083af077209d482c82afb06e4b64833427584b2563a062c01520a6418c100800701ce60047d2888500fb128400ac015059e031403e82750fce001c00a810f20d603142d398011f4a12c424d86b720dd09d63958007002a042c82b810f20d6039cc008fa502fb41b425d9844802b031400a807d8b7a419a00ad05f02fa416c18a80c50b4e01f439587e7276a09d4157832f0522005424c42af818a169c03e872b0fce09d482f817d20b60c54c008007276a002c83581110a4e125400a828f073a524c8304275b002601a03ed8011f4a001c073800b143601f40c38191301601fa03ed8011f4a031400380e7019603240058f3d0dee16e483684b30a4601f403f9059007e212c12e958f20c905f60058a1b02fa60b40c3417d8322417c00380e730023e94830829f20da416413a9440818b002c50d818f307a0abc82f80c520ce002c50d818f031205f40c8839d000e039cc008fa500c60c541da866d065e41bc83584b100fe135439593b5051e003438793df20c607fc34243b5855e417c18a98011f4a0314833800b1436063c0c4817d000e039cc058714855f002c50d818f055e0ed483142af800e002c50d818f031206441ce80e730023e94157905b064253fcc3542af8016286cc16818e818b002c50d818f0312001c06898011e7a0314ad482ae818b002c50d818f0312001c06898011e7a031482f810b055f071c1dd83b12d1d0316c0085470016286c0c48007067a4e9c0884007800e419c2a080c520d6001c83398011f4a41b496c840c852b00fc25b9832818b1ad400390670a6a01c4c008fa5052a603c82d986314360abc429959720ba4b6c832803f018a1ffc9fe878f00f205a49cc40c5800e419c29a930708922954418906920de286c03882af10a6565c82e8681018a134c27894bb0b7a190c84242af852a603c82d831530c620c4834809130023e94062800720ce14d435182af20d9214e83182012992414a425c00b143606440c383b120c120c60038329a56e419a062c00720ce0314837852d0651031614a980f20b60c54c3198011f4a20c41939063000e419c03880c529b520c600390670016286c41885bd031120c600390670016286c0be85bd031d05a61ce800b143606440b49848865f) (ReplayFast.packedGroup 6 0x268613189a0a8bf0cf4184545bafe2506466f48118dce2042a2ad52b014951461fe97dea89b19e41665445a79e1a54c27543f96561a54597542796021a5458154158d2a39c29fac46d02f94f0e34a8dcea783348c5b4822519b14ee699b90e0a4ef49dc72453b5844e08745c953af92d24eae5cc81411bb54e9e375939f844a4c929ced27501ee0c549eb5399897657b29c8c2df061145de154917706110c86190831d2469222644493ae99bb33747248bf3043a2cba9c5ca83173a089c5db536d83ca51129afcba7028238a22a5c4690a9618f49af9770a63b33146ec8ded172a57d46fc53138dae1b4436e9866a61f04a4c2852fdafba181a096c12d03bd1ca6374856d0e514b7e0a7815500693c0e77f86951e051fbe0fb87ee9f4b07dc7d248f1823e23c20dbc321036d4abe07c97e689bb1374a1352a3841253da946c23f2fc9495e294978ca07f037c81f522d8a56548a2ddc6110b75477629394d68c7f18fcb73401187ee00428e0c6132d5d46d60d79312a2bb0f648ae517b81d25fb27aec0391eb945660f1977ea24f0f6cbcc50018aee4002863c1031ec1205e2e18816a09f0454a36504986ee5c02820c6e92c310a2e373828aa07f1054b445029832e595a58dc6e32e0d172658d85c89ff3127c4be851c9fd703fca9a42858c0a0a12427c05926d91fbe075947e8f2b056c0af805b2c691e3e0fe8fea8f1b08d4222455385ca3fe21dbc553076e43122a9c251014e4ed4395832300861fbc81c8ff3057a49ba1dbc251014e1e543f8866d076e4a242a9903f2529154e12880a70f2a1fc433683b72512015c820878f0f4e1f343c683230a5e01a42279451109e40e493780fd27ca03ec863855320524e7410d9200a08319b42fe503f80ae114c2868480a0534c140d991412316011c08a8716909f19b48ac87950fe2213c15e90389f6b03b4814442d885a1c1a343c3330d0e553a693c6d51f69092e125904f096612bc25590408497092c69384b9096a4122693d2a3097640fa125c24b254933beaeb928c99bb337410f822717553376a638af2955b2cd434e8aac96db055caad4ac58bce48b49c6496999de2b1466e89691a4e08945b64d3587fa2642698c3d9088134b6306930a9a3f21843e097de958b2b146964c1990c64e1a562cac507ca33bc10b957f183133be69a896919de349a562cd3512d2349c5b68ac5043e33be67797791a613456a0e914490731fdc41c499186da2642685c3fb131533fe1fe97df03c656ba664c5d52d9125ae02b90708e4b04ec392919c92d325a42ae959492d325a435e83532c0125a64b48d350c1e184430486411a162db467f8d1f0ad6187c68a85c7224e218440a88292642467495d97530bed25a64b4861f1a2925a64b589690c8e082469a86e91992342c30d86af1a3e06d4562927316d933263078d3512d225ac30d861f0c4a1abc68f8d150ada06d45628b6d258a218441485f7039e33228b5c64b0cdd45a605684d6a24f187c8a28d14a1d7189431193330e1e282412084448497092c95750e78dba0dd40ec9726a1c305040f650dd88fa120c02b92f4a1ab04b4a8b43cf879e061a627c695189d42161eb97a702a64dd283ac62901c941ce37a96649d8f4b7c38396e7061d39de13f83f707360c3c80c811096372c6c2e896d896372c6c2ea85e11cd12c6e57c85c715f52c4673b8b1b1cda2c442e98ec69a0b34148399074a0df0de4a88506d8b82047cb68506b86ce0e0a834d23507d248f2833c75f058141969c295730c71317e34a8c5ea0c7104c194506187f65f7a82fc36d10a90df640a837d10a9417632f8854a0b7011423897cf0145005600a86d92f75416603280630351415e2e69144a0ab5244348505386b6111a825c5690dd24e4281ec1f904593f660d094bc9f8b0684a574fa5833e5c8279ec139027a2e82780c2af0cb64cc400f815a887715e427090d50b45042e085843a9dd318bc5044ec58dce4fd2220c441087e42a43884eb18f8220a49c542cf8a7a0b3a002c52d0009341604d907322d20bb48bd4c89803e00bc0ae4335866a538250dc0cf2a2511be6758ce108de338a50bc0ff016d276602b94cc89df148430684ef0a3526be3538fc692c30f8448a40bd8fd21cb424a80bd00f523c6bdc81b10c5e061a44cc53309d1221608b875090fb0324069824890cb0a5c9c44853824a525a153c2a72981212e1f1860f02ae167c36e857b0afa5762419c3f5205920c6029903c8407048410187bc8f9303fc3ccc05301651db6a8884a28e2b1a9c7db46a38d3e1a6c64446858c7220cc2fa45bb8d964c2a2a8c03305ae0b74199893e8a871384a7545238d361a5475844d585025152250c6a70e21126e1fe821d0e79126635594d4892f0fdcb7a8398892311ec42e443187e65592206c3f32f260164bca43bb86de0f5c0a98396877308744c543b586de0f5c9c443af87ee09fc7f6432f86120c3c382942d0a390ca61f9836f2f260f4ca0a843e864f148428e82cf88a613ba165c6e71e021b9c374861f1dd10abe018802102b50a9609d813d16cd0a7e14f8bd10272341214fc13b027a2d92148c0990a7a56ea147c06500d24382142c20f2d2d09d6b9a827521ba068c7ec4275833a065c7e242598daa1b741e5424ba09e12dc82541b58c4646d407240c7818e45aa0ccc3652e8905f60a093830b2d)))) (q (q (ReplayFast.packedGroup 6 0x50c09b82cf0e0a04ccaad837d06ce15ac37f93d510c21f0440a8ffd0fea1984245846717ee1bfc43082e10dce215412a88fb0e261e0c13b448b87ee28ca10dc887059e1bfc43587d710d220ec43087c106fa0d9c9ea804704da217c3138705026615d4aad814911722de44768bb111d22f448c8819105c2578410d8229117a0fecbc283eb0846045c1298313028e1d3c3cb8713107a51342668549091614c245ec8ef0c4e18bc851862d2c7e18dc5248a091782151c056832e9173221c16788b5844a5782443c7050266556c1be861f0c4e221c45a8ecf039e2f4a45ac61f059e189c1be836702822f9437f8861102a1fd49ea866117dd221e30f82cf0c4e221c0a08be50ad617dc445882a910f0df4313861f0aea1c14099955b059e22d41ff83fb02922f4c6b9813f026a1bdc31790a303ba221c10b842103020f74b719359238922d6bc287c31117218c37f42cf8e0a04cc2ba955b06fa052430f86271aae06041678f650bba3b3c5e981cf116a222c3c948b5859e1c1409985752ab6187c7b285dd17a604d409f837d0292355c0c086f707f60ffc85188871117085c1ee81c0910f0b84313861f1d9e286450e8bd3039e222c1b381ef013622d421487d10f5e1f044148886916b0cf430f8bd30c4e3b3c0e78703116a554490c87c504da20b418485f70666159c38a9866916b0cf4161830904da503c3d693470bf219fc38a8ed691170d9c3b9876f266a4d1c9fb8887a81e17dc2fc83f10ae619fc1299094859f1c14099955b0c4e0df417085d90bc62ec473589e5027e08940e7879307f60ffc200888708520b3caa488270ee61afca5b42cf867a2ec43138e6b039e0d9c04d82cf0c7620d43d787c1281e4d141f842cf81361c142a385011cb21c5429082cf0a39221e11287d10faa1dc4414883b2a9217e431d80ef27a11e4e8b984248aeb04cc30f87050aea556cb3145758f2615d43d4c6ff044e50722bac7a906fa0d9c3138a8b151e221c44586ff27aa2184023866104de20543fa8a910aea0a2a3d4c79306fa189c1708139044a1ea4580977916651ea611287a91316509c3ddc3fb0e291ea611283670dfe4f544c5886110d221ac137869507fe10043b887c110761f5caa5863d085215242a693f327a655440e788b48f270df41b381490c3e189c3d48acf117222f45918a8d039e04fc09a8b2d0dce4e1c9ea886110ce1f0441488432f0a0fec85186a10bee1b0c2b987930ce11ea630f81330272475c5e987052ab50df609987052ab60df23d3c3f70c3e330c1fb8cc707ee2d64112977919750df61fb861f263a0fdc1be8cbf0c4e33042b5861f19861e9c65d9621103221a49c38cc686fb0df43138141172215ac30f8b930f4e2e248a983f72c424c721bec70507ea0fdc1be87a70c3e375c5c682250f520d4c35e854724711ea630f83f70d4e4eac34a931c8f4f1c1430f81332ab65c0a0a4c61f07ee05243d387a90bb22e4c0a08cc28f531e9c38283f507ee05241be861f0f5205049d38cc28f53162c313861f07ee2e4c5c88b59202a549c330931c8f4f1c140a481330f4e556c5c647a78e0a0fd41fb814906fa04cc30f955b1bae5c0c9d347a590d21e1641d964686fb04cc5c38cb90282556c6d141498c3e0fd40a481330e0a0df4aad966686fb189c1fa814907ee0df43c28ba316b615aca9393570cbe2e9a3c2c14119aa073c2b5836d0dd61bf443087c120be5f7c1f883fb0cfa1c544b4437d8c3e189c1fa81490e0a0df2267c70521d90e9e353943725a61a2a1bec133074e133c1be955b07f61c5471644cf8dd61bf4434883b099d0e9e09986eb0dfa21a441d83a7099f556c31c8e26874f04cc3758695174e1bf443088290f820db40f183f10cfe556c2fc8e2486fb1bac1be86fd03c6347a1bec1332ab62e820a4c36d0dd6169c17083fd06fa4b0cad7895310c2217c4358193022a49d43e088290f6e1f5c3ad8761257e5f7c1d3842327d24e8c3d5808f03c626ac18d825701ee199416684cf0bea15acc17952702910df61fe81330c3e169c1fb870505c2556c39e836d0dd60ff49ce87c12fbe46f408b92bf0f5e06840f1837d07521eec3e9842301ee0c4c1a087a70f4a1ea43a987690efe52bc8ac822d202a2d840a380471e950df60f181a1022e023c3d7806524ea26ac3ad93a30f0a52bc88a8f4b008e094c13b8717028e197c2b9837ca73b0ff41b686eb0f721f441d383a9084a4e74211453f8a7e13a2a6bd3d70f1d515e37583fd06da515c1c087ad0f5e1edc9fb87d12cd65f7c2128423062a46f408d819b01ee4f5c0b854d587fa1cf2586c5e116193ef60cd8fbca98f024c184545f8586517aa60cd21270a2dba14fc1cf053d52b60af900102b552ae10e90771f8152a6018802102c5528e6fc86951bfd0cfe00c802300d60cfaa4bc36306ca0d9c4978d36a9275ba4497815b29265bb2a4ad5fd1c19438eb8490e2a927114484354878d2a25a29dcc1cf02824ee2a3fd6a5283124de0e7856b126e5f7aa3cd2e308be1702a3ac141270551c602e9484961f0fd481a433f82c6070a118c279050200d2117c0f7067e08bc118429f853e2c3c0a08abca8db15dcabb53d18a0214949e85465839e04e4a30d33703d9240e21287d10fa61ebc4318902a7074e0c88052cba8c24b2c09d81391a19518658b8a9502822b1aa2dd33528b5) (q (ReplayFast.packedGroup 6 0x4fb435f975d05950a96a0c87b510d60a92267c173028a088c1b3861f099e4fb43738bf0899f05cc0a2822328321ed4435821b054b178c37f421b82e6088c0a286270b4e0fdc382870305c20a9426785310b2a17bc10d437d92021a6c473421b8aee50643d787d116ea0df49b3821b15050df68ca83fb06fa231c3738bba86fb23942bb85e72ab616741be8a828bdf15dca0c87af0fa21ecc41d87750e0a1c0c112935d2a3a0fec4f689ef1ab618e42f3955b0b3a0df457e459582e6051411184cf28321ecc3ba82a50c4e44a42ca951d1cd516560a28173054a44a45d84531a8321ed443594572585133e0b98223028a0fd4a0c87b510d65252189cd510d363522152c1730446051430f94190f6a21acafe8e8c8447187c1118ded0d361a546e482a51be10c1685093cd277d0a9615285770c3e088c4f889b102e605141fb87050e06556c2ce847b08f20c14b6a94930a625c24b974305a7da1b9c6f742a58c3e05140b982231bae5c0c49342238c3e05cc0a28223054a5c0c49388b517190a961118173028a0fd48948da2844705cc0a283f504460a9418291191a6d0c160a281730e0a0fd411182a5132e264c5c385a705c20e746d586e725ee1bf446b886110d2525c3b8876510760cbc56b83050cb20c4a197c21f0356069c0f681f30c7a03d401e907f0a025152189cda90d2a36b2182c5772ab6421c96f84510b390a962f18d9e8447187c0b981450e0a088c15285e317110a9615293b515020c1443087af07020d948a38b70860b1bf43738b96854b0a944648380854b1b049924223844622d2131c32f0d79088e2f1899d06a60fdc2f385e315b2187c444822502e60514111935d0fa21f4c3d7886307021b0437d422387f615dc382859d2ab605cc0a283f70e060df4111823383e6026c379814f07ee1c0cbeb884f25be573c18442238ee64cd49aa8d3882e7051430f83f707ea1c143818173054a088c6618cb9046632fc2bb955b0b3a098c2f18cba84c7089413184250f0a1f52131c949128a0fec1be93a7194508ce2ec8a3d2c8d088e30f862707ee05141118d190466341c1318813222a4402131c70507ee189c30f814502e6088c11982631a32341c0e793472a86130c18288610ee207c404d84fd0a3e33e2182d115270e3492131cd191a0e15ac0e784650b2a59fc409423382e6187c31383f7044634640e783f519ae0a9438287030aee556c2ce82331d622184afe8d248467258c4f883fb07fa0df4658422382e6189c1fb83f5044633541128ce70bc65782111c17307ee0fd40a281cf060a08941118cd10bb244049a4936884470fd41fb814502e60a943138305044a253c4a58223039e0644382870305c215dcaad814f0b3a077c18983fb06fa1bccbeb92df109e098c26785c10f0246d48e991b323723fbc2f1909d0e9a08ca267c5770de61c142ce83fb294e1c421bec1550aee1bdc843949308a21b6c4d092de862715dc38282a50b3a556c0aa83f507ee253c4a58173039e1c0c37983130b82114496f826306fa3294b76961c86fb05cc0e786eb28065f7a189c1670302260c6524305a70a1dcc3b78863268e073c2fb86bf0df50a960b9861f0c4e0fdc1fa8145054a2ac44488895157a2afc55981cf044a46243b787770eea4d1c41f87d5084a10a420083ff2c8e17e431d85e309ea149494e42a587ee0a941fa87a719710a960b9861f0c4e0fdc1fa8145054a335c68c821d039e4e143b7934727ee17dc2fc86c709860fc4161867f29d625a2152cac502e50a7e10f85e7270a222c3b942558bb244020b9c61f07ee2d9c0b985e316b905ce1fb861f16ce2d641fa8b5b0b4e0b840b98b5707fa0db496195af12a62184435822704521f043eb92bf2fbe108c18994d682e70fdc30f8b672bc20fdc30f8b6707ea2d6c1138a7f0e0a05cc8a38b608437421c2a092d90b3905ce1fb862716ca0514880881910d24e1c5b54149a98a4da20a2c4cf0c3e189c1fb821b06fa0fd488a8575028a091c1528149053e46b410f8225156505261fb83f516b61ea453f41458292085c0a241498f06189c2ba861f07ee133c10d911507ea0df4099814907ba474c9d481cf05fa335493283e91315052610d83f70c3e133c88a95e116cd0516313878307ba04b40c0819104360fdc30f84cf222a05242d3814502e62d845ae8b6716ca15ac12a8b6882e70b842f781e305fa0c148ad91bf236604540b9804704a654220a2c783030204cc1ee81bd0c4e04b40c8861f07ee133c10d911507ea0df40a485a722c6469408a81730eb64e8c0a283fb110e073c4c58cd4910f086c1fb861f099e44541fa898b16b505168b18115234a04cc8fb83c707d20a848f791e105fa011cbf58144825b04b40ee820d28cd0a9668382a5157d1e0e267861f07ee086c1fa8149196232ac5ab8ca50bb222d22bac20f03b914c6b7680350cb224ba245c69719f5119e00d90988437086c30f862707ee0fd4233858b2fe605049af8ba5174615ac12a8b9c88cf133c1fa861f0436189c1be81491e7a38a46a58aeb174238940e786951c5a06041b383dd2cce1bfc43087c110525e141f883fb05865c9434884c30bf10b3e41a967c84ab454cb10421b843605048ca8887059e189c09985750292095447b8b7d0302578410b8be70d2a2fac38a83dd06a6106c20c81bd010a4aa212ac21b0282) (ReplayFast.packedGroup 6 0x3bc93649098e06111a483c5952de518060458091211d117e300853d08bd23be30785a491db4b042d148e9ad0242ba473c0690a5e4f72472d2df0b41235e2b68e248b0f1b7c2c2c5870b0a00d2464c04103ce568a45ec5290aa922ee096830a9173082432348958a2e54d2448c5d5111d222e2b186bc9113124c4544887852e0b02422c25706360b3241fc65905a61a32264c3f7099120e6805939b079104c62c38130836f08041d28a2b036d206e04b8fe08fa71c14a4584470476002a3d1c6570cb24b7a3b1d4792f4a060432b97408d93474437c46938dc2537a2cac5dd0bb2316a242c051090915c61e0875e8a97195c2738692899b4234b9844278a524a72200d00900010ffe1088186876f169cb2d8e910b9e2c121a8d29924564a5c94783b7248d0cbe20983d308810a96b2d8b211cfe1794779428d8a3a22ec28c426584ca3afc34f8c9a84cb1a74bd0418399425a9a0a2cbff17f604b45f1814517b215a41fb8b6f17360d9c376864b0e3a204c9018bbe828b05140c1423385a61964b914223810a0b020a2cbfb028a0fdc5b78b9b06ce241c48583f5175a04b45f182e106a6157435e8bbf0d422ffc376864b092645ac42287af0f8221541bf856d0ade15c413782730e32088c3b5879b0d2a5e14a6181d301820b32111cbfb17360fec1fe8b850dea128434a8c0082eb172c2b68820828b2ffc5fa8b9b07ee2dbc0968be3030605d40a24183979a1a6c5fd417597ea2efc5fd812d17c6172c2bc870502ea1a54232843b180105d6484890d025a2f8c34d8695179a300427097bb041e05d47bb85470c6e20e495a417585fa02b424c868e828b2fb42b68bbf06ce172c410864b17f504b638282e10b4e187c0a28427030604b45fa8b9b17fe0d9c0ba8bd92ab604cca0c87ad0f5e1edc9fb87d10446089c1148a95228e2e1437783fd28a20ea4bb384230f1e0a349eb4223826650643d787d10f6620ec5fa8705084a0ff45c29147152a18e42f28bbe82eb05140968bfb02ea20643138145025a2fb42b5861f17ea58845df41758c4e05140968bed0ad6109c5cd836717fe242448687c517f6192c34a869b0d9230045e686ef170a05d4316871505fe0fec20c841b2986039452482c3015a0c220bac909121a1a5434d8c01179a18b435387150d7a106420d944e825b187c0a286270306109c0968df30e0a05d476c82330266088a119cf05039e0994a0c8d930f661dd49c2821d228e2cc20bacf05039e162c0a0975b0f5a1ecc9a38775054904b6313814502ea3a24313814502ea109c0968141030608942eb832f0466152c759432f84da45442368f08846704b42eb8175084e05040c18225028a189c1a98f0908da5dc440d88150eee20d40f9863d0136151c131417582ea04b40c18225028a073c1198815106a37042eb8638846705140ba81cf025a109c0a096e5220105d6213812d030608940a2862721c21dcc3b79335268e4da4bad8dea825b060c11281450c4e109c1198ed31bba073c3d48627028a2c5c1fa81831bba0cbc1ee812d03020e74213861f0b4e0b843c991a522b610041ff862f049205d407383510eb21e8c8e2432f843635e2119c183028a189c21383f70e0a08cc197859509991a1634d8eb28b2b0d9c09c87a92b060ff46c544cd844a13340e78d8b2ab60ff40999590899b15dc112955b0266099456a8d630de6053c2ce81df02e617043c891b50b290cbe1198183028a189c2138705228e0cbc59490ed099d0cbe09c87a928323a243d785e5059d08ce31381451bd6060c21385a705c208cc57487d30d8e0d941b4836b065e17946e0432f827208944648385099a0cbc3ea44cd827208944648385137e270c9b38429062e591c41a88370ee21d8c0f681f3034e072c076804320fe4fec3ad8685099a1c5a197c7650eea20ec19747d382720e043d9883b1b821794b234233828a109c382823306ca451c6a342338e0a556c09985770b3a05144e289c10306089421391470702351c3d992ab0eea0cf411947a98272133a0c1c62707ea0514721814507ea1ea471785770e0a16740a283f51ca21ea4717869b1c421a5472b857713b6277c313847b08f21a9c1a986bd0ab2158496d92d30d1e1a2c13482d10da600d407281830b811efe0e7975b2c3e1eb23d4c3f5028a36bc5d681cf0b160fdc9b4945b10551e9e325878388da22023c0ca4b220119fe10f867e8e9b0894360c1cf043519fe2ed934a8bef073ca2845ef99aa2d6c0e78cb88b2b46ac7f284b32359109e30f862707ee05141fa870516de34a466f8d21199608940e784270ee220a4a6093690266556c6864427828a0fdc313861f07ea337c6658b6f1a52089469081cf0bde25a44b8896d106a18ec2a386f30c5a109c1fd87110c5e282434b8d01015a0c9a213c14507ee0fd4313861f19be332c5b78d29044a34840e785ef12d218b441a863b0a8e591c3e8897112da0b84213833d0d7a1abc34b8d010b2a0c9c04d80ad2f1e4aa420d8cb6864f1c1419345958b2a18bc12382492a7a04140ee819121124e647f845ef9a4234a43dd8eb10fa220d4213863b067a151caf245958aea469a298c7c5105a4da2267d3372a3909969aa826528a10a968c48f052cd217da111d55b1db1086e1fe87bf28a105ce228862d260d051610d817304460d9c0a2862728321eb49a384cf054a))) (q (ReplayFast.packedGroup 6 0x276c6dc899d13c332ecafa8b88933b00644ce83f7171208944f08ad90d2a36fc353883f127e421469c86eb2eed278693986e71b79276e308811119762e240a08a750c3e36d212aca9f156a2a0c12a814113af1e0483549b7839e44fc53797de92f300642098d3092eb417c4abc65d0fe9254637a906292731be4430882926d1238e1b3828a91670064311954528690b1e19882db08be3fa206dd4eb01b6263208ec2c7023a3962457c9e306da0d9c6aa8ce107e60cba08ece5d1b62398408e88a78d2a399208ece671cc215ac731811d1aaa1b9c32586a70d3a314c85183fb114e0d9c1d78ce0914f2124a8187c309860fac449c2c329d50476373864b06da047227cd1db07be39da163c2c70d3613e23f9c6d3094113e627c8e6e8d7f1a5c74a44f99d2e1afc27c8e928d7f3a5c8dd86be89f315ac9c38861102a20a43fa84f90be91afe2e383b79d16187c73c432f80321bd4197433f805e5a4a163c69b1d050a9673996bd1d2d095655a8271160109365ae8271177105be00c949081bb0064b6240db8cae5e9206cc3b70549030600c93330d4e128422186bd0da657bca24407187ca1112037c1572ad901b69b5863c80d703a4a7f9441018205ba030c01901265f4c01a92c1004f11e4bbd4025823e0622011d6ff0311006606d835d29420954011801900da00940ad95db00c20372012c06d04aa009c06d806f00d6006401280d900e20b044ff828707ea0b1a06cca1901b501b612a802715160064011816301b601bc036806b004a0cfc13a82c112ae224c457828707ea1fcc06d80dd049a3d4c06c4255804e095406d83f307be111c37192e084ab036c1f9802704aa0b1e349971c84ab036c1ef89d7004e24e44f880db0a8e5b2c10b82c704aa18f2163c5e30bb2279a12ac83710c620d440a93870df227ec5308a250d7e588206cd2e1088d032e94792470cda4a62013c255004e0364a508061aaba01ac06d928d0c1e0b1c06580db00c24cec88e89eb114e25d44bc48a78dd229fa163c97b01b5036612a80270c1e036c01180190c8e08fc53940cb819617a42e888b28197229c2ea89ea80e3036c0118019058d009e4f880272942018406d83d912f21bac1f2933b0bce0f7c88e819911c5009e12a95db0196095406d807100da01ac013801913b6037413a83f3072a229c36e824b0b3e184c24040cba9420954aed89f104aa036c037806b00c227ac16085cd04da032c4a8928b2a4e25e2065c0d9019601b40358157048a031c4534255a9422a2c531813304aa26dc4f88061147a279c4f586e9271e56024dbc0db004600640b1815d07e622da12ad4a11516298c011801904aa27fc0ae4255a9422a2c531813313e25dd452589e72ede17644db89f712f21bac37c869b0d2a21844f089fd102a4cac12a89ec949701c40358a4a9517036c030919107ca0f641ef933b12f225442f086eb14ff06648ca4a6380da01ac0e1807100da01ac13a88a7149726dc1254a2b82724fb24ebc0db00de01ac1a789d693ff036c036806b047e0712126c24d1166171c45749c78c1655a248ec5f103a5036e06d806113f5036ea5080db00c227da06dca2b138e247406d499987fa486c95f40db81b60f54afe88610c961b9c4ff806113321a6c4f049ff93fe0364065806d00d646442f090fb048657ca4e3c9c713fe0364065806d00d6008c00c911d048646540ad8139295657ca4ccc06112f25dec2b3905f1331247632595fd10c2210423286630d3a09b406d83d510d61f5c43087c100c2271c4bc891d07ee460c4cc4a2ba67627fe06d83dd00c227fc06d8a2b00c225e403089f714961a54a4f4a4b8dd6271c37d88610f82433c030867513320ff495f881d2fd21cf2515c3e3223928462e68d14817702ec03d49d784fe0b0244fc3fd08491fce894861f13e10e7e44f918a849b17842ea8a1081b728ac06c80cb04860364065824900da01bc12683c707f6036c10b89c72942018430f89eb147a275a126c0db042e528403089c712f2093452580612b5e0ff44cc40db80c2036c4bc839f13b5036e06d846500de01b469395770499036e4e394a100c201c4037806d01b60f1c1fd8a2b0fe6298c84389eb0dd2085c4dc4a638fe6036c0368a628fe71fcc5154a6394c60cfa515c06d00d628aa531c6f52521036e03080db13ed28ae0e280c726750e7e09994a10dd6055c7dc911c81b7018453191912bb625e406d80d9083a01844f594a100e201bc0368a2b14fe461c8ba918b073e16a414589fa94ff28ac038806f24fe0e94534c5ad248d28ae0368a2b230a16b49404a63a942009c00c858b09064a249d28a4b8c3e28f651e85dd0ba2284251ec9eb0b8e279a515c07100de01b493f918c943b15a488b4a1987ca276a49cc93914d127be0e78a6293bf5cfc22049ab87e6055c1f0937513b624644d549db80d601b40e149ab82ae411c36e859f0c260f8452083f31355270674a869918b9123e34586910666123a4dfc331262526aeb55940d04765baca6d96049343132413249979b961a7c61e49938d3a30c24c1c69b0d3a30ca062c0c51b9125b609d919c929f1b84b6f8599109d252e774973f1f6d25166388c7f0b8e31d2164cf11059237b2162c94505892526a858a0c88df11bc684846919f525167d781e903c64202304c6090c1e1622076c0ed218603ec85a40ed81da) (q (ReplayFast.packedGroup 6 0x6424b429180320a42429c01910a506d600c81b48933006424c494b8032252a5bac01927912d8600c958e825f0064097400b8032002a5adc01925510d3600c834c966700648454b2380325cfa58bc0192e9d2bf600c975695d70064bd34a098032282256cc01921512b3e00c90b2957b0064b7a4a9180325ada53fc0192dd929d600c96ac924b00644924a73803251a2537c0192b79298600c95969497006483e4a4980322922519c0192a79280600c954493f70064a9649f58032536a4f8c01929b9279e00c933290e7006443940e58032039201ac0190069278600c92c093832d1c5318bbc92f30acc35e48178d362bda2c0c14102762ad208ec6570b01030608e80c1102e39bc2a1941492af20648ce4817823a189c08e80c10a86186c8b8881713fa05a44f8454380321a9c522854313ce1afc31582d114924d3483a4817823a03044ab816913821afe35384e10a8657bc16d86d302ff0cc425040c1818205fc73740c1818213ae45386be8183205c275811d148a189c4f3861b22e20304b268019148a1a9c1fa91db2d1651242b281032d620adc8ff40c1948a279c31389af1d2e398473c8d5f0dd20db44ed8a450d4e0fd41ab91db2d16159408180c106161be41fd82c32efa218240bc11d12f2205c453811d12f2205c4f0869b1cce397c67095f5175d27864f0964c93cf006407180d101c241d24f0c01907ee1b8c52286a70c5218ac52486bd04fe3b1a40bce971c163a2c5dc88171326189c73c49db8d3e31724c9c6e9273d25e630d811c914f1a6c45349579d2e39e45198a748d7f1afc7304951843a04e4ac8465d8dd215a437c8861102a417c32e932092731bd44bc49078d363802275c11d1b76370434d8db11b66186c6dc89e102d2264a243c3f7188509561fd84a08293006446d855d0c4a292435e86a722d2282208ec487023a276c737411d8032121c0a4811d04aa13ac8b889070c5a24e42ec8a01129615841b086bd0d4e255a49cc01909d645c431689f5129615841b086bd0d4e1a6474744eb8aba184430f8647047e172212ac48714c204740a4848709d6095449c89e713f651d434e8c08927324e46308bbf1d2219fc582895112af1a6474d495180320f844a8840707e61a9c49f89ed12c20e540a9814d2f4e05bc12d898c9273254449c954d06da1bac4ab4a3d858626324f6c6d70db60dc44ebc4a1265a26324abc56b12ae1be249cc3f313f22ee419781cf1abe1bac49c4255823a052424384eb0c2225ec12a8e831d1231645da8ce704e2050483587b31032467430f8e7484ab052408e861112f6121c27582551d2e3184678937104e2275a12ac56b02920474308897b090e13ac4f389ed04aa55349ab864b270605045dd425584aa27ee34e8b4693db18444bd89e70ad62d7412a8ca70dd6250c3258cec84ab00640e7861112f6236c2ae89af1f8e135c875809b07b627ec12a49e799d628cc9c1499d8d3a3182275c9931b75121e0a4811d0b76121c73886951cdd121e08e8149133a16ec24384eb14fe3a0a4cec0190e420fd44f391712cc618b4ab1894a89d713ac5df899d28ea33c24cec3f50dc627b49638b050cfe3a42275c99d0ad616ec2758a3d0b761a54af88968947b457451e499d933a279c40b45bb80321c841ab86a7151a1af498585610ab2141cb9f87f30d1513ae2dd8a6309d627b434a94270cfe3a3a4f6c3e113d916ee2b5872107ea18442dd89eb12f625e451e9475290d28f65de8b5d2d8e2dd24cece9717722674745867f160227b41f095f119d527b600c872106ae401cabf841704765cfc504970e933b3a5c2b5861113d625ec74a8ceb14663a4c1b392092201121e08e81491b6e370424389e72e05121e2b58dc11b760d5c34a8dbf0d4e26bc5318a8d0d7a34e465d930b0a0e121c9ab4149829239bc4ce89db8d3a31524cec1491c0636cc08e8bb11cd6073c7398e6f133a39b411286951ce2298c67187932a8e0fec38a8e68933b39bc4f59414829326744ed814913da298452596730d3a2d1c51e8c5a9497382c5258e8a94c33a0c34e8c5893db241c34e8817a3763a2a0a4c9db133a04745308a6f02923a246738e812bea2ed20a4c14922e204b434a8a73151a1c1c00c862d0d4e1c541a982150d7a1584283959729d5052600c869513da1a9c5228a8d02920d4c35e85610a0e53ac34582d10da64aa410a84a082931c1c0968149199a38245ce8e050282073c40b84c327dd05260a48cf11d224dc45df822520c9052654881cf029233a47b28926952315ac5ae8bb306ce1ba48a2895790c220544ab8854951b006452286a70d961b341a984a1131a5e7435e82150662513a545c2df1e7e0cc43884a6f94c2298c5378a7f8d2a3a1a537ca6f0d2a29cea15944494df1a547478bbd147a383a531c3f70dc61a9c1a986bd23865d82530ce831d2e382c74585d914972ee451ec1cf0291276e08e89db13ee28964fe89c093ff0a344ff80b0943318442ae864709ae03fc838828d13ff008497d49fd8d3a317a4fdd13f027655d24fbc01911b6157435386bd0c4a188ca3949db823a184408889db13ce27ac4f8c69513db25a45de95f11d3527ae2ae86a72701279e00c88db0c22157445c86470c3e188c52485c92e961af24edc11d0c2204442ae899d1d0633ac5dc93b9042e191a4cec11d1b7637046cf89931b6e) (ReplayFast.packedGroup 6 0x73c4bd8c1f1812140462d9547076e315a280c6a72d7d0cbe12a829f0d3a1a5434d80c109f20fd48ae889b0d26229c54f8db11cbe355419786e7039e22bc67093bb07f6551cbc197bf0e2a2bea27ccbbd168e16ec5d744878dc21bcc2bb87151fd2036a197c3570d4e13e214fc2551b76121c1978ceb17720a7c62e869f0d32398474a89af0a86357c74181cf17760ede38a83fb27750a7e14f80c104aa2ee46dd832f19d620cc1fa8e830d26073c73086971d2a26bc6af93bb07f65ef214fcbb91b760cbc67584871d162c0409c8d5b053e189c741432f890e3a2c12a80c107e626ac197902d0d262c046b18e831cc20edc5dc81cf10c221a410f8771107618f428081ee890f27e412a80c10dc2183c9858c5d0d3e1a647308e950d4e121a267c3db0c5218ac4f38b3284ab095474b80c11b82133c67883670d3a1a5434d8c611d36399c3498543177e04b47448e7f0ada5d7c74c882b0c964812267c2551d2e1a7434a869b18c23a6c5318e66890f157431286bd074f188c5c34255818209547058d9f0d3a1a5434d89071886383c700812d13d6150c5ce8e0510b6381cbaf8e0d183220aa12ac487018209542678817074e1eecb2643a78d361a544a88a8315ee1d34349812d074e150c73e8e8f2c86264a1d3c693025a1a541d38e871cfa36ac74743a78d2604b430986a7148a20fc49f8b97074e3a347428dab1cf50e9eafe88e310c221ac2b387c10fae168c1d386d309420fec9ae9785039e3a023a6c69b1cbe229c11286a70e9a189c5088e5a8e9b397c112874d1cba428c0e78caa95ef0d9c34d8695177a2ebc5db85430d262ed40968bb30b9a1ba482b856d0d9241744304a83971236e46d882250d2604b45088db492a332ec4b48ce116ba150c3498ce7025a073c66f4817899e1a6c34a84870182389430d881712a205245418a9f8d36398a541c3670dce238c9f689c18ace5d224a8cdbf13d636c240bc96913d633820a4c6230291133e24380c119d6133c62e869f1cc21eee1fc8692899f36ec0608bb9102e3a2c1128951025a1eec8168133099e3a0a3ddc0c12ada436c7418e61039e1a5c3c987bb1d2925465dc8e8b044a39e42e68950902f2ee46dd861f1cf2186c74181cf0ada205c099947e902f0304370860f0e0e29042d286d90c460e9c74a86970292398212ac25501822c0440b8a9f1506509c34d8af713d61a4c57f812d044a036468a8afa902f1a7458044878182205c705869d090e241a40bc817138233346a380c11aae1a74b2689fd18b630c430986bf16da316462b8dab839e551a6abc15702225d9430586130e9b1a6c72e8e5f1b621d346aa4d47902e27046668e8b1b7608946a38c5d1b76030434f86991cc23a5430986bf16da3a0c0e78bba9a8f03040ab83f7205a3a0c0e797650436357a40bc0c104aa2c0440b869d153d205e1fb8693102d3336060860f022238946d549519d16345473c49078d361a4c700425584aa241c74b8e111b823334678895107f6351c34a90a30d4e3a6a666c9071d2e26744838e97018204443099362920f09546eb80c1120e380c6ab8d9f199a382409c85e7111d355e7138d57025a1a4c816869b19c2397c6d887a91cb9355e10e8191048e0364900869507ce1bd468589691cfa355c6df4d0b9a161282701c1911bae09547058e8b1ac636ec675813911b1241e12a8dd71c06241cb398e279c4e1a744fe8c5b0e2a0fec4d24e27843a064406c869d18b6345462b49079c0603040888613120e030408886130c16380c12a8dd71c4e229c38a80db042a0b441d7841c9c4f08740c880d90d36397c68a8e5a9c0709540c88dd7048e382c6b1821d1cd6357c1ea92009ab732fc6ad4dd79cda09547018e1119e2370410e81391bae5182701ce271cda380c12a861f0d2a1a6c73989eb1b7e25a44488e7c9ce736c46708e5b112304e44484e6d8182183c0888e279c4a380e30f8191197e36ac6adcd5b1b7536ae060860f0222317434f86991c0509560c88e2713822efc5dc8b9d1b56091c9c58bb704aa1bd41f3920084ab1a545de8255134939ae7058e971d1636ec734c227294927065dc869d0d2a1a6c4e08bae9c4f2ee434e86950d362d1c5de89eb175d3896b2689f713f90b1e25082c701b5380e73089f71d2916c60e785b0865f0fcc4fc832f1abd375e0e7861b1d1136f637a83db088136deab189de876f4b3c96283b69b6715b47af4daf93c2167a6d5cbbf1506179c5db4d639d2e53a47454d5b9d2e2ee473c8b0119d6355e37497469a8f370470883fd1ac534e606792e69a6f034407082429a630ef41604d278c5a039268fd07922da0ba48be4ced99da347c27b84f32179347e94284ff218133b6861929309f64a1a672c4132a022c8a671c62f0f79337e6748ce52a8e339a65fce971602175473c499187fa089c8db899099570fec3c94ca79d1a173473d4ca386f25a3a63fc62517425cf45044c718b02584262fcc890731314e38886cb25b9252e316894a97773a2c73c95471d052e8631189e6929f09043234101820202da00cc019129d23b600c88ec9037006440d49df8032277a2c3c0190b0d161600c858491d3006447448e5803223923e9c0190fa51e8e00c87a2909f00644274231803208c25cbc01925bd2e3600c90e6888300642204b87803251ca5bcc01920a9212e00c884a892f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217c3db8acb167206a413686951d9e33146898cd91a6a2b020d4c6f910c21f040d4911903321a54572854915dd06a637c869706a621a43b2886710862b0c327867105120b0403993e506120b0c88f8a4d156208741dc83a5035119c6339867109261a84a088cf49587336c561849b198d2ce634a8a8f17be2e9c69a8b9495971be442f87b710ce210c43087af12d241fc88c907d16724054249869b161245ac491c55d2bf523161a982e106f609fc86b83f7257a0c3c9f29081048e248c82391e723ea47b48028315213a23148cf492386a60fdc86b92bd04fe248c0c59081061e4f9412382e1208e479c8fa91ed200a459c18a83a5208a262c5655045a102091c13f83f71246062c6bf86f910c2435c1a9837b257a411418793e5210a026c3b88fe3208e07ca842c3f70d2655ea840c3f71135411618793e505c2226c1238cdd23ce47d48f69005062a427407990448f13479c907920105560afc8f690050f1212dc25892072d9a483283fcbf9166a22b44b44b3997fa04e459c507d97c204e458f502ba056546c8cc8e44a0f317a484d4b3387b62cca58ac6dd1629052630d8148919303bc46448bd81f622f2394c5cd0e51154e0748552a0ab03e482a50758aba4ba2835c10d254518060468600a0cb0efc98750638af647027f9c3151fe520262928808971b0ddc5c644278632109a827c03b209d06663758198910b068c44242a787b20a9a21dc60d087506fe07b81be959703cc5654fd186463f4282ac52729b11d460d187508b2b1654b795053918a09da824c9810d2a5092823ccdd0d2a40aca8d919924ed40ae5d38a8f044e2fba80ac13917c22eac804cd3517313fc6568813916fd1656b7c85950bc631d2702ce050bb217345e74fe5815e13526e9cdd30b8e178456f4dd395ba17546e94fe188d259dc3fa8ee69fb717a42e88b1e9f6b02b48984d738dba0e1c6b94f778dc60044b484e238dba15f42bd8a75072d36de236846b1b8535ee0458fb4886318b42184d73a3822c561b88af709222af20b5cecb02d62c5246bc8d71c4511ce1f18abd08e52bae7db862d164523ee71a919d1c5119568808ee68ca70db48d4447395d600bc06e44318de636da0a1c28302a610c209bc6eb0dfa218440a88ff11f62f545ef8f770ad24c840a1813726ae195432984729ae335c46bd8d729ae317642e68d709f5f05048ce490787ea0d3c4834f7797aa46745ef4f659aea171c6be4f3d8dd21bac6be4ee9862a51ea767ceb10f6a21ac37e8ec78dd61b9c6ca4eb1a81e3d2c6a04d7b8b8e35ea74cd5d31e213a5e00f82792c35375e1fa8dd72f853a4e0af8981228131b63178a091f6d315e6368c569d23589c76e4e8dac12584caf896029d171bacb0a4c7f8e1e31fa6bfc6e71afd30669f88c189d0f3a1c614869518553a1e34c869d1b2d3a166f085d515c5317e1b88c5e9d071a745a04d7f8dd21bac6bf4e8181fe0c2a73fccbb2ad939f6aae82af1765229609981f28a9352940f188a48807178c961886b0fae21a441d86eb26ba08942018405287218f42a6854927a539ee08195ea9a8f351c6474e778d3225a24abd75b0282255c3d94e759bae0c1a739c5d10bba3b22737c0cf2dd539b62f485dd162539ae08f983a9cc7037cb2a4e619c22183c31281b49cbb106cc144e5badbe0572713c0ad0a3938962c18e029c23106435790a29c1b2784706442b88561c1a706cb97148138261fc889a9c0f158c2ad94f893d7082c4f54e05aa522f4a701c6f72e592cb6be6821d044a2cb26ebd5eb0615370653e86992849067e81c9141033e48026dfc5610ab203926dec0d101c209226ddd3312dbd276e4ed8e60953f2a7c8e48ec89b632f2434f8b509b5731dc34f8ea29b3f1a5c5834d6386de5ffc6add3312dd1355e2f386fd10d220ec9c64c4d8d3e31326a3c69f1d693456afa8ba698332cac2ec8b128a7314e460c4cf193f65e42673c2db0d1d337e11f90ba999b590c7474cbb8af2182c655d2fd0242181a630c27114f9317638292fc98b71b842bc86de98b32edc01a4c57ad6a3b52627c41901c9310e029830e861b04b41864af782b22bda618c613183e167c2ce8479172d307e309857b13c22e5c23d85a49833158c07249d98a32276428e4c099cf2171c7374bbb8ab603925dbcfdb0b3d2ed62f085dd15692ece800848128d92ebe34a8bd6973b38d434a8e3697131a5458f4b4786ce09b4a0949f9989e27e2580c21501c9077e09081de95ff0fecbdf4afb8a8a3f1a57bc15100690d6e12083d906b6111254fc5d50b8e2c4a541c3772e5127f62098dbc93f35aa462649eb823e23024cec11f0799264e824966492eb104407243bb85060eea439c9751db50f5e1fb836f2eca0f5c439839292eb34acafa8bf692a30904829490787ca22da0c9c19320550276aae946d02660272471c3f50d2502760f6809d03e122be2b58974914f0fcc8d04071847e01c242dc55d1057184432348178a8e476a3a6c60f261514060a093ec89f31844088442d8942105420b86a70dc2184c12a842d16b50ede3538f3e865f1a9c163429f8662036a060c29f1d2e03044ce425586c24d32060c29f1d2e095406083f50d264d8a14fc25501820a7c34e869b065e0edcb2689fd0d7e31621dbc83307ea1a4c72e432f84aa0a7c34e86950d36030427c832f2c9a27f46188613135e) (q (ReplayFast.packedGroup 6 0x165e37585968ce71bac37d88610f5e2ac209ac8c5026a1bac95c86f910be4ce443388430d2a382c71483a31c9904d609a89f902d619360ab854987c6132225ec831061d04d60b5864d0322447c37592b92b8e1be443087af26aa184c34a92771c6a2e9c705813513a61bac37c88610f5e3d2c9aa804710ce210c3fb885f1c9a152432784932c2e1194339856f097a1fe4ae6854d10ad193688f86951c8a345471445978df621843d78a9282d705ac2cb864d28162b4a326c9230b2e19340b5861f165e178c58149238b2e19340b58fdb16051936326816b0bce17a42cb861f1d1d19360b585d50b2e38dc3268de48b2f165c491816b0bd2165c5614ab98d2a58c255ac6951b19165e2cb8ab50d321a545554ab582d617a42cb8a24956304cc549c69526aa33622cbcab51526165c1fb86e302d62ac49638a2a95132a1c2e38a88956b2ad4549816b0d2a53a4a1f4ab5a102165a549c16b0f1317a4060459782d6165c3c48a93156a2ed455c4ab58dd61bec43087af22964d52549c8f90dd61bec430836527da04ccaae86950f5e2a4c2e88cbe8f13165c0b596710f12184c515c6951b3d165e0b58597156a17542f0861f0dd6340c5158bce956b165c0b585e90baa1bac37d88610f5e2ad4aae81330d2a4d546754ab58dd61bec43087af0d2a2a4a2cbc16b0bce1784375859717a628ac683459782d6179c2cb86132ba528ae1b28a2a953f1a5454f4ab18d2a30623c4c789157e25b62f18ab491f31a5456047898dd61bec43087af26aa04ccaad965a8c9b1bac37d885f0f6e0db41fe83a903361cf22cbc5e70dd61bec43087af0b2e556c099935524c5165e2f385d52b250d66067835926260c1a0d4ca49060d05ae0d4864d1b2e3a1c0d4864d1aa61bfc434883b02d604b45c185970dc6591c6c892c72c95165e32681a915a605ac09689690272165c9bf464d82d6187c37f81a910d220ec34a90470c7236322dacc232202309224dd3312a4906a60b5861f0352126c37586f910d220ec66e94a51732591c6f8449b93f206a40b5849b0b6a193430f8788914b36ec0ae478984fe04b41a9830f13a21bac37c886b0fae337421283fb022231b405686270c2919362da849b02d61bac0d4908119ba15dc86b86e30df221ac3eb86f32b9e10941fd8f3f1f6d16d60b5812d0dd606a437c88610f5e25a47a5859784da16d224dc6eb03521be4430881515e62eac727849b1c5a04ec2cb846d1c1d126e0d48af30dd61be443087af175622b44b49081158a39220d4c1a90d2a22944fc41a982d604b40d4827f06a60c3c32692c310d61f5c43087c12306435c37186950936162c62f872523863cfc35e464d89361bac34a86f910c220543268ba715de04ec2cb913f1c7a382c23481691c35193637586f910c21ebc57796a119b116d61f3819e893716d4326869516262f5424d8dd88c9b49e42dac5b50c9a1e2434a88a58d325824555849b18791e264fc864d82d6193434a86eb0df221ac3eb88610f8209fc1fb88f92102460c815898b07f61c947da8c6c8e4b1a5c6e5464d8d2a420437586f9174e2754434883b10c21dc413f83f71c8a40ac705966f1c360d4c0cf830f1ae6026c45283988b6b06a4b0981a902d627e434a80c12c061bac37c885f0f6e21843d7836526aa5f14099955d0d3258244968403191d06a60b586eb0df221843d783e703521a542da8b691582126c66245b5825a3d2c136819e83532ac437586f910c21ebc34a81a8874b18bc69341a999b222b45d3419f86a619320b5c1a9033e05ac6bb8ad31b021c945c1416b833e05ac1d245939e32124c74a416b8b2609fc1fb8d7f033e06a437c886110d61f043eb878902d6460c6f2416b8352067c0b58d7f0df2218440a85b51606480c59a45b58352067c0b58d7f0df21e2442f87b710c2205469a896d173105ae6bf86f910be4ce47658e711dc205ac24985b48f13218440a8e2d15e638dc4b68baa8b27067c4b481a91afe1be443088150f1235dc6b08ad31b02365c09e856908da164a3c4c1a91afe1be443087af033e25a4a119354833f35fc37c8861033e06a440a87890d2a2b446be896d16fd2b0e34a8d5e8f131a546ba43a38ad21bac1d1419f8f12067c9618861102a1a5434c9609155625b4640478995861b8c0cf92c305c20fdc13f8353061e2b2c96391c30d2a091c81587889597218440a86950d2e55ec583896d1d512b0e0d483e70d2a3a4a2c0c58118e22d720cfc1a92c26067c37181a905c20fdc13f8353061e578c96391c3048e1a548238788833f06a41f386951626067c7644ab18d2a2bba1d1c64f2866124c33983a31e89067e0cf97cb1991067e664818d2f6e08140cf454999b239343278548955b1a54b174a939a262f7c4568b1c918b1a5471a46718d2a3bd2326c307061e4af4be0454990c21ebc42f93732c2d06a60d48e8703521524b068d7f0df22184b0587c10d2a1934555915715c9193624d8699187915260d483a593f235fc37c83a5155a126c61f869d1bed0e9642f87b717562a4c8048be0835323141f381a9048e411c90041a9918a0d4c6bf80c103520e942a4864d0d2e19c4491c69515a119c66bf97472e8a350c69d8d3d0d8a1574afd90408c9b32cc65a8cad0c9a1a6c82089231951152634a8b7e874b25a45c18ad32e8e35120d4c0c1118a0f9c1a98d7f0df2) (ReplayFast.packedGroup 6 0xa2c64c81cd1bed0a2e0b5806f051605c437586fb10c21f0434e9609187e51440e7861b19150a2e37581710df621ac3eb816b00de0a2c5fc8f11044a10941fe8df685171a74b048c93187e0894a6a41cd87fa4afc173842282e327e40b5c16b0516152414582e100de05ac0c885010c9a05c437586fb10d61f5c42f87b710c220543e085971dae37c41b683fd28a24afcbb383a9084a46f40e6884503c61e6c8ce88588b2f1bac112873d07fa5ddc6ed41718dd61bec42f87b710c21f045fc8bd717e62e642ec836d07fa514495f97670cba0ea48de811b108a4d940b8450180de0a2c2cb86eb1c9e39246d685011c5a176437c88610ce605a47204673902a22ba280c61302210a2e03785970a020a2c0a4896906ca1bac28086fb10d61f5c9f6867302823b5c9ae83fd1bb519ce37585010df621ac3eb88610f8225a48678bd717e61764339428b8dd61bec43087c112d20d949f68133219e184caad828b113e29042b388550182197c77b8df7118b174467f489f92d20d9437586fb10be1edcbe288610f821dc49f682e1018252d467f88c51be10a2e1b286eb27da04cc309955b17f22ef444f8a410ace0a2c5fe489f8dd61bec5f085d110c221ac3eb87c1219e2fcc339cb9907fa4afca5284230452514a280c96906ca1bac5d58e4f0ce6140471646738ce60d9437586fb27da218409987af14823d2c2b3905c8ce7184c1b286eb1c921bec9f6886102661ebcaad8f4b1c1e4ae471b865f06a64c9c2a386bd1ca61a84b0c459780de19cc2cb816b0c9a569caf3889f1472152475c4a39844a1764a528dce913f01bc339859702d61934ad395e70d36227c2a48f10913f1a6c11285d9294a37da2cbc06f0b2e1bac37d88610f5e25a4ad397872bcd165e2cb86eb0ce61bec43087af00de25a49aa8133219e0d94ab68a410ace1bac37d88610f82569c42a865f1bee17dc783459780de19cc2cb806f0ce625a437586fb10be1edc1b297c510c21dc41708bcb1d72231473245978dd61bec434883b0d362fe478885972c8d19f6112955e8ce701bcadc4137969631d461a8225113d01be339813700de05ac33e86eb0df621a441d867b14722ac434a86992c26582c5798c8e94731bac37d88610f5e28e4b0196132f0e582a51cc6eb0df621843d785770c26167c09993552bfd19f6037861f02d601bc09b86730cfa2ac437586fb10d220ec43087c102d22b4c34a8a3915e637b42fb8efe95e71764b234a398d2a2fbc5f38b950bb215ac51c4ad38dd61bec43087c10d2a2f546ec85f71da119f609686eb0df621ac3eb88610f8219f434a931d07fa460c39e826d219e4f0233ec6eb0df621ac3eb88610f5e15dc309859f02664d5434a8cc52782227a339c9f902d601bc09b867d0ce52b2e1b888728cfb2b2c37586fb10c21f040b48695174e38f42b58da906da073c33e83f0959749e4558c61316d927fe2bb977a8cf7184442d855d0c2e08f44ff84d68ce719ec03781370c2615dc339859e826f01bc30f81369527025c04997b3061528de096889a826f1a5434b8eb5026e165e2f184ea826f28dcae34135a52e1aec937406f80de05ac09b81350b2e10124e9c85b280e41d22cbc9d302ae55b427c8a18826b31ac09b816b0a92165c037ca9300de1bac09a86fb10c220543e086950d32584cb058c81187a33fc8ce4a93826e2a4c0b5854987c61522549c06f026a1bac37d88691076218434a8a931562378c5ef94b11dd92ac62b48a39172a591c6f64a398dd628e2549cdd9225e52c45ea4a39949a19f633e905e946f1a5439295d3296255ea439c6d71e7e26fc388406f826e05ac439806f146e193450c4a3782ae290436e86d50c1e16947bb8c6a925b29945034873826e05ac09a864d0d2a1a64b058c8f296230f242bc5e30ba23bba245c56d2c2d100e3278174826f100c09b84058d2a0e8e7398c08826f100c09b83a30d2a122c0a495fe87473a340a48404826f100c09a81370d2a4f04a52931c826f100c37581350df621ac3eb885f2672219c42186950d2e215caf88bef17be04dc1d1887290af3b545ea935d07fa4c72202d5e32be255ea0b6c40502da0ea2201c40310ae24b434a8699144a1744640492d8d2a1bac37d88610f5e1a64aff96991259215e20186eb026a1bec43087c10f5e030442b85d10d2a2f7c6898de326aa27061fe945103c61cf242bc6eb0df621843d7869510ae24b42458cc510b6085ca52492da6aa27049ab48578d2e1a5433e8a4d0292372a201c13513a6215c201492b970e1af2201c6950d32582c512892d191e24ac20149d38d2a248e46b8eed0bc639e246bc5d10181215e17081350d2a215c5ef8eed146e28e42018e7890af1a5406088572782529466248578dd61bec42f87b710c21f043d7877106ca4d54be2869510ae2fbc67f8dec90af0b8442b88c5aa96100a42bc69517ee2e5432790410cf229322cbc6950d2e3ad42e68ea88a931b8c1fb84c904fe0d4cabe92c702a60c3c1ac80b2826b1a5471a81351c521bac2e386f910c220548ce81330b2e05ac2a489f8892f5b0c46b41358b2e04d40b581570c1e167c2d2857b02ae1a544ea95c708f6307c4fc827d092d165e2cb867b8dd61bec43087af0d2a33645d397871c51165e09a86eb0df621844148597026655b452085670d2a38d466c8e0b1c7a17449ab867b2575))) (q (ReplayFast.packedGroup 6 0x1a7434d87f518cd1a8e63187f50d4535ce4ed869d0d36178c63446a38d463aba6b0c69b0d3a31126a9c69d2442311a6a2d00523ea48448f6920d240e41342568fd09a872bd45548bac9a7b3a6c73384cb1d1134d61fb830e9a0b34140ca8fac945f22bc6ce48cf945e2a5242cc8cf1f75123e2ae92e92ed20a321b9c6e3072e1b7436b86db06e20dcc1ef94e5091e00d426d808310b22e1c16092bd26820a6a509d2b7142600cc64c4d278dc62d841cb4d1595e62f4a683d50501b1340e45c82430c8d33aea668ceb08f933beb78925499b74c1466d4ceb89061b4c1ef4cdd8f165b842904a239ff6288c8fc4cdbadc2191a4b9c0c712e50f7e2a883de99931a5478640858aca512404281c6998f0ae41254cbba9e652cc9e74cb584ca1774631cdab0d361a7463149dbac9a276a5d9d3ff060d2e0e5c18bb31dbd32b66ec8e29149a35d264cc65712f5321e371887a987f1b4c4bd4bb388d211b475f4b8388d611b47534b318d3a3b52554c21f043a392a52fc69d155d28be598822515e928a698396d0944712b48fd4107820e0c3a509d30721924adc0718ce693c75b842ea439f873e4594189497badf61a2a4b9d165073e2b2248cc0310c1622de27392fc90b3037c16b868d05361adc160485394b62cda3c8c4e71975193642c8ede888f284c5178a5f0b86290a1f9c8151446164451443df89be1a421cdcc8d0d3a3c220a1c3df2d96050c1f9930505720e6a194d5110b810a7604c809319da278a0a1c79107be050c1f984472f260a7445b86e3258e1bdc1b783290c9a5b02194d46d08aa2eca14ec143088e1bdc14e843506510a76223879107be050c1f986e32af25ebc37b836f2f260fcc326829d0799111e1ae83f30f220f7c223824110a5229e5548c2718ea321c4db8b4e8f23050c3c8836f081a001cbc9897307be0fccb65869325da30fa3c8c3f307be0d7422389730f2225ec95b88a710a7214c4a58142914f158407f851a90a70fcc4e884068f2325cc48c955907be050c1f996cb06ba229c5c1827b05061e441ca86dd0dae0dcc21896d08f231e44429870f2e1e4c025c1c3f3170525ce1ae814312e63264bc982a3076932661f983df088e25cc11d8143243e252a61fc6f72d8125ce1f983df087e111c98494490e1e1af2467c97321a522a64548fab095a233c0008c3f03ca43ca638c4f31cbd30fe88184ad22093066b6e8c7d0bbe2aba4bdc97b0a22529c35e4b038062120a48ac1c127c922ae817927d096249ea0a1c3df028626ac1f9891511560414b654973897612c48684883910625ca4fccc3f202d245648a814307e6226a48ac14307e627e41cd89150b3625ea48ac14301820fcc34989ab0dc6245406c929a957b2abc6468c2d188232142d88b5493f30fcc0a196cb1356229c4fc80d90d264c24a2480c11356081c12280c907e609ec141893508a225ca4fcc1432d9626ac1f986932612512425289618496030249bc05d0901245635d968b1756111a06cc91501b124d655e8936922b596c4fc43238c26147a0a1c3f30dc60f7c0a18323122a0e6c36b86db009a4c14b558e5a86470ae40a1c3df0646050c1ae8c712d951f4e923819d22e911ce8a685d482870f7c1f981432f2625841b88c1882870c8cb65823507e6558c49a835d114e1b8c383827f04f6050c1ef82a3160605341c58a710fa62464239849902de581449f979d28911f4e1e6932d0da6307ca72979d0fa5322e929924d09524962638c3f30dc610fc1038c6d975657924b9d28f12e640e261fd2410962491260fc68d0d1e02640b74c1986ba28e2604d013246612c49184bd380b6120a191c3df06452ef61208a08976b11f4125432386460d74b6583f30dc610fc1038bab07e610fc387960497574b84a3143e18a0e59b2191c3e107e60c8c15c839b03724e82191c3e107e65b2c1ae823516060c8cbc98b83922a0dc451c432384fe28941c5814307e6558c13f80b12f7a0a8c49a917106ba0f840c886e317060c8cadb824b0e165332191c35d083e0c8a5c1c3e10322107c5c14b03a6ea2c0a5c1c6b506452db690a90a705d248d25aec41516b52ce659c901d095e406a59cc4b309764942597d01f24a612c492c407981e60d14a218078964349ac93484ad204d118eadb8462962756ac77e8ee50b8a3a6a581d75503852bce018802102b92b4e06780df04892b0e253824a9447205434a859114452ae601d803900012ad6252824a9473419c21f48abab62021c0ac839a8cbb33bc32e88ab206d27e64fc85e50b962c824fccb310ba63bca441c883206e12bc81948838966220a49bcaf7072922be34a8d988bab1754944489f96423bcc10f8be290b32fec6fc8d99126e3c22397c6951e350c8e94c903924de491c862832301e61cbca73465da9de12a4818464d87260e5402c92ea8bab40e4256928e89af184442d855d09ae165e45c94168a9317a42e88b1c8a033aa42ea8b06836b184431288db1c2206d226bc55d09ad0ea626e8a7e839b1ba4b19406f80de07346c4806f039a36445c18d53116a178c6b043598bba57c2178c35901665c52173d4070162157c323428b99662dfc6ba8f652be1073603781cd1572052474341cd80de073455a85e31585073603786951aa2363437f8869107605c6b238b7e82d70bc4214406f82d601bc37581710df6218443587c10fae) (q (ReplayFast.packedGroup 6 0x56cc4bd93e113e228044fd8dbf29d65f6450980c1058e55c419785ff05462a0c1e6907913d63514815869b0d3a2d2209bca45092e03741b786e32aae04c409b815902a224a209bc6f50942106c3538a451c22322457982d729d614f40728b8711161af498396631a2a278c0604131aaae1bd42508a450d4e38441b786e30776055c0a68c1f12f6402c7f482db00664e24564858881bb050c03786a7026e25e4141827b01ba291424b86e30262062c4f083510d2615641c886f31f6e21747f492d329d50d46163832f0aa21b4c64c845309c62634abb84e68317125c0a1806f01ba04dc35389790506062c49f855d0ac2120c0608a132b62598c2ea418b826209ec0a186e3058e0cbc2a886d3006226340c5900b2b6656d499682b9019e037c2e4824312e504c6371861b0d7e04c41c8870706a217fca7543518d4e25e473795b282631afc30d862713da1a9c4bc8283148a0e5438285852fb604c430294eb1cde0b6a09bc0dd028601bc52286a7092e1b8c4f6839707261c1409b815902a2307c0b7900b0d160e7c3c884db09ca2e1c1af86bb1a0618bc24f80d906a11e4680586a709ca5c6c32ac0332f49139635e96e105810e7e3538a4502b205440b7868b183e1e442728af70c560b545c380e50d7a0424160413780de1a9c09b8fb70c5e0b1c19a841d2c82345466e413795e63224099806f073e15440608a130b92345466e89d304961aec09b82c105861d7c2dac7f31319154635385b5065e1af4369971b13190e7e5798a450d4e186c35f8b110c5618a42518b870d7a360406040dd828601bc5228497073e03740ab8e2313da5e6c1ca439f828601bc52286a7092e1b8c379862d0c4e3edc3178b87083a0cbc35e8331127e40d4a7585070e0e0b9c15c8a7507225bba173c6a71f6e050c317841d0662263436c862d0dc6189c379832f127e29145c39307066a0b04a40837281bb050c0378a450d4e125c3718655073e22642a8801f005e00cc1b8865901ba0e5c34587052f4a45c467582e68aa3125c0a1806f0caa0e7c52286a713ae0e5c0a9814d183e00d42a88cb50181226630d91708cab050c0378497010b1a9c4bc81430dc602142ac832f0da62634ad980df057240d492a45598aba1564273898d0da6460425044e7ab66037c318408584f61afc04284e71931021630d86a712f2291453a814d0c5202122dac32f113230fa1cfc14300de291435384970dc60e7c00f802f00660dc432c8c1f01ba0e5c34582c320160b54382813315925e940608ceb026e0b9e1739074826f35fc37c886110d620543eb8137195a467432a41378d3a354c2da8a4d026e412c61b4ac9948a13943158b870447088c072439f948a1a9c0a189d7072e054c0a68c1f006a402c996971b0aa21af41609035035e0e7a4ebc6d70db6275a550c549197d15febcd93748833137432d857e87931bd420c8299079122de0928e028b0b09ec2c288b714e925ee0b780351d7a25ea54ec7050646196c01a86df0b325cca476ce2311da3f5c9988d26930725fc62d89c726622d82191c4791d7a0c8c9f3953a92a71ba43738ef492531bd40b786df22be0a5c4f045b18ece075224bc14307aa01bc24b85b111f71a9c371861b0c1e1c1c720838d065e1b5436985a3131a1a2c884971b2e2516c60a183d500de291424b86e3114e0b1c2d890da914f229c1ea8a450d4e050c37188fb0d26184c1c685a50b3e11ec36a857d13c2307c25082d529c123ee353832f0da60aec35e979d2d1618c2453d02d071a55b22d8c5770dc60e1c0a8815902de549224bc14307aa01bc1f186e3056e125c2d882c7162235fc4538247205623ec8f3943905de30a455542c78d4e1bcc31382c6914f358455089828b63125c0a183d500de0f8c35f96630b6240ac47d88a7187923ee71688fa914f52945688b7f1aea5d8c6c345b1856e16c4617806f0d7e229c6bf869d16862a6c61c92731869229e0378a450d4e18b47db862f170e0fec20e86bd066253ac4c58509276a24a454d45b180de1afc45389530d3a30745a28a9d189616c46244953848e1a9c49f86bf148a0adc379862d1f6e18bc5c3841d03ba1af419882bf260e03044c694eb0db21414284906d125222a45a248a780de1afc4a98d7f0dfa21ac34e87d7114e04dc61148a78d3a229c6138c25168219fc54c48a78dfa1a7443083fd0ce6229c5a68d57154d254e03786bf048e1a9c49f8a450de618b47db862f170e10740ee86bd06620afc98380c1131a53ac36c90e30a0a142434e906d02ce22a44a98b40892f050c1ea806f0d4e0f8c30d861f1c8203042e484972ffa35fc37e886118c620547f044979afe1be4430849718c61a6c5c58dc724e62b6a24bc8151afe2a8424b8af10c96417c6a68b731a9644fc5644af19c7e38ac578913f17512a86550869b0d3a0ff46104e418aba577a4a9c36d07fa254a61ecae51a8237645ca8de90dd649ca614cc3d191e39a46144e378c96417a716cba71c5204ec5774d8188fa278a47dcba71c8a35447148aef259e1bac93988611c7a205431388fa844f089c10e8bf498cf36046334e0f8d3a2d12617c69d185d26466208aaf132232126d5cb371b3237e44c88ef89b3f1a6c634c69d18d12a8634e869b1ac22d241dc8aa09b2f58ec73f4aa99552350c1138bf49b0357247614c67ab923c72351c6a318c6) (ReplayFast.packedGroup 6 0x4bd2007c493160900360cf838d001a09fc1fb957d21ae0d4c0b486d70db60dc45458419061d00360cf838d001a02141b783c9001e18bc316818302631a9c5228dbf1255003e1c68085001e067c098857e829b1bd472e413186de0f2437a86a7148a128420d81531b7e04c4a2c80250799003e1c6808506de0f2437a819f0dc64dd4aab870504f60a0c0a8814d0c5e054c6ad800f005a0eec0c541538d4e29146df897882a31afc26e89830cb6062c2c3414d810a0e34aab828326ea1c1437a836f033e1b8c2ba83df029a5334060876d198e4f9ca678ebd0a3d053637a836f001a050c37180c10eda053419480931486243453b887d11110536aab819f0aba0e7c3538978810b0e340428627029a15fc0a186f302fe187c37186a70e2a1324a758335019e0d2c35e83e10e0e0e4417384e4829b0e34042800d0aea05340c181430de605fc0cf86e306e629144f6811d131a29d436c817a829b050c00680850c3e0e1c042862d0de6067c3718ab10d2615dc0a6815102b20e241918a28829b021486d819e810b00340cf8585001a060c0ab83d522e20e641cb8153029a050c0cf838d001a1b8c35389ed010a24fc60f8393076e0b6c2a3869d18822d546428c8d13de32521cbc399071a00341cb818282af067c0068585001a0e641c681570306067c1b983df8d4e15644bc43d58732067c1c6861b11b6212c37192c70aba18441ea83890c4a188c5c386bd0d4e1c24b4a89d887ab0e5c1ea8fe720ea1e2c97d8031004241c4b2f43d591b6212c2ae83d50062114c97a878b12d6597a1ead2fb21b90e660a1800d07aa0f7c34e839887ab067c0a1861b0aba184450c8d030d4e05be1af888a801f1c14474803502de118422b800e876f394424d864c87330e64628438d833e1b8c1f1838d04fe0fdc86b83530d260c3c8e18c5f076e1af21c6c4e30c4e050c00683d507c60e34271861f070f0e1c34e83f282ff15440bf84c887e72a8c1f944e3871a050c1f183d5033e003427185830b0b1afc0c1458396220f7c34e8abc89c73904353861b09ad0e360cf84e30d260e3486d44e3833e050c1f183d5001a1a4c1c6956d09c60f7c4538ca089c723ec50c43f3985a31045aa8c7d18a22abc64683fd136d0ebe064808685430a841e3432986de4dd4aab870504f60a0c47642a597060a92178c6971d81067e1d7819f09c6054c19483f304fe0fdcabe837105e10ebe0cf84e302a60ca40a183f3075e09fc1fb957d0dae2ecc16884c9a9c2128224dcdf907fa36621cbc4c913da02141cb438b8db2195c24085a2833f126c1b7832909c60e2c1c4819f07e5138e00683291341126e00683292afa099224bc58309350e66616899119290e1e728902b09c50ca62c28399071a125c15d82b707c61b8c2c986f30652310c452432987aa1bcc1c386e30aee5494478832921c5164e2c28399071a0afc15d82b707c6166c060830f1062164a2cdc58507320e3415f82bb056e056408880c10b360c3c059883101a22ad22c9caf3263e128c1254399892e0adc2c283f721ae2b2c1cc4589a212115432d4585892e15fe00681828aa34b349cd871089c73c245fd8df90d82366225ed6632be50f7e1ef8e50892f0aec15b83f31a6a0444247c6a70c7e1af2234c13715e9106635386bd269e1a2a1f9c00d04c90f7e6d58f12876b1a34347865709d104de57483fd15a9003609b800d02860ebc531806e826f00340a183af00de0fdc13f81370d4e0d4c25e86bc826f050c00683af00de0fdc13f83990dae1b6c250916113190376200910c801b04dc06e836f092e11a41ef800d076a00ac01683bb8cb624ba1dac6130dee0dbc3718e110c5a18bc3138d5b0d264f2c0728b871b7e1474a9d878b015611e401a8a75110d003624b80dd026e11a41ef800d076a534c65d400d91b6184433d800c876b0f7c234813701ba125c1da83bb111a00321ddc6e30e0a358a006c6f706de1b8c20c955707760fcc1418ff708aa003220ccaf31912345420c88b7299e014c0ae43f38dee0dbc37183bb1fee27621ddc6e32aae356c53a43b58dc603741b7813708d20f7c1da829708320eec37b84970c5a18bc9e594cd091e00b40c5865b0e0a2c6c9ba856702660fcc43093871265123e14c8dbf2a760a8c7f643df88d204dc06e849707be123c1cf965b02ae138c06085d10bc628d2247c46901ba125c1ef8137091e0e7e46d884b073d123e23480dd092e0f7c09b848f073d138e711857e873f0dbc37186f5073e1a4c14b84e30546555a271c6e302b2054454e448f87be11a40ab813701ba125caab827b0c260eec1b781430dea23b404a809310fa2304b0443df88d204dc06e84e322e2184442d83df047a0eec058848e89cf189450444e3826e584c271886110be205499c8137144a139c06e836f092e1b8c37a88390eda154434c8c81192e0734249867924cd15461b786f51e323bdc373919d0b2615a42d9813302ce5b04aab44e78d2a1a749018c8289c71be49c386e90ce23bea234c13718d50f7e54f96d286770ceca41439f8dea41cc9988992872b1264346435188fa318c4ed88a90d4611a42368bc885b70b6ca1684832a750b6e38286bd29f633ac290418b805a120cb99416f82de0f7c01a40c3983e025c0b780c3006904de06e836f092e050c37186f51c221a9c52284a1083604dc13d828312f2)))) (q (q (ReplayFast.packedGroup 6 0x2f2a1bec69b03161a741be8487072e13b21b8c6250d4e29141b8439781820d64501839689db25541cb4487981630cc63189570c3e31921bec37d072e2d221dbc141070a19849b743978c4a1a9c1b8ce1111650b26370902d065d062e080818b0d360034164869d06e21bac37d886110ce1ebc3fb8f4b076e040400682c906e21bac37d806f0d4e21a441d8fb90d3a030424383530d7a151c27686eb0df621a441d88610f820e5c2f19646872f0e5c6e481e329a913b63758bc70bc64ca2243cd9f169235ccb2343b7820201bc6228e1906a61a9c35e8e1d0a8e380433085e3256a38541cac62704f90dc6080869d00de359c6a48b77184208941a986a70d7a35ac2a395fd1aaa21a42f1874a859301bc6678ca919f22d7c37582250df61cf443483fb10761a9cb238fb70b9a33d2134d63519ed098607b819283171a6c30d861f018235fc00681010df6218442f87af0f820964130940f2832197c099976b0ace09a4520818b2eb635944628e9c84d3385c2b68e1484c334ec6e68dc71b66371212ccccf19522d7c65e85f719ed092e06f833107290406134810104c20dc41f282590496030465d85e30ba2365c5f78c8f1bda3bb477f86f3090e073c2a88575059246fa1b8c10104c20964125837084c30fd4130437186ba3b1c63586f92bca21a42a3883b0c6e351a080c10104d345742d94267ae8e372a080c24b04b204041a783f5001a5f0c8ff8a0d0c9a099cae08671106640fc16f803322123a5c13480d102061fcc1b84101a9da3b1c00685e10df2218443487af10761454a8f8c6b001a2604099835d0d4e5794ab681010a8e5a2c0ee863d0ff636c2130d56307ca13b212cc259076e0d3c12597c323fe09841f296712cb61934237c6e10de615dc13d43b788de096612c834f22ba003412597c323fe4af450682c107ca1bfc43087af0d360edc326d5e502065baa12cc25906ba31acaf286ff0a8e4c9a2d9c9af18d50eae1b29355075604cc911451596562fbc4568d8c876f1a541db4261a3fe2834be1835d2afe401c32682c10f92098428a446f84b2178c4ed42598d3631a4125c24b06ba0964209841884b3092cbc9846f07b20d7473e860f0826189457d8e11088a09044ad8259107111be125873907b25e4c0af882b130211f489d85b308dd20ae125979302be1ce41ec861f105617248a08c61245520ae12587392f2619ea39cc35d07b21c84be183f5200e55fc4a88e9708222494b8684990ab6476a2d9c5b32ff2249c631467b8d3a1a6c60544ed869e0fd48ff8e97141a28e2230c60f010e5f4402689c684970d74125872107ea31fc1a8c72123b6222c2ad8b2306a10f3610a8a6086a3190cbc8424b86ba0034060824b0bd2174430f835100e301c4387882a86a32aec5528acd0cf62c72125c61b06a21a9c35684ed0d6a092c307889b1f620f34323424b8d6a03041ae847d0c3e56dc12582ad0f160afc6459295245643149379297062a1ce21a8c35d06a220ac0384351801a186c1a8860f0c4a188c90f88390daa1c4420a8b1708c120e62cf8bb70b3a5f640ad482b91161af42ad8ce486a3187c6bf86f910c22054635800d02be0d7452295e50202222c2ad8b230c4a190c22282bf03ba0d42404c5791231099e13388728feb00c471247f38dc259723c8c7052bb9009e2bd80268ec714f43b144878c4e121a218c3e50861018602980608e9b1134404472786ae375a36bc41f165910b6522842c8d830a8c8bb435198d6284c1a846a384761112347c4ad1f2d1a0e6098c0f2a8e304233ccc03180a305c6078c0d06da192c33c467b84e2433a33cc5c7143919ce5ca8dd923e6378a338c6712bc61c6c5154671966a1c6c76e464daafe401c98480ff124918fe370874c8bc3305434f8cfa8b67318c2f097fa8b371a6c631869f191e3054afa8b50853b197414e438d80a60e322c9c86910763ae470f96471795163ea5a8ccc8b0f15dc47245858c1e451c22b45839bc2178c6da457f8ada5daa2acc7f52642343caf88bda835309ec0d445158ae2070a272c6f50941138e22f868a89370d7420c44619402191a220c5772ab62edc2204457aaba40042bb8441855e380c0ad4421adae60ec1e34419847e1a0a1fbc4130dea11021f9d6f718e90f8e2ee858e87c35aec01a43df88ca48a21eac62517410f3611c8bbc877733e42f18ce0876f25a45e58d6d115a2c221ccc3990bc659821a4c043207209dc1a4884c873f4cf4a73422f862e1084117431b8636512a1cccd110ba233a21cbcd671c3251446e44237846e08f424c4393838e070c102818e87230e3c93740a784a23fcc053438d97661e6406782de871317743fa438788aa0a7a125c6b504950dce374891a86030c040568b5a810b2a440428a3310550dc656180c0868f0334b2c4329942e3e9c32343239652132c58540c38d4e030a173cebf1e12132c78e42db8e1e22ca14fc25d2a290a0e63b8c7318f258ac71b427d8de609f438a427f8bb219ca13ec29f099109eeae78a8a84371bac1b68726833f033c1a383311cea0c2c28a86bc8317062c5e7856d17a105ee0bd8e84831715ac2b48bda802300441fb839304fa24d20bfc225043505ee2f385cd15bd05a62b6969c82b33c4c5fd82251ca104060808fa70d79055e35394eb0d161b4c0bf415397ea2f642e18be282a3015cb8a40859522) (q (ReplayFast.packedGroup 6 0x101c04283970d3a29f47e78a990e36308a1cbce8b0d3a2a5c606927318210d362ae86a72bca189431182550699099e114855d2c1e1a9cb0240858c3a099c27086a90d5602121c4c5432c110c4e1fa92c92aed0a2e1fa8d912bea1a4c6bb427d920e508a134d64516a5099e2ae861d11b6184412a86bd051a13644f34259968257c46114229801a08a212bc46d0711002e39091db200e55fc3548241001508a634d8229020209b48678d6b020209b476283671a7508a634d822919521bac37d8861108204041368cfd0c96198c23288610f8233842368cf304b217c413442298d36040465486eb0df6218434e8c0b07ea1a544b487c112aa0d5caf28e7b061632f416182d106da0fac1fd8cf083174424bd44173898617d2080c00d0202062c0d48e1b179208a475a822502e6284475441738352062c67d8257179208a475a81011c3657d475186271d5e15dc67d8bc9044a372cba887a902662c1cab081732e3d095e0d4818b0202386c5e482291d6a35a4112873d07fa372a114c00d031606a467d82290352062c5e48a0704ae187c7308b070a02254c1334257890e3a8a114c1a9031604045e48cfb1ad201bc30f8ea923e63a8c7e7813314821a9c10dc6d909c506a60068101031606a410d827d0d2e0c4c12b82291dee3a641128a108453062c0d48697043609f408083130452095c1cb86e923e61bec43088690f8220ec1dd828b0dea365c25080db08470fecbcf43bb98ae591c76a43978316378c77686f52bea08942508ec907f6365c3c981cf1dcd095e5f78bdf17f21bd435384a107f61452114c18b16d208a412b43139c6a391437485cd0df221a441d96511c1509f60c58697043609f40d4869f0626570477b8a6517f20d9c37491f327da3b7409c8e6116690c4e080839706e20c4a13ecdf706e2265a10dc00d043508862e694a4843709f434f86970352086c11042579a26415c691422990d220ec12b422183163cf437d8869107608841148f3d0df621a441d88610f82095c7e789c1051737b4130c67d1bc5095e689867d1a4508a66be867d1b19088679e8b6917de45fc5bf8b95219e529452683fd0452094c9f9881c8437088413e81a9020201bc0c58f3d04361bec43087c11052095c080818b1e7a1bec43087c100de098414592bf0586365c06d428b91ae378a130cf3d0df621843e0806f0c361a9c130945119fe073c7e78d1a84c31ebc79e8cc51bd2378ca8f83650ada04cc42a8a410c92138a12bccb31afa350430d83671b0e15b40e785fb07e2130c449421b8c66162c0c58b6916fe1bec8678fcf172a21ac02383fd04361f5c39e8261084508860d4869f04fa1a5c1dd818b1e7a1bec43587d710be1edc43087c10516123c1fe92bf2ece1094211825704424fca247c67319890eee0d4818b1e7a2f7c5ea86fb10c22054b3b8bb88627062c6d88c63182a47cc640427d820206a40c58f3d174e38d418983bb001a36a466c827d1c8a173482b88d310c204cc414975f2ada38f213eccd91b521bec7e78861026620a4520956d0ace5d7471e41a9801a0404247806f0dee09f42bb86e114ca06a4635448f84fa1b842a886f70c4e0cbc522848e8aa304041ca448f825a1b84316862f0e0e2924247830e84fb09f40c595c10d2e2fe476e835909d509f613e861f0b3604b45498e110c5a18bc52480e50a470c3c08195e484fb09f434f818b0a4615442c9835902823f3c6af45938316318c6ba812d0dd61bec430886b0f821f5c8c18dd88aa3062c6598c150dd604b437d886110d61f043eb91831989148e0c58b7f1b621bac09686fb10c221ac3e087d723062e5213ec00d0202062c2a8810103160eec6d485231c8a164c66c827d0bc204cc44785e31c1509f666c8d510dd63ee4099956d04f9164e080818b19b22e9c57781390a4639142f3888f1b51148e1dd86e10c1e16cc29143bb801a0eea2a8c6971c9d148e080818b18990eee080818b07762e9a276c12d07f10eee66c8e290282249c2ee8e0a871b0e34b8a437d89264a92164c6250932428c3118c4e83170034276837d0dc21a6c0c581010d2a0b246358a0b0dea0eec7558577035304b4317862d03510eee75c90570b9a164a164c1010d3613b41be818b07760b2429185510c161bd432686710dea128406d83fb0586530c3e187c110c61f44afe935d1d6d19c66e484a11b9a0fec8e3464d9b42385c25081cf1c3a0fecbc285f7a68657f22f0d0872ba255822a8c37d0dc2062c2a885e10dea384452287070942036c20d82f7068e2d6a2f0c6e10b6704b438345519b2e0df2291c6e102022e7c5e386f50d4e12841fd89a5150a14545e186270c5a421c3b1868b0cae4c1a28ac6e90b9a1c8a164c3f90dea0b221ddc1010d3613b40c58ccf16be33e4353822521460fec1dd898a89db13b41be869b0316040434a89691416387c5e58dcf1cc2186c5848523043a5192276c37d031604041cbc3711c110df6006869b06fa13b41cb94870d2a3a94afa8eb889db0df434d818b020213b428a86f509420fec2a88e131b863a8411287931422073c74e86271d3d1546afa83591cbd14566678cf319f21bd42ec82251a1513b634e8675173e2f1c5c58b5f1782176437a836709421bfc9ea83fb10c221a413786a50f8220ec31b97f529850df634d837d290e0e5c34a8ea5090f0d6406043978d2a) (ReplayFast.packedGroup 6 0xebe00d83ae8d1f190ca244679957201ea0a9ce0502a503fe07f95ea8aab03e42aa465d862a467a0a8c05d02a117566cf8d468ab3096c00682868a330f94abf4515893e2954b6685188a0f328c25344a58b7216fc12e441d819e033420e44638a4a13cc43840b581f64f4c3a182e109e202d2210c5070e0d0fdeaf9907707ee40a40d08fd287ef41dc7de8fc087d3481c90684ad20090ef61a396ea84ff0074581413593c2168206cc275040a062400e8031025614542414067a17e3ecc25690bc801f0364007965b248e0ef437a827f018240e492380671c22561c94785d5096204d494b833d062a03cc35a82c125325ea44fd852f0cda0b8490085fd0cf24f4a1dec39d27ca0af415c90c524de48ac14cc315291d089e157815b14fe267206cc299001e596c7c682ad20721bd406095870baa4a3c25892970d6a428c1de841b0a6e11546df863108fa58dcab6400f802a0364ac3928f01b2091c9008d43113e089c00786d68797047c06343c5a63257a2076c6d50ab100561ec86f50826108415483d90dea4574209842120160a6457d84a507ee1c14381827f0182118c20f844525e208244fd8a3321ea03b432e97a9002a0f2c86a8b8d006e016c1f483c52ada29f21e2c39d1f5a244c68f8d0528ba230a00ac20b078a062400a97d88d0700bc00e8286878b0f14011467983f207dc8c5820b23a50fa689c912521de0fa4887467387f6401a338ca7f11d119be7408e748cc30974243464d937e0c2a324c2310611166e37b859a87130e245cb45f58aba0c9a2f7cc0102823b922f3cee302822ffa2f0c3f507ed10066df92610a350006000840105da448a162c0930036025c0158095086e24f414382c5221a43a420083e9086a444a145c2a305520a2a1cbcb5502722aba1adc35d072e0d6c22284992e9917160e78d208b67073cbc2459b86ee5caa011c023266206222c9c0e50932496c673458395f618c2119c3750465155e0068456851b034426d85570519140623685008ae71a8433745598db21b744c9455188da33ca28ad4bf09021682273c5c509cd140624986ed10dd139e2b486ed1101138e24f8ff90a3d137e32b90e289b3156ca37448fa35e1672243d5cf176508ce13c823288f31bd419744639f8e104c1ad84e6885b078c9ad442380b20a1a1f9c4db19cd0fae1ba88648777215c65343998c26451a041c41b1b7d017e041805e872f08e4bcb405f815e055423d805e871311e449f84df08c50d36af284a1042a36fa145c097298d09fe0178375052e599213ec39f218909a615b900684b31a3c7ce4229882e2d720b6c6951b1105a624c924e82330fd413f407d801a01f2042c4650cc501f6114808500de150c12c8a8d05c219d40a482831afe05a413486fb10c221a43d787c110760a2c13e836526aa433c139826f00fa2704b2385cd0b0501f637d885f0f6e5f1443087c100fa197c42a81190ada15cc5c788f3002e4afcbb3879f108901f65c88bdb257e5144bb3816d108a045c03e427d810a01bc11485431afe09a437d88691076217c13e8d592c8d09f65b88b7b16fa2e042b6827c8517021403782290a86052454682831afe09a437d886910760d4c95c96752bc909a66bf80852daa09a437d93ed10c2217c3e0828b069a27046f38de11b6637ba1a6cbe517e236cc5ee428b9a7e363c6c2827d8c965daa134cda71a9e2e9471d8e471c66192c2b6894282d3021403782290a8609640a48a8d050635fc134827d0df62184434816910760e64b2342838d4e04b438a862f0e0e067c20e427d80de335465285ef19721bacaa386fb19a6218438a87c120c109a668c8cb116ce335c66186eb039e1bec9a1945084cf192c82041d791b6157430884e104fe4cac28e8057015a0c0c17e86bd002a2de40eb849884b308a404287bb04ce08a4042806f0a86030434e85950dfe218440a826904b2433c37580c10b2a1bfc430881504d2291435386610cbe0fcc9ab827d0ab258ac639427d8c5a18bc9948547125509a660682571821099e114808513ee01ba042c00d0d2a099c37080850452184c9854267810a09a4133827d05160a0c430428bae6e1bfa141c08504d2099c13e82290f5e1f04141828b26aa433ca1193af04da5efc21197c2850720543d7872107ea08a45cc8bf317ae503c2ec826d0cc23ed4990894b17c109f66c486eb04fa3ee213fc60d09c24d4c36786cd2a7257bc10786ab093236fc7134269810a25a4133c5bb045105a65ac8b5716ca2dac5b1836d02d1021611480850c26099c134827f0d3a324c61586eb219e1bec1cb865f0266556c1ae80c12c86320c64e93272082151cafd427f845210b435386d50da61a2cb0285052ef509a61338229010a101c2ae8cdf0c3e0d346c480c10dd63f6c37c88610f5e1a741344267845202144b482670a8610b4379869d167e301460881cf0d05099e114840706990216042826704fe0a0c34e8c7b2bea324a141c40704520e2437583bb0d3a1a9c12a894b128a57c437c8c35050621821ddc54304510e2620382290d4e09544a58d710d3a096213fc407045225a413f86eb0d4e09544a5869d0cf109fe34e8c0284cf3a0c13386eb0d3a1bec5a18b4b169a2d3c13f886084cf0e241144085845218442ae942904ce02144b494231b121bac9aa87b510d65b6c37c43978d3a3f3c61540858452))) (q (ReplayFast.packedGroup 6 0x12cc14a414f8a0a490c29585130526429c0d08069248e13c400c91750b5a03040a784b304b5053e8f49175008a053c0e282b9057a485491b90a10e761cdc3ae81bf0f1e097491e41a1a48e01140d085130a0a429c92181a3260a06b480b9175096616b414acf9522f5068e00c820904890686bbd96350aee4bca0cbd23f13fe4b44920816189560302022c019032206848f48045202e1f4c1028245034247a402290170fa6491c0d1911b14e200640c88205023e090c0a194ac8217003400a818c808b0114922819128fa06848f4810b0c8a05842d2804d001a04920b0d247008a49140c896e12236003429c85e92595042e0229245032251f40d091e91ee6042c88d804d001a0584092c15f02b604942ce41618e0a2eac12382072819042e92381a123d2065c9779174808b01140c893e5008a06848f482952236501c02987c9202e05840c88019021608144af92ed062609120b0c045034247a400c8f7302c206443e494070a2e11fc10287d282171f4c80b40458216011491f819100321f4c12dc879202d042e0858191034247a410281890052063400c800d002a090a0b0c5bf2235042e0d091e9040a064400c810b030e527400e911b248e068c04390168217058412d810a852b16fc80b410ba23606848f48205032200647b993c50486557400392cb0566042c080425b8b3606848f4820502c2011491f81910032016c121815b086a0dbc1e74161808a48fc0c8801910f20582051c0ef285e028a0b0c045247e00340d091e9202e0b0402e92470fa6068c98a911a809f12ec9234045a14e03bc0c8801909fe011425484b72482405c15c8087057a4854010923705da4284864873f24921eac18c8340808b429c27f804508ca151c027825b05b20a5404c92430a361134238800d0b1600a400d819112aa058409e911a852b405c27f80ef034247a4252959b05290b660279017214e1f942f3425b809e405c91b90a7067e13fc39d87ff10162134850925705c20b9490a9249246a096c343833305b2490c33a933e809f429c3548021009e485427f82bd246e42843a087cd24ae4924864867e8d53064400c80868cff491c43f9240894b14a456c92488343068425241a589fe416a0d0c1a52236068492341a5834a405c0c8804d023e180e006815a8bcf1cd47ae45bf8346491a00cc01901811296923819b22e91256006816288ab14949214449a37217c4a009174867f4ff47ae41a5834a491a12fc49f2485006600c9245248e12d491f84af2482034496c425d944e46e20e3c4b9096648fca539240824f57b485082e105ca4854343923480330064087c6b52491006692380e7021e042408190a7021a47a400c923f202e00e425c986f038e1cb49f59237024e46e40f285530142221491a82e1223601642ac41278e56043c91b83190212405c0318103214e022c08691e901ce09740df883d247a07e48ba8127144d0976297852d24824adc92141c78e5a4fac91b921510ea4284a10911b09f60794921918f2371006608792370632042480b80630206429c01c808b021a47a40738f7325b649042979247096661bc395872d0e661f9c0df883d27d61eac91e81f703f246e48ba8019242a50841768fde8033049c084810d019200640e390fd04161bdc1df84a516c1006609380c90032169c2df85b9092a11244274019824e042408680cd01923ea483283c316c2115412f825d0032180c19f4581a76610fa2abc00d1a1114e62c094308a6306541cf43518d523f32178c06f1cae36741fe8dfe85df15ac0a0941e823304646fe417f8ee61dd499a87d505de0e1208cc1191caa14c46cd83fd001a34cc5ff82f11e2a08940bf835108490bc61788c9e8a6314e427283fb193e003469981191caa2ffc1788f15044a10943c983518fa2073c3d78f0b283204ccab685e685e30d443538f1f02920bc21a8c3530d7a15741a84119823237f21a8c5571d8104665ff81190a72327c1ab86a706a1046636b8ee302323c2c0e78c9f1e2a19fc59d800d1a6614c457f97848daf327c78d83f50d26497208ccc9f0a723c6c53b811924b9176e4a586a704a9164e1ec957e8aaf1a6c78d45398e5e3c7a266c98100fa4b2a24dcbb5018110de006896888231814bd2435b8a6e2c0206ec69b156d000600080dc858b007c52942a9811e538a153c2a70552400c2579004855312c4259920e854f482c7ff84bb24190a1e59c8b2e84830af481d866d0552405a111c9e70445025e01a8a7f2d9d002e1ae8287012e104420783d904820fd40058951177509061ec8287012e1044207859312a2158c12087050c8d0a1e153800d0056006c014802d02b60d7445f828711b6539424081010db2615448689c511620b12153c09707f60f640068907047e0a9c1ae802b00360a1caf488db099a04044e28437121a294487b8970854f08fc48380970822103c1ec82a706ba57a4323853919cd0a9e04b841106ba08fc1ec95e9081e191c2b18b74812f0a9c24d83d9001a005404b80290132034c0c497250d210a9e1ec82a70aae0d6a153c3d9030208fc15381c48aaf003401583d9200e006c14380290aae22c40ad90512222040421b42ef85de10a2167c13d0bb60b3c3d788150dad1c5640a87af076d087e09c821f2ea11b5e1c086c72c4519e625886788d57302480884bb095e403a354cfcb229d) (q (ReplayFast.packedGroup 6 0x6405880112236491c2c68049096a01140258055202e48540f0872d0fba4e8c23b8fc304e23152077c0e9214e006405b80112236057491f80490a7a06948dc8117011a03a48539247008a006417081610042012c02a84e92cf2405c90a85f10cea018c25c8fa523d20a4418882d1246a094c166879b27fa1c640f0807b08964914077924082c303a4853801901650576074822d214d053e08b81e325fe0742074d2470022446c022804101d247a407581e9002614cc0a791b90c0a4b4c91f858d2c9e45d408a8193254218cc27882850de651e20a7c0e923d2004488d81e90026491c08b81f7029e084c0ae87531f8a058491f877b25a61da448e415d8efa0792074d2470132004488d8045032e405c07492b7248212cc8bd81a52372079c44281d30026057491f4197a56e0044117923f032e08aa117d241248e09748ba85ad0022446c22584ab045e08ac8d1852f021d097692380112236011400c82050366021c00e8051031248fcab09652845f163402087e90fba140c238422b8022446c00981e723720696302857481df03bc8f480191ee61424971853b093e1594b9c887b025a0ca2077c45901e24b5c80b407f9f2a01ea02ed01700ba485402280190d76157435a9237249203cc18c91070e661eac9df8341214e0b84aea405d8022006402e855b0aba01fc23e8467221236ba051d21505da48dc35d801280ff14442b2860f08f9004e92280ef0022446c0208045248e028c91f84b50b1a42440d2873b002601fa051d5d1248e491407780112236010404d8045248212bc29380a309e213dc921809908a608bc8f4850b0822117c11591b90b3e17c412e901703a619e212ec453090908be29380112236010425780a309ee490c27880450c6a4abc406877f0fde10448dc422d803254d20ffc4af248d074e008911b03ce045c395872d0ece4fac0e980112236079c00c81ff247a14f44928a4b05b10836008911b24ea1d6c9f584fd14290586008911b03c6045c022924702c252bc80b8197247d079600c8b750a66004488d876b03a2079491b8a73065641a20f2c0112236045c0fb876b03a617c400c8b7503ca492402280f7045a491c31992d3247e004488d81170a6601140a794af0e9e1f9c318930d0b4e490429791a283cb01141968339246e049c91e419788a6014484f41618022446c0fb8fd9248a053c0788885247e532c96992410be212cc7d2414f83ee004488d811722ea053c80b80f1209e22143b5923f03a605762f892d2829f085c00881c122ea446c08b804528fa48fca57874f0eb23efc3c792410b4e60fa093c0f728ed0186008911b008a084c104820f22ea47a48dc81e32079010e0f0944708c5004600c814f008648fc0b09241002245d408f8061248a065c0f289cf202e049c12e90a70a4a024c02993bd2fa6490c976815d0b7a11641eb8cee83cb183ca368a710c8d01860b092410a6a01840b09307248101860b092410086053c22d95770665004600881610f3a4902008c1612482010c91f9247029e004425a84b9248a405c026800d02c6183ca36859d0af64b42008c16702c24904021814f1ee6269c8dc80610022405c026800d02c6183ca36859d0daa1b743b64011a3d2010c91f9247029e18cc022801900e6068c0e287310efe1fbc853809300a64ef43cc815d02b6009c58a801080c3010c91f814f00323dcc10486430c8249140cb81e5202e049c12e90a70a524ef43cc924909f252e440d97d3091e01820f2c04d0372180a0d1c03f30dd0586923804302c248fa021c0c12ba249041899245218e429c923814f0c660114259901703464c1415c82bd22ea47a490a923703f2010c176822f221648f40f291b9041a0592189d5d106250cce00694a88627490412d9246824f011492384bb22f61cd43e687310efe1cb49f580e9029e18cc2a785290a4a4924921866b0132049c8dc92370fde12948f4425d829e18cc022825c85cb13c428684550a9d0b6691a8553246d0a5635d86b5246e492418c93be85271ae491b425f89e213ec50690a684bb078439a87cd10e2065e00c84f109fe065a0a7d24704ba48fc0a79017097203020a7c0c104be49140a7825d248e14dc006923f09564904a54930684bf491c98291e90c6a097491f84b5029e598c0d7917504be4904bc5852727b6202c2aa425f829e0034a54970884bb097402d814f092909760a7827e8407169c251414f84ba4904ae882d9202e053c922924704ba49041499175052a162c022923f2c6a0784395875904be18d40df91e90b4e080a12fc04503c21cd43e68731104a17ac23185a704bd0b660a79245248e0974920829322ea0a54032930523d203e431a81f913e60b9491f82d908b2009c638924285cb053c922924704ba49041499175052a4c148f4863513e607e407c806508a20b6615e90c9246e492445e852906321c7a14ac065003212d425d923f202e0ae415e94a7260a485491b924923d203ec29483190c6a07e46bd90a72a6a13c428688070122490a149c25d2482532cb1a930c84071e3c10191b884bb491c0a7924504b712bc06041bf8c6a47a42a092f0832f1e64853414f829e0064b75414f829e490496d8196835b485402290170d7648dc176839e832f3dccbbd86d50dba15dcb46414f804e491c0cb9247029e068c80b84b30181068e0d7947c8343) (ReplayFast.packedGroup 6 0x28680b92410966491a031d17514d24902030c055248601140f080f50e6a1f34bd540418fda1fc4981873501765c42004c009248a13c400291e90032004e32196ea801313c402a9243000a47a427b84f3214e3fac91f4005842e015492180112236491c002852b0a5a490492480130012405c01d986f0e561d64020923f299611448ba820324e9010610b80552486001429592410a4a491429692490026491c008911b0012405c01d986f0e5a1f74395879700321634226847109e213ec26384c5214e3e9404991b9041e206c0979235246e562caf592148013085c02a9243000a14ac9208525248a0044004923f2992004488d92470b1a085c02a9243008a45d40e0811527ca05748534013a48e004400c81c7202e56dc86485bd00420704043400981d251f2002d247042e01049248009038e405c0029245002603bc8534005808249249238009038e405c0518005247a07ec10b805524860244008801900c248fca3e81c10426532c40d9241246a0c84034941b0f560ae415e92151eb248da030c0412492491c00481c7202e015492184ab2482045cadb90a70b4e16f41069174801301049248005247a07ec923805524860244008911b0032002480b803b01e261bc0318731062e0c843bf923710360284030820f214e18d48dc82f9248a078c4429489247d00260209249000a48f4051800901620c5c0874009a48e085c02a92430022446c032800900d245d492080eb248a004c85380b5247e1634279814681d701a4920806522ea16f492380112236532c968923f21e216344f240a381f203dc05140b1808249242a28005247a07ec923805524860244008911b0032506c41e87ab0ef202848538093009603ac0f180b123720b8410780e5065a0d0c91b40eb83f601549218091107a1de40228127297a028e91b86b9248902860fd8011223601140f48013024e0a4a020c005247a07ec923821700aa490c0488011223601143508325014248fc0b090a7008203ac0f480130146018c80b947d0382532c9208069089e239ca9f82410ef2049c91b406380c6065a051c0112236058485381e901d6028491f8005247a0c940fd924700aa490c04880a3202e018c25993df2482413ca659174814705848538011223607a407580a1247e001491e832503f6085c02a92430122006402880870382532c92080690e8a4fac15c80a320f50586050923f248e085c0b081a3202e03bc0c941a38976064a0b0c005247a0c940fd924700aa490c04880112236058480b8063007603c40cbd39530dd0586050923f000a48f41929247042e004405a924100d205840c9d0c72489058602a92430122006407c86351e821f341729534816b532c48a40a1800a48f419281fb248e015492180910022446c022858d0142405c05a800900d249040ae8117214d051e02a9243089a004488d8049008a11c43ed87e10fb21d5426881470be2078ca0091b882bb13ec95040b580aa490c0489247000a48f40fd83250142405c008911b016a12ac9208117214e03ac27d8f670e89045e10b801127ca532417540b580aa490c0489247000a48f40fd83250142405c05a80f7021f0af491b40b580aa490c04881fb064a028480b844d0022446c2c6804927be1f7c12f84708143018c25c80f1272a068a002d24700aa490c008911b0032085405a853714c248d4050923f009216342268005202e018c25c80f103461cac39693fd0fb21f7423884fb214e024c4fa9249055221b40fb81f908910016008911b248e028491f858d00aa490c0228019000a492451889f5214e025427d92a1022e46e2002c0112236028491f8049042a006405a853714c248d410b805524860c7c00289f1012a024c8dc88df214e21dc27d890e800b015492192350d0248fc008911b246e0ae490a82532b1642ac3d090a7100600142788a0c814302d40509017042a006429b8a61246a0ae415e9215246e043c07b80552b4a490a050c215003202d429b8a61246a491c02a92430122004488d804501e2028425981c7248249244be94cb063e169cb829174814303c4008911b0076085400c80b50a6e298491a924730de1cb49f590c7214e07a4050855316da0acc91b40b5a48e004488d8045248a18d405a901700765ec205ac0552486491407c92470026429c10b80ef02ba49040398019012627d405a82412fde4f6c40592ae816b085c00990a7001a491407c92470c6a03bc0ae924100d2006404989f5249201549218091246e22f418c80b5101e1eac1a2834105720864126921482bb006404989f52492085402a92430a82298491a874d25b248fa077d247002212d425793e5247e4904074d4cb0381004e008911b03d2004a02ac011223606948dc811701d2429c923804500323dcc07784f10a1214342879245247e01540ae901703c203d439687510fba078c8d891e92482082423f98570385057607780e9214e143491f8509248a13c492380990022446c0ae924123621f6c3ef87e710165e2c8ee905522ea169c8f482130366042c97c415d81de03a485380550022446c923850d247e16342849245096a23ac28781a5237211645d8923f248e491425a84f1011a004488d80191ee6078c8f4820908fe06cc8ba806503fa0af48649237084e492202ac011223603a485380ef0a1a48fc284924511d613c40d291b9022e))))) (q (q (q (ReplayFast.packedGroup 6 0x92a009c10d002504761ee83ea822f172c993411581260c02087c191097903e601e943c81eb189416d40f19a0e598a077c6c9016103b61ac8010817b34a40758d23017a01f2075c0dd1a4903a6316812d0d4e1284317819f14920d3206ecd2919ae258c691807d2bfa1bd4708886b0fae3e4405f9486818b106c52440bf89424dec1a640bd8d3a457460940bb86f2047205ac26d020102c66dc8ded018a37cc03e80b115c602d4b8185d10c26451c6f040b5801a37cc6618b93016a57c400840b5816a37b40628df300fa36e40588ae30c261a7405d955b20c637841ee8def094644f205dc0b115c605546f68df300fa26c461d80bf1be21bfc43080bb0466278205dc0b115c626c405f8df10f4630ec05a800d1bda330c0628df300fa1ebc1c08363125e08cc1c440b59bda003466180c51be601f40588ae317260504008869d187626c434a8df1046630c2058cdb91bda00346618df30bd201f40588da70dfe218443487650f5e064437a8b93276a091c09c83b9034e0e041fd816724020d8ca0440b19bda02c434e8c3a816337b46f9915d00f9028e0698583243d028627881a880772b0401d80dc81071bc4177407f9d36124c77e406380c62c3452b407b98022fb42658bcc80d30c8c59e406596523b4c2ef8e8880c72a545df85df17b101861b284e680bb47bc85881e9224901565df85d317c5013e0138c588097133400140458a86362a021c1870252125a020ce110d7a020c851403b80821bd4708803b112e0d3447c8968807700ec020cac700fa2b0201dc6b7067a00ec7e390a3157e2b1c55983fb12da1a9201dc8970c4a0e9a008ced9002244bc5988c75143e1bd476a869b1c223a84012c3530699006610390f4802301f476a4009804a062409585a0800b0014020923f0076405c0048011223601142de85b70386491c2d0858d09722be2002c03b001200148f480110032012c253802d0062010c92282090c864bcc1248245099e0e4a025c541001101060209245008700ec80b804f0181010601d80090032010402e94ba808300640048f61214e25f429a800523d20044278804128e206b401dc0090086114400291e90032014404381b322ea080c008911b022a0154921803b248a14940488045294e0ae415e9249242a48dc18c80fb0fd656941009235247a150449240438022446c91f804900aa490c01d924509e6491c2c684b5219617c4004800523d2011400c804315f239644f4953b0a3608242a089490c6210c41244043a47e0154921803b248a491c25a8011223601242c690cb0be213cc004956111d623bc0df8e5e8077002496d803a8083436caae94488077491c0048535000a47a4008911b008a48fc2c6803b22ea08140d992ef29a24f944778617214e2a1ca0081e7237100ee923923f000a47a47b982b9242a00ec853804b0f16409458787068077004488d811500ca0154921844d00920244020803b002d010602a9243089a13ec008911b0b1a01240208475022a0114137814b00761d5a020c7e300771eac14a400980820024920800523d20154921801122360114030924500864bbc80b89f9007603d403f4043800a47a400492410c660974030924500aa490c920852b202e27e40214061800a47a43218041000a47a400480552486490422780112236011400c92ef202e00ec92381a10966429cbc480bd218e1fb43ee923f104a46c42c684f10bda57ac0d44041800a47a4004820500aa004400c85a7248e0104124824500c2491429b92f32ada111c0a98b2300c605e44fe8fd518b9018e00291e9040a0154008911b00325f8c0c79589003a46e4a9c81e70166429a030d241248e002400291e900824bbc80b84b30022446c01d8019040a09142d485ab0b4e0154921844f0a5601a4048804500c203d4021923f00f617342e1872b0e5a1f9c9f593a32fde018c0c79589022646e4389814b119219441b490a70e3a21547f587ad0f720eac6bc97e3297d018e9209247001200148f4804125de405c25980450022446c01d80f500f61cac39693eb0fb2018491f8019040a09141248f7302f2018c853889500ae41c49be900680c700148f48009040a490402a92430022446c46484f72372208c9164041a482491c2d3800523d200241028055248614ac7b986330c8649142578043202e06cc0c680ed0081010e00291e900aa490c008911b008a00ec07a804300f648fc39a87cd0a9e13c427b8feb214d01060088a41248e00148f4820500aa446c0228019048606341058007237253d49658a891632073c6e94009a48245d4534924100aa490c227852b22ea0024050849d00821d6c3fe84d30c9e48b42f887610f965e2400291e900320824051881b246a018c387923d016215d48dc40b1883e1a8402a92430be6102c37783a12a6d028e92080552486113c295800900821d6c3fe84d30cee4922031c00523d240d40ff924480830154921924122ea0024227852b0082004488d811500d200148f48091008a0064b88878f140a07d48dc923d05724854023806309a61ffc38c8253246a249431481dc80c7006404a89f500aa3dcc33a80628143004488d80552486113c295804500323dcc3f487ed0ffa4c0c269878f140a19d48dc923d012a27d4031c91f03b61c3413d4041a2ea490402a92430022446c02290170076018c05080412f11) (q (ReplayFast.packedGroup 6 0x76408088df12960154b8c8b5481030d74054808101fe151408340bb99da02ea083c0e106ba041c22282450ab61af2083c35d01c60ebc1ad86bc81ff0ae49f291ff06ba02a400f82dd01020ebc15680ff020e103c4ba4107888a0cec1e340ff86ba02a40288021003a4f9415682b90d6a13bcae18ced082611141e38217216e02ee08081928153021c08284130889024e01d941901d101a60c680bc806b2f3471082251d7500c602b80490dc20a0c3708057025a4c2c52c81b306aa00c4054913280631b8402480570062003405d403180ae04b4370930b14b206cc349902d026a00d401883550a460d5406682b718da55fa02bc04900ae01bc096869302021b842bb834f00d222ec07f82b72afd01a6379827a806300c40aa858680af01a4379812d0aee1b8402b801f29be198202bc04908de041c04986f3001a15dc37081531862015cab088e5106241bc4b04057812630c40a986f3001a1b84beb80571fd62e5c1f04107825a2382034c5770de601a408386e104f604b4349812101520d3c73a41218aee0d3c18490232c59041e083812d0d261bcc2bb86e104f60adc5d94107825a01a434986f30aee1b8413d807b86ae19bcabf40698c3e01240968147048e01ecb8b815102b604a481681212d0601a492f82b9020d056e096869282a30074094c12d205a338a03dc61f036a091c0248147001a15dc31391a50252054487f84912d0601a48fe807b027206120a8c01f025a0164029971482531bcc00686e102a21b6c7e4800d0c3e01240a381510c4e06d412391a521fe056c9f28129030a04e42348180830b17146654181809204b437091f7083a537c0594129828e2a545c28bad1736497c1fe812907fe47da0adc36311be2dbc5c28bad17360ff43d891f704da26fc18641518dc215dca9286270c3e0124379800d025a537c0da8247028e04b4b4191fd1a7a01ec2c48f0102a2237ca8881c28247056c091849680d3051c123806f00d206d48fe41358066196416981d2809306140c0813501321bdc2bb86e1038224bc14f838708ba51b40e3800d1e020ae412382e105460acc0029047144647e47fd90ff23e2012477441c7856e06020e0c143030a060409a80990dee15dc370892f070e3c040c08099025a4a0c2c983d9069e03fc2c04185826a421c2a086e1243a4c1a0c0c12d01321bdc2bb86e106a609ec18341518cb60a7c00f8486826b054409a8375013204b40e08185030227fc1ee97af02a60e340e882b10c9906160e0836f06ee0dd404c815b262e06140808c66838355840a8c15106ea0ddc0e08093006a114484393e50aee431c37b85c10762220c06041c186de16141ba8099025a5c541b7837703821bdc2bb86e1152608c41a9845106161704c3383b1057239bc44184ea838304b42bb8613009e5c5487c89d082a30dd404c812d02a106160968577015e124402c9714826b04b43709579030a04d40968693013234e46de931314de19ba0c2c13507b2178209aca372a310266006818506ea0ddc09a81c70382026401a8459210e056a0e0c1850db607020e8c2b50541071e09a8053038d04d609a81d100ae55820e9c68d0a7e1a420e8c135038f04b426a4107a7ca041c043419383262f320e1d3e5144504d60c286db29ca06141ba8135030a0dd41bb86db159e0706353868a837f03cc18a93110cb906160df892f0cae196400686f7025a1b84ab081c1030a070c4bb803500ae13520e1ca9316c1070626f892e837f1bdc006892f0cb2195c3fa8353025a15dc37089d1172e2744157884f1886056a0dacaa9119d06ce57586b307490066a4580192bd106b62d280511b5d06a62d2804d024906962418057061d05560aa97d8822303241fa82470d4e50ec06487050222086c41c41939616340475994651ba103260c983f5048e1c140d28a410af615f40d48d03019208c20d4c3f520d506960d2819329360fd469b82470e0a044402c815b024a17d4bec41a587ea186c123419387ea286c69b82470e0a04440c9897f0c3a29bc51983092ada0b7c0178794832706940c983f514361c140888125003e0b7c81041a583260fd450d824709ae0d4c884939083433fd48ef84b123b1064e1fa8a1b1a6e0824519418f8342063c0c9819719be14dc11f81a507ea06a47d881ad036649540848ce52e7603920d9c19307ca065a0d6c1a9031e065c0c983e5042a08fc67782bd0f1906a60c781a1032e064c66f8fc708261ae420c41a58342226c0c741978326063c03788d7036a065a0d1c23d0abe42ea0d0c4051625063e0c7819f8bc603020c7c58f0d2a063a0cbcaad2c91064e55086951fb603020c7d63d01810636a0c80b0831354cc97a417b94120394388832b0d790586a0780b082bb5e140f1941882ab00bc0148c3104fd054e0498c311419052e2168638828f00341f3411b8d4250ea074c11b15ca1a7454d812d0de6228c34d8adb0d2a2b9c0748a8d0e0d046e5728ae9001a00ec0a580b102f601f456f905710d220ec0a386e11142227434e8a9b02362b84305930b15ae591c540411b873a415c43088290f5e4aecaa38a110ada1ca41b9844f276e046c3ad876903a20e1484b82730e2d052e03e869d15361a541b88ae6828f2b7c3748add1ba61bf443088151f5e2a02092c1250b4904be2f285df002104ae52285da824f184414640d581aa) (ReplayFast.packedGroup 6 0x3e2069c0070cc9031e00391368177001c3a14017800e005a05bc0070e3102a600392e4814f001c9cb406580ca3e3204cd25f037a0022048d1cf239a12b47f7408f82821e041c1408d88d61542045c4172f21020634a8bea80f757d45f3406581ae3d32031c6290c56279a02ec0ef0179015602a80510f1a28243a4968680ab08fc1ea844480a30d84351404f8c363c4a025cedf0bbe0302021cf531e4606747a44009a32e002457a8853166e16ec52f40198ac602b40c44009a32e214c3538043001a00ec074836700122ca454a81cf00320cf43e7404387f6428c09b401980122ca40748a95039e003401d841f119a0104a088469036a1e4a004cb3714b61a542a18b3c800f002400388610085001e02580070f820dec7fe8019122e1a7402e401986f61f0402e801900a2018c1708613009e1f047fe800910ce1fdc03e839d013226a4374805508ca266c2e885fd0a2a124c95a88110ff2151c1a98073037e22aa02ac04f0f823ff430988290f5e0234048843b26e60152031c7c11ffa0dec41487af1082013c046809106fe1b14363805d0cc6119421d80558bf626b2028c7c11ffa0dec4cf869b00b900663e0805113463ff400c4007801a001a028c00d00aa001e3e0804f000e0234047894728a20fbc4a083fb09c9013e0288695009e2184025404f801a1f040274051809621843e0800d00b9012e0218008800f00240038043abfa17f2003c04b10c2014400687c1008620cc02e87c10012001c03e40438f821dc4031804313463ff44ac4043801201f43e08771011a023c02a894711aa010c34e83ef07b619cc48840558f821dc4046808b1ffa0152031c08d0116259c510898911fd014643087c1001a014402e87c10d2a013a028c861001a014413687af135e002403e89851e96259a028c7c10012014402e806500f901764d9896680a320a43e0808d012201440318ffd00b9019600480650d260402032c7c107ea001e34e800680c720a43e089a31ffa014202ed54313590146046809100a101564c488dc80a32564aa1895c809f25a47fe89ba800f0234045808f122e3ff4488840d07a65e4c0038559216246fc9c981648097003400485fd0bee012a026d2bb0ada1bb424985cb0b5d012e4a68ffd132900660068958801700340754009921600244ee800b14ba552c3b793f7009e270a005ca6b0016006451686e10012012c527887b001a0fe40258a4f14d6075c02640199216003400c896e8097242c046808b0be255ac417877703e207bc099821700a228b44c4804a80a342ec4778a41218e4b4c0ed860080870234045898903e204ec01d400b8d2a29e2004c00900160fd431f8a2d00861f144e183f500160234045808f1ffa0fbc1f8896f07f60db4371898f10f60f4ca7e800703be10fc9d682f52105010e485800b011a02440458775105a2624aa1896f190e293a005c04b012202340218a4f001628b4aa1882f0eee022c4c4890a809f3ff4025400b8086013c46589ab12de293c04680910bf220bc3e3800a809f003452e8043149e25bc485821f1385010e021890a809b1a6c50740438086012e006896e8087010c004c0091275010e00c883314590066046808b13121dbc9fb800b9ffa270a004c69d14d5000e0068cd080030d7400180092bca156c2ae85630002401cabf89250e4d00060018009001603040c8835d0d6a156c2ae856300320ae40098087003e0404a8680b7088a4cb41da8461099a0004bd1401986ba000c0048a130d6a156c2ae80190582062c239401980164af434686590ebe1a3c2224009800626bc0c8800306ba002400c95e9078a008608695e48033064400180c100120d7400c80812616284c010921f0b3e20e403d82c50796013a010c1910aee5a14239859904e9006600c802110f206a2010c1092bc900260af804a8007010c0c88021009a0144001800900a21104ab090db0e0a119c49c40098322005406c80d3001209d2001c191004201340288055000601748a085c900c609d430b952100ca43bc0e794a280bb1e248a0405583224122021c1910042013402880430dc213347a64043a43e0644010804d00a209d41028043021501460288055085e0172040c6e12cc63e3203dd37d00a901761ae82c502be28e4b86869300f6108a02ac35d200e0b1421182c10536038c19b8ad328b25044347405186ba104ca06948b0f2244b42208014809b00841ae8191121255fc222804d058a108c1608571018d01360c8925f042201341e083bf07860b0401193e30b720a7a026c21100865ed2010c35d03220ae49f291ff010201540108909274257a422283fb2736014408080a9009a017446f80bb2e16072462083972809013678096e1009a3f2438586bc80a30144780950d009a3f24385825480a34f94053947d00a2147419384532bed029e9f283af0a4241d496a80f1003e06b4266914080430154156800503224f9415c835d020a21e40438021260e038498d852120ea03c435a90c524564a3c93780a72531038615c819127ca47fc0828087003e0b7443c930501820d7408080a90176306c6378c9b072e11ac89d40bb9226000409c96fc815330045aa94f1173501560c882b927ca0ebc1ae80e301a2038443c80872a1a100400e8055042e038c07093e5075e0d7420090f50ab6496c30c80ba80ab038406891ff06ba))) (q (ReplayFast.packedGroup 6 0x53c334976680d300a401680450dca1bf443087af0dea017403e8d75016a3d2a02ec02d008a1bd403e8556808b1bd4016807d0052011400a86e5001a02f466c86fd10d220ecb238b68808b00a401686f500fa011437295f10dfa21843d781012b8a2dfa022c6f5005a01f400a806f00521b9436980450ad61bf4430882900ab1a9c0b9868a808b1bd400a806f00a2003477f807b1a3500b602a805d00a2523402a805d005a01440388118805b0114016805500ba014401486f300d23bf42b496a3103217bc2c84069808a00b402a805d00a200a437986cb0d2a4d4c77c85692d4620642c8818302820512016c05500ba17c437a88af0059017602e811900521bcc3698c670d4e1a2c24f847d01820a941be405d8de6472c75640558de65894022811900521bd402e8071011201a402a8010811358947668d832c2e204c8ea859080d3046402e80710dea01a451740718c96193c78e4069808a0d94379962502325a8c40c80c102ea3b4c9018f0880bb01743799625008a046401486f50dca1b4c353898d01821a2c95e84c3093e0224249807124a64ac46c980691e2502266c18ef906ca1e9a038c493009a4d449298f091b1601a6333846d06ca220202ec04502321bd437980111d9a35e47698edf06ca192c0ba80c080ab364cb51881911a21642028c6d30e1257ba022c00d1a1a00a408c800d1a5e192c3798d170ad21bd465b86e519960db43c180c0805b01146ce40298de645c2010c021005a0f9421c8433011200a411c849918a50086016843d004100ee16a8c1e805b0034016801500020022016c23f00531a9cb0285372891008e95681a4802b008c1ae801500520f9402e80df00762bec2098fc7224e2ccc2c1805129161ad400d802d2dc61d1c8498481055a0a7201dc07d243e00ec65d89232ab6252c38295628077003401180c106ba0f9403e8ec7243e01541fd803b00d202c46f48d41172a37d49c391192a4e57c4430886904da3764414883b0202184c0a5955b1bc501a6006802301820d741f2807d1d8e487c02a83fb0076037c0348d871b2a4e1c42f93f70b662dfa034c3e506ba008c02a841707f61be4364885f04da1edc080966b1b7e0a24b0286ad044500ee6598d1b16d202f466285e306da073cbc086f8805300540608023001a01a41ec82b7057e01f40808ec700521be443087c1102a01c46598d1b16d200ec89f8d090dc2184c985842b198a30541b681cf07e2194c16185b512d101c603e8ec70df221843d7810100e22b946a088ad172901c63e087af00fa003401183672832133437086130d264c2c215843900e204e4b04812b2fb63f8a038cad1151e2c9455581cf0ca60fc459a82c30b6901a6006801506ba008c000803b01d201a40708afb08263f1c4d78e1110c2503422282090d6a1ebc519940f064e02d2034c00d007603a41b380c1004601f47638a8f164a073c01486f90d92231c430826d13021dc43e081010dc20fc41f6861326160fec555844505d224c2014ce6d29da55742a440158046005402e8069001a00ac00d8029005a028c90f90df210e058a034c01500c6008c02e80df07ca0d740068055082e1c3c38686bd1b7e27ec1de810112124f8c3418059109e15dc0b1406386ba00341fa8a932f7e558c114405d86ba241c0384015801a44b4099835d018201744a5801500fa3cf42a486f910c21ebc03180932a3e01a45628b6880c700340af86e1058a44b4307930b0c4a108c504941102010176006815f225a008c06780cd00ba0d1c3078a01129d017606880cd019e00340af86e1058a44b401180310846040409586931b7e048c05583268047003431580230dc225fc02e86a70e121c3c50480512ada36ec3ca405187ca014202ec6270c363f1c03e89230046189c7e3807d1e7a186c006805d017a02c477686f9118e219c09980c10fee271cb0283df1e1d01763138fc700fa3cf437c88691076008c4bf80630c6e151c35e40238c4e186c0068023020209b4053915d00fa3cf462b805d264a1be410b88692f2220ec38788170c6d029e01180a70d4e31aa053c02302020034136861b0c5618a43138fc700fa3cf42038c5700ba1be4434883b0c6e151c57e40238c5618a4313800d0c1a150c0c7813b00463f1c09a4023828e1c0c30686290c56150c09d888d00c60034313818f09ba107c3848a090e1e4b3407385610946008c2678134804700340c7815f1b82008c89590e5226a450c8aa828f229e0c741008527014e0b8c09041478c1a18a4315854302762234031800d0c4e063c9a99271026e282438784430476057c6e08f52827700341fa8a9324e204dc50486af2b1a4ec47da41378e2209545914135ac063a1cb0491e52c2504a69848a3304d247fa090c00d26fe39da086c697275d042e0b080bc820f108435e40ff8d761ad402040f9a45600141288348818b428c06286bc81e3178c2eb8ed2800738a4001800d19a209c46238353139238bc03e8e110dea1a6c709834d22f1000e001807d1c5d000e71780e110c21ebc6d1940f0005037e06f80e3082a1abcb4340ef9b8657c45c540eb8bc60042070c0e10dfe03ac30f80d881d726bc30f818e81c31bfc07086fb0dce0eea070c6ff01c203ac00885dd018103ae0cf86fe81c31bfc0cf80490df61b9c787869d192103660cb86a7148a05bc1644007800e) (q (ReplayFast.packedGroup 6 0x561c01f80c1008612e4370801300a6157423e8f570c863d8c0fc80a30d6a3e6418c819d01e6150436585a70c2e51e47c9852d018e001c7ba82a31edd014e0408052802700fc06080430966020436586e10d9e45c402d85c10026014e35e94a71ed5004e365803f0dc245c436780c1008612cc02d85c11976598c029801329760714081869d00f21652029c03f0182010c36586e122e21b3c259805b0b8214dc05384b900a64b647a74053807e030402184b300b612e435a86cb0dc245c436785c10b4e32ec37180c1025e598c040869d0b2a014c7c093d91eae3e647c38319037601e47b1850901523e4a02dc0a70dc2598c8b885bd1ea206c47c44043807e010c02d8f25015601842ae80a71e4606c4797406180b63c9401f80c10dc211f479884ab29923cca02dc03f0182059c02d8f3109563cccac380811e5a010c01f81670d6a3cec18c85370d96169c03086430c42185c2ae8f2928f203dc0cd8f350a5a034c95981130f7a3c9a030c03f01ae3c8c0408f2d008603040b3805b1e621ad479d83191e5e1b843719663025e32ec03081bb17063ca434e859500a601e42848f350153058c296811301a501e604087032e85014e040870300a648ea02dc043007e1b2c37086cf08fa15748b880a70b82016c7914043807e030404086bd1e6e12bc25a8f33294e3cc201fcf3901021b8405f803f1f063e5c23e977308a2532c2788f4717a64ab47ad8f53016a3dc201fc0811f0602fc95b80bf018212dc7d095870b7a3d6c35a8fa3063200fc37086e30152107cb84807903220654a4c8042815302fc06084b71f421ad47d18f9f0a5a561c2de8f5b06323e3415b8f71015240d47b440bf81821b8406680be81ab030437080bf88fa02fa066cf9d0dc21c0444680c109623e8435a8fa30a6e1b2c3708019026e03fc38883351ef219b408c40bf9002096205ac2ed0a6102ae0408f2d0e061b8437180ab0b4e035c791811f2cf6567c790830f1e560bb460c80c081571b842e440a78dc2035c2d391708147020479684b91efd024e7c385131e85020615e80808107169c37089cf00c9020615d8f2f0d763e2c06084bb1f19016e02d948480e31a5421b4045808a0304236800d12d2006478b8c01233605f46ff404580323b92016c0191dca00344b480191e2e395c6008715106a5114b234019801a00b402280e110c21ebc40a80710106006404083b712d1020634a8070803300640418071005a01140708861102a1a545f98bfd0bb20304b4d85010102189c5f0408380e200b45d780150032000c00888b500c20302038c00d00e22f546848083018101c600c800d005a0114070809310be028c4808bf72c1655ec373864f06a6010406080710d4207343138bde8147003400c80a3017a03b406040a38bb257d403d40939d2225a2038c00d16d22f9c2b5976b172900b600a8019005a01c4044c00d0d4e1284264841d0656035419895e50d9a53ac737810709c213b4731407180320034070886110d21ebc41d8071020209b408586a712f203042a380610c6d01c60168e11094229141a6841b06a601c45c34083802a006403080ed2bea22d4001407b802a003405e8b69116a3362038c6b107e501862ee80ea80bb0d4c5ad4019802a00b400c805d00c2038443587d71c22236c0388003017e584a038c05d11b6018400c8071005a582470880e110d61f5c00a80bf1c1e2e9a038c01500c201740168e110c3e036446d80e110d61f5c00680192be2580c05f8c070d3a3362030c05d003200b40229051024e1a9c2ae94110c4a0d7c0bd405d8202006430d802d001a188c9f184e918d60cbc35395548033017400a800d06e2006446d8a9309da018200cc05d1c22188c1b886250c36005400680e50032187c030c0d92ade040413680e110c21ebca078385021a03ba02ec61b005a01142508623148a189407a814901b6033c530402d8da61bcc37a802d00ba0154030807d001a005466c8cb31a2633142e38a3d1499018600680551a5e0154006922700ba00a436990510d4e1a2ca0884db0c4a2e1a02ac061005a1bd4379807d00aa35f45ef81411f9d01a6526899906365d9a02ac02d00c2171c014805d0da61bd4379861b00fa54c48a28861105257c402a8be680c3017401486d30d4e1a2c03086110aba136c9b088b902610186014861b0de6017436986a70d16127c37a898d257a01a4b128119005a0304152847d0926492c99192a70cce204cb0b922f00c101a6379802900ba3be434d8ead0c221a9c2ae8e410d7a030428a82bd110501866cc80611df1017637a8045023201c4014861b0de6589401686e50d960174034807b258e05140a08083283e05b2041cd991df2020c784407b8dea01140c14069808a0034890405d8dea011463340518f5a3d2a022c01500dd00b6022802d023200a430d8ed30dea35e43798ecd001a343476f864b09161eb4afc4045801a1bcc014861b005a58943728d0d0dea35e41b28ed31dbe046432588490f863b3424587ad1bba2f640e79451000622b44838008805b1bd4379807d07461bd400a807d001a34246ba80030dca1bf488c88610f82376467f8bd480531bd437986e5005200b400a806f00fa011400880030dfa218442f88690f5e20a43db9339107601746ba8edb1d924d547a5804700d20144768932f0c724d6c245856d11fa) (ReplayFast.packedGroup 6 0x3be4baf856d105e209c3eb87c7013610a4a2f9550809f0bcc0bf93c680972cdc5fd804b009e37e400181392832073cba887ad0f6608749a387751ca202749ad8ef8809f18cc027404b966e3b7c0258df90812185c77c404b966e000c6fc8edf17f604e4025938281473b7c00682cf1a5d02862f2938c813f0504a0240938c22010a042c5970c8d020e0418e150d3638d2041ce39000e272c71a869d18922e743538353008100160028d2c810300142104079800a19c203bc0050a0d01d6002847880df001413d4069800a0cba032c005058d016e002884e80a70014b6f4047800a52e2021c005261500ee00286de80572fec0ac8d2f2ea237e200bc0050e0d001e03e8015002e001c6a84017802a0034015806f0182005c65989870076187c6be85d1228a21843d78eb12a3e09b47f8801f020100ee06080171b1a178c37f8869107636342f1817080570054060800d000e2dfc65983591ae9005e00a800680270f7431281a318620dd431183c901c9000e00180170735000e0028013002e000c0068d2114a237ac1b38f090d2a1a6c7868eb3258e04b4775800502321bb4963812d0aba192c060943b09261a8411b880521765892009c0170026002200bc019001a000c00b807d01c22184015810104da5acc3d7884121b20dfc09986c5010a23ba015c003005600ec46d8c308077005c34e800300260524553402b8056005c03e869d002600ec5538233164d00ee00180171cc201f200bc00300a6004c5928a471cc1004e06080131e121a1400b81490005005e1cd80138026005c09c80030c660b2c2f480430076087497b890328721bf40cc97472e8a09b4430885f10d20da41b580a10ee24ce43b290590356069c1c78075040207ac0ea876b0eba02dc0bb848d12c900ee01d8e3c808717a400186330596004c00b8139007601f407088c710c221a43b887af0d3a43643b2937904da09cc0508043043a3692021c1ab034e01dc0f981ed014a07f42d88736802f0034009803b19aa087400186331a420b2c2f486fd10d61f5c21283fb002e0ff4657861f2146343c3508d1b04ce347200bc00d1981004e0098bdb17da2fa40018be70d3a1a6c1338b4d02362f12009c013000618cc5f682cb001a17a437e88610f5e2d940c8955d08ae04cc9aa8b7c80272fb400685e916ca010c4938bd0800700ec006801319aa2e8c4e68e3b1c8657d40018e3d00a61a740708c4b10c2217c02487af1c624de43748da50d365064a0788911c2e04cc09f826f0cbe2bb4831976b01820d4c1ee856f022e38fc25180170a9a124c13387ab30ba49aa009c0471e06011c78282cb17ca003405e86a700a6038485180b110c20fec3d787c10025011e02d80471bd5016e023805b00a60384434883b172237a411295f50d3a375461c80492abe377a02dc00d00b5011e006804700b72d9469080c10bc622d2023c36700b609b4023940f0f6a21ac034405b80b6503c3da886b00ca01a6070805280cb016c1b3804797da089478487b10d2a0fec1fe8f0d008e128202dc05b17da3c241388c8d06a6089452880c10d363acc03280311dd6172c34a8f0d0d4e579402085471b160ff403640659da603c49fa405b8202014c02d80650031016e0cf805a80cb014c47b8be70d3a2d34024835317b603040208be900c31a84133405b8f4a0382029c03b000e01f46c340478dea362a01dc0150075010e09c813d17a100ee78496b90d363acc2dd8cc8800f0e7403e803b020209b4003800d219e336201fc0431c1100ee006839d00fa001c01f8e35174e01bc66c80471c8a173482b911910c221a4414883b0296150c71e401f98621964017801f0c4a068c0b4849900760392023c611073a001c03e8ba7007e38d466c91eb000601bc4ea855d008e4d54456813315de29040d186d50db222e424c868b0a7a05ea023c39d000e01f401f8e350dd61ed443588d70df900fe0028007073a01f40068cd9174e13b49638e452bea537c0014007803200fc3098007000a00342768706800f1bac1ce807d00de001c01f86fb10d61f5c434883b00320034353804716d2344c33e80dd0aba504419e97e10851011e0028019007e184c1ce806f1f9e433c02386eb00fa1bec42f87b70e0e21ac3eb8869107621843e0867500a615744918069016209845ca4053801a57941a983f8807f006401f8031073a01bc080804304da0034003807d219e037468993c104423312021c6a70c36226c17f82fb09b20ed201fc101001a4f8c05c826d073a01f403786a7056e25e4060818b2a0e433c15c8b69182a33ec04f8066802705744dc4007873a01f437586fb10c21f040038fcf17ee27046fa4007873a003403e8d2a800b010c06080530026001c04086e11f1e3df418c80611f1600147c484ab1f0e0ae423e8f6d09e20c140494005800e01847c5810900b6030401f85351f0e0ae452a80811efa3db400382ad000a09440c880130d9a1b4438186e10b4e4e2404180651eaa06e40db89091f0a0854530868d060e3dec03782e3193611b463e40618182014c25784b51f1200fc7c3405b80a6001c38086e12cc617242d38cdb00c9014e00382bf1f19004e0098043857e001a01fc0070dc24fe2009c6b51f163e34009825b1f11004ea538f87096a0302003c0132992001a009c013007e030402184b3097603542ae8f9a800f)))) (q (q (ReplayFast.packedGroup 6 0x1c07088670fee0304309800d0096009c0928465097e122401e8859057e431201ed3e50079009e0258019000e006c01386130072424c53f800d07ba30c48629039052e1a4c17e91af04d652fc8da976c8097006430980392126001c02480730d26012c181803d07ba221c618404b8182138c42c403d8032184c01c80070092030400a8013010a40ac1238515054d00e600d8019004e001c07088670fee0e7402480c105c2004c2a392d100be1194863806f0a9213040268039214a0aac15d803d215a42e412890530cb900e62ae82e109e2006406080070036009c02492d100be11942a380e110ce1fdc009806f0a921304426873b0f0e00e42828e7f000621a441d88610f820054006902b048e479c31e827704a6012a026c0190182001c024801300de152400d802725a2017ca3e90c709e20b8400a800d218a03e414586c1009a003a037c01b0032009c003804925a2017c86384650a8e038443387f7018213c4170819107ba018413e84c080c3006c00c8027000e012406080130ba2063c4918a3b0466383202fc019004e03040038613001a5cccbbd85a5024a1b542be83dd012e06bc239401b8032009c00380490182184c00a800d0026006c00e805f08f602bc5db85490352148428f85a509c614cc040811108e60fa415582bb205619242af8e6b079a0f4202ac5052acd013e009892c8097004c05e80b12aa2073c5f740418e4a37da019c62b01c900be070885f267217449bb402b8c2a005a009c69b0056004c0068015199e01046d0402b805e00cc009802b00fa0dc49e1402f8066004c017802b0062371405885cd116a2e2a019c0330083004c03e8101168e0382019c071006600ac1b8807c8067004c017802b006201f407088691076003405e8cf50cfa2d7a017c07d0182038443088150f5e2104009800d020209b40198663005e1b0c1f14033811a503c6db402fa42658a2009c0410d2a00bc009803300960dec03e80e110c21ebc01584dd173224145f09419025a0124a12811d1fca196c03c404180fa00ac0208049003101060258695005e004c019807d01c221843d7802b031e379451f95f1281e5064765826d026604e42bc8491163e0ea4027402f8d2a00bc019807d018200ac4828353008201845fe402f81821744009803300aa1a540178dad0c3622d4058405580fa038443087af0096506409980132ada0062027c6f500de0f741a9814d00820c240568a08805f1834021802a8027012c03e80e110c21ebc42f8003009e503c009865f005d004e03e80e110c2013c01588150182000c12b80330032015403e804b01c221843e081cf2aa20b0c025807d01c221843d79419027200cc0158049171200cc03e802b0092063c07088610f5e012ca07826d2f86020c34a8a3f002622d477840558d2a2f5c0248be0809f00ac03e80e110ce00cc02780490182210c34a89bd1bca1ba41a98dfb0082192c2498572809f01f40708861102a0304001825700661a546ed404d86a618442ae81d7010a098a025c00d290e00ce03e802b06a6291470886f5069900ae00a802a805f1ba42bf402b801a0fe400c869b0d2601f4080826d01c221843d7869d2f5a19ea00fc00d07f2005a002c02b1e2600bc77c801f001200346978bfb02720014728821d009e326c01880a2805f007c004800d1a5e2fec09c80051ca200ac78985cf11b237e2015c01f001a012c697401f80560014728800d1a5e37e41b3802f00660fec1fe801f0dea3662019c00502b200346978e51084a027440f401f803e1284633402f803e0992015cbfb0056186c01780028057007c5fd861b000637e40158f1d039e0014728800d1a5e29b473086a71b32086c1fe809e8057566400fc02b17f6186c001801f005f00bc6fc401f805629b400f8f1d0d32052464d402b9e2600ac06080330b96189c77c403397f618340068d2f000a394400b83f91bf20274a0c87850f6500ae00180051e2600346978df917f6056401593b902663b7c309955b01823be42e5946b2ebd00be0068d2f0f7e3b7a002c005005e1a9cb028119018200cc77c80550da61a2c26180770aba150c789804d000501de002826480ab00bc35380052c0a128420b84150a6e04c413240338de6189c0958068805f060c002c35707ea29b400295e50b760084abf97910452040cba140059e3a010c0068d2f1bf20d9c0478ef90cea030402a80052f862a2c037802f0066159c3048f130232172c327882080ab003469780550c16183c08c800308063c4a002c3f514da001406780e3056e277a002d15d06ae0fd400693b10616022c3148005106639ec03b8a0d0935022e53693b117f60d5c1fa830b013603048ae8d991bf2003469780030aea073c7ee8b3701162d6c08a80d1020603f41738d5d00ee0682045c2350115023e6fc800d1a5e2fec313800314da252c1b3861f0d32326c1fa803100863b7c65d8615011e09b47da40a7856e000204fc09f280a5d2476f40a5839e000a04ecbfb14da04cc09c8141166e3b7c04e8f13006255b477c80031bf2073c9ad882f0f8e51447308d98813b2fec0a08edf0266299c112809d0f5a1ecc3d7934710761f442128429062e55b400180311df24aec9ad80a50c7614940e580fb09ea02ea052c5cb029502765fd81411dbe04ccab68bfb02823b7c11280031bf2073ca07826d0062) (q (ReplayFast.packedGroup 5 0x11f428b802308a214448ff82b506a1003e0a1803d00120304002846d0032004400a800f26aa1ecc41d80a0804345741fa889b07ea017c28c86930042013a02fc35700be018635e86a7009d017e02f81430012000403091ff27ca10cc1fa8103002e1a4c80c968b016600740c383f680c3050c053800880bf5e44803805f07ca2b4c803979107ca04a202fc2092f21015e34a800a809f002c026c6950009001e34d8005800e0012025c007013100260038008806b001c01a4047800e0462022c007054901060038b82807f001c132403d800e4b2a01cc0071add00c60038c6e805f001c680402d800e3ab2013c0071c41007e0038eba8037001c5e64019800e343200ac0071af1004e0038dd0801f001c5ec400b800e00140058e570306319c00780930089003e003818311c6319a005c007000a581c003800b1e2e001c0a48c668017001c002841f0c6600b402b8efd0016001c600841f044a0bc421287d5107603042e596468017001c00689691802001420f8633005a015c1128dff14f6384400583fb08361e4c63381cf1b7e000c314870f0189002e00386f51dfa1c4408c86a10016172c060400b800e3bf437680050c7220dc423807f22d5001e00c800702020054309800f003d001e0058007001a00642c2800f27c6128c15c82b70182220c239855d126d002e003826d0546030407088610f5e004c006800b16d2503c5ca400b81c2218443587d700361ebc009800f0032002c1bf81390d8e0d8c01880270baa3c3c5958399005e3bb2018c00f0026325c555802f2c3a3202013c5e302720384434883b002a0064009869f2c8e386c7268aef073200bc041400b802a004c00693c100165de4695401b8f5e1dc400a8013001e00341c28b6919b230549e0800b02d64f1a007c019001e040414080270036003c01c8027003200c41a983bd2bc900e60078101004e006400a800d007d009e00c8007001e040402783531c22009c3078625113639840238b5b0192158c94f4027801e040400c800701c221840098031031e1ebc136807b281e010200dc809090258d2007c019000e0124007801b004e03043098039057214542ae888280730adc00740278182004c2a480152056091c15b9200803700640038049001e09e400d83dd002630c404a897f120226d405291d28037006406080130ba228ec618400f8032001c02480c10026003c0308548801f006430980392126001c02484f10026009c04d84e30036003c1ee8c312456093c15e83908037001c1ce80c111061aac15582bb050e0a64455400f8032184c01c90930036001c024800d010e041432382bf001d009e01c801b0032) (ReplayFast.packedGroup 4 0x2914001834700b9003e00080030c4e003a008c6f50001003e024812d0055002e3148e1100650016314862b14910006026800b0002001435f803e800b0004026800b0d4e001403280690da6263434586550006398c16b4005800201340058a450d4e000c002835d2c0a037c673834d25a61b54bbd8028800b0004026800b0d4e000c00680050d7a0d2c26487bb00510016000804d0016055c00683f901010006026800b000600041a995e5000a003c04486d50da600a402a977a801f000c1ca83bc800b013400580050006150c007869b003d003e026800b0a86189c002800f0d3600b2007c04d0016150c1a980c12bca151c000800500061a6c2e58013004e00e41fe803500d9002673793e0800f030423e804122de489490b900d10a2478a001c00500ae00240a48005001200041b880470c96003430f80070c36000c017802d004e006c01c856d00260d94b4f81cf07fa23d2004c61f000e186c0018005001a27dc017802d00ea00c42b6803904e2011c7af805080030004049800100125e443208042801300241ab8060801300041fa872106ae156c2b18e7506622494703835707ea00042b18e750ab6003c0108143120e0afc004815f07ed003e80389252afd00060a18063001200041ec80212cc603041fa8357007a057c00b800f2292))) (q (ReplayFast.packedGroup 3 0x34c2003c005002e003c17d804f0002002c52280ff000604b400884a1077a14dca248e1106b6002436c868925fa181c00e95210716001c1d9804a800f5f6408981030d760e740019171008a001c087924d208643340359192801f013c0008005002e002c52280ff000604b400884a1077a38441ad81030d761a9c006898d0612152c36c82a3126e003c2d18014801f1b6415b805900b65db40bc82268017291435395e5018a0bdc29e94ea800b013c0008e1100222914012804f00021c1452286a70006003c0098629205a001400580c50206295418782a3002b011c8b882b70195004e007804f0002384400884a1042a) (q (ReplayFast.packedGroup 2 0x3fc10d804f0002004400389a7000a005c007800b148a03fc001812d09420ef40608e1106b6040c29b944900121aec353883f05c232acb1c868900a600ec06183ad006e02444908a2300ce2c8418c936c800f001400b800f05f6013c00884a1148a000400580ff0006002435d86a7000e1a2c22f803b075a) (ReplayFast.packedGroup 1 0x402780031c221bd400686a7135e128467383f9042a14f400b85ff026201a2001c04f0002001400b812d0016295402786a7148a000400280170016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39510 : (runProg 6 (evenMask 217) (s39510,get4 s39510 0) p39510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39510 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z6787,(R u1 Z4 1)⟩,⟨(R u7 Z722 7),(R (R Z4508 u100 100) u124 124),(R (R Z7449 u28 28) u108 108),(R u7 Z722 7)⟩,⟨Z1556,(R (R Z5052 u78 78) u124 124),Z1556,Z1556⟩,⟨(R u111 Z2332 111),(R Z5587 u100 100),(R u111 Z2332 111),(R u111 Z2332 111)⟩⟩,⟨⟨(R u84 Z179 84),Z3934,Z6918,(R u84 Z179 84)⟩,⟨(R u84 Z902 84),(R (R Z4737 u78 78) u93 93),(R (R Z7737 u28 28) u108 108),(R u84 Z902 84)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5279 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2735,(R Z5680 u100 100),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4100 u78 78) u114 114),Z7073,(R u71 Z363 71)⟩,⟨Z1114,(R (R Z4843 u100 100) u114 114),Z1114,Z1114⟩,⟨(R u54 Z1940 54),(R Z5371 u124 124),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3205 126),(R Z5818 u115 115),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z529,Z4340,Z7241,Z529⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4961 u78 78) u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z5477,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3473,Z6506,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3722,Z6818,(R u65 Z23 65)⟩,⟨Z772,(R Z4567 u114 114),(R Z7508 u108 108),Z772⟩,⟨Z1614,Z5211,Z1614,Z1614⟩,⟨(R u111 Z2434 111),(R Z5606 u124 124),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z268,(R Z3995 u93 93),(R Z6942 u108 108),Z268⟩,⟨(R u84 Z999 84),Z4773,(R Z7787 u108 108),(R u84 Z999 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5308 u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2825,Z5710,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4212,Z7106,(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),(R Z4874 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u118 118),(R Z5395 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3328,Z5954,Z3328,Z3328⟩⟩,⟨⟨Z559,(R Z4382 u93 93),Z7295,Z559⟩,⟨Z1353,(R Z4981 u78 78),Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R Z5510 u93 93),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3525,(R Z6674 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z6858,(R u1 Z40 1)⟩,⟨Z804,(R Z4614 u124 124),(R Z7590 u28 28),Z804⟩,⟨(R Z1655 u128 128),(R (R Z5233 u93 93) u124 124),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u111 Z2484 111),Z5628,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4026 u114 114),(R Z6995 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z1017 84),(R Z4793 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u52 52),(R Z5332 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2941 57),(R (R Z5745 u115 115) u124 124),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4255,(R (R Z7133 u28 28) u108 108),Z459⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4922 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5425 u93 93) u114 114),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3380,Z6042,Z3380,Z3380⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4414 u93 93) u124 124),Z7334,(R Z595 u108 108)⟩,⟨Z1384,(R Z5002 u78 78),Z1384,Z1384⟩,⟨(R Z2239 u108 108),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3591,Z6733,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3859,(R Z6891 u28 28),Z88⟩,⟨(R u65 Z849 65),(R (R Z4674 u114 114) u115 115),(R Z7644 u28 28),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5256 u100 100) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2579 54),(R (R Z5657 u100 100) u114 114),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4072 u78 78),Z7046,(R u71 Z331 71)⟩,⟨Z1076,(R Z4818 u93 93),Z1076,Z1076⟩,⟨Z1905,(R Z5352 u100 100),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5779 u115 115),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z490,Z4286,(R Z7184 u108 108),Z490⟩,⟨(R u120 Z1228 120),(R Z4942 u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2072 120),(R Z5450 u100 100),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3428,Z6302,Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),(R Z4470 u100 100),(R Z7401 u28 28),(R Z651 u93 93)⟩,⟨Z1432,(R Z5025 u78 78),Z1432,Z1432⟩,⟨Z2258,(R Z5552 u93 93),Z2258,Z2258⟩,⟨Z3637,Z6759,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z6795,(R u1 Z9 1)⟩,⟨(R u111 (R u71 Z740 71) 111),(R Z4535 u115 115),Z7468,(R u111 (R u71 Z740 71) 111)⟩,⟨Z1565,(R Z5196 u100 100),Z1565,Z1565⟩,⟨(R u126 Z2377 126),(R Z5591 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z194,(R Z3974 u78 78),Z6923,Z194⟩,⟨Z917,(R Z4742 u78 78),(R (R Z7744 u28 28) u108 108),Z917⟩,⟨Z1765,(R Z5286 u114 114),Z1765,Z1765⟩,⟨Z2764,(R (R Z5685 u100 100) u124 124),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4114 u78 78) u124 124),(R Z7078 u108 108),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),Z4855,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,(R Z5376 u114 114),Z1954,Z1954⟩,⟨(R u127 (R u111 Z3254 111) 127),(R (R Z5826 u114 114) u124 124),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z541,(R Z4351 u115 115),(R Z7252 u28 28),Z541⟩,⟨Z1320,(R (R (R Z4967 u78 78) u93 93) u100 100),Z1320,Z1320⟩,⟨Z2131,Z5484,Z2131,Z2131⟩,⟨Z3495,(R Z6542 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z6831,(R u65 Z28 65)⟩,⟨Z778,Z4576,(R Z7518 u108 108),Z778⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5216 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z5611 u114 114),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z285,(R Z4004 u100 100),Z6964,Z285⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4777,(R Z7808 u108 108),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1819,Z5316,Z1819,Z1819⟩,⟨(R u120 Z2854 120),(R Z5719 u114 114),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,Z7110,(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z4881 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R Z5401 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3341,Z5970,Z3341,Z3341⟩⟩,⟨⟨(R Z571 u28 28),(R Z4387 u93 93),Z7299,(R Z571 u28 28)⟩,⟨(R Z1364 u28 28),(R (R Z4986 u78 78) u115 115),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2191,(R (R Z5515 u93 93) u114 114),Z2191,Z2191⟩,⟨Z3548,Z6715,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z6864,(R u1 Z44 1)⟩,⟨(R Z808 u78 78),(R Z4631 u115 115),(R Z7596 u28 28),(R Z808 u78 78)⟩,⟨Z1659,Z5238,Z1659,Z1659⟩,⟨Z2507,Z5634,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z318 71),(R Z4042 u124 124),(R Z7005 u108 108),(R u71 Z318 71)⟩,⟨Z1032,Z4800,Z1032,Z1032⟩,⟨Z1876,(R Z5336 u93 93),Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5755 u114 114),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z463,(R Z4260 u93 93),(R Z7148 u108 108),Z463⟩,⟨(R u84 Z1213 84),(R Z4926 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2035,Z5432,Z2035,Z2035⟩,⟨Z3386,Z6102,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4432,(R Z7349 u108 108),Z599⟩,⟨Z1389,(R (R Z5006 u78 78) u114 114),Z1389,Z1389⟩,⟨Z2246,(R Z5535 u93 93),Z2246,Z2246⟩,⟨Z3609,Z6741,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z6895,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z4686 u114 114) u124 124),(R Z7689 u28 28),(R u65 Z856 65)⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨Z2629,(R Z5663 u100 100),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z335 7),(R Z4081 u78 78),Z7054,(R u7 Z335 7)⟩,⟨Z1082,(R (R Z4824 u93 93) u124 124),Z1082,Z1082⟩,⟨Z1919,(R Z5356 u100 100),Z1919,Z1919⟩,⟨(R u57 Z3021 57),(R Z5791 u115 115),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z499,Z4298,Z7203,Z499⟩,⟨(R u57 Z1244 57),(R (R Z4946 u78 78) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),(R Z5458 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,(R Z6334 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4476 u100 100),(R Z7413 u28 28),Z663⟩,⟨Z1461,(R (R Z5031 u78 78) u115 115),Z1461,Z1461⟩,⟨Z2262,(R (R Z5560 u93 93) u114 114),Z2262,Z2262⟩,⟨Z3644,Z6766,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,Z6801,(R u1 Z15 1)⟩,⟨(R u71 Z748 71),Z4554,(R Z7485 u108 108),(R u71 Z748 71)⟩,⟨Z1585,Z5200,Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R (R Z5596 u100 100) u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3985,(R Z6928 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4746 u78 78) u115 115),(R Z7753 u28 28),(R Z940 u20 20)⟩,⟨Z1771,(R Z5293 u115 115),Z1771,Z1771⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5691 u100 100) u124 124),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z386,Z4191,(R Z7085 u28 28),Z386⟩,⟨Z1129,Z4861,Z1129,Z1129⟩,⟨Z1961,Z5383,Z1961,Z1961⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5839 u114 114),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z546,(R Z4364 u124 124),Z7265,Z546⟩,⟨Z1331,(R (R Z4971 u78 78) u93 93),Z1331,Z1331⟩,⟨(R (R Z2159 u46 46) u58 58),Z5490,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3503,Z6602,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z6840 u28 28),(R u65 Z32 65)⟩,⟨Z783,Z4590,(R Z7548 u108 108),Z783⟩,⟨Z1637,(R (R Z5223 u93 93) u100 100),Z1637,Z1637⟩,⟨(R u111 Z2449 111),Z5617,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨(R Z294 u78 78),Z4012,(R Z6972 u28 28),(R Z294 u78 78)⟩,⟨(R u84 Z1008 84),(R Z4785 u93 93),(R Z7829 u108 108),(R u84 Z1008 84)⟩,⟨Z1825,Z5320,Z1825,Z1825⟩,⟨(R u127 Z2865 127),Z5728,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z436,(R Z4235 u115 115),Z7120,Z436⟩,⟨(R u71 Z1169 71),(R Z4887 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1998 u47 47),(R Z5408 u115 115),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z3355,Z5998,Z3355,Z3355⟩⟩,⟨⟨Z575,(R Z4396 u93 93),Z7309,Z575⟩,⟨Z1370,(R (R Z4992 u78 78) u100 100),Z1370,Z1370⟩,⟨(R Z2212 u47 47),(R (R Z5521 u93 93) u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3566,Z6720,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z6880 u108 108),(R u65 Z65 65)⟩,⟨(R u1 Z814 1),(R Z4644 u124 124),Z7613,(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5245 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R (R Z5641 u114 114) u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4056 u78 78),(R Z7018 u108 108),(R u71 Z322 71)⟩,⟨Z1053,(R Z4807 u114 114),Z1053,Z1053⟩,⟨Z1893,Z5342,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z5762 u114 114),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z476,(R Z4266 u100 100),(R Z7159 u108 108),Z476⟩,⟨(R u84 Z1220 84),(R (R Z4931 u78 78) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2053 u56 56),(R Z5437 u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3413,Z6142,Z3413,Z3413⟩⟩,⟨⟨Z620,Z4444,(R Z7356 u28 28),Z620⟩,⟨Z1393,(R Z5013 u78 78),Z1393,Z1393⟩,⟨Z2250,(R (R Z5540 u93 93) u124 124),Z2250,Z2250⟩,⟨Z3615,Z6748,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,Z6901,(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z4696 u115 115),Z7698,Z882⟩,⟨Z1734,Z5268,Z1734,Z1734⟩,⟨(R Z2635 u52 52),(R Z5668 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4086 u78 78),Z7059,(R u7 Z339 7)⟩,⟨(R u54 Z1092 54),(R Z4833 u115 115),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1924,(R (R Z5361 u100 100) u124 124),Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z5798,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,(R Z4308 u124 124),Z7208,Z515⟩,⟨(R u121 Z1270 121),(R (R Z4952 u78 78) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2099 57),Z5464,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3452,(R Z6386 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4486 u100 100),(R Z7434 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5037 u78 78) u115 115),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z5568 u93 93),Z2295,Z2295⟩,⟨Z3651,Z6770,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z6810,(R u65 Z19 65)⟩,⟨Z761,Z4561,Z7494,Z761⟩,⟨(R u127 Z1597 127),Z5204,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u111 Z2429 111),Z5601,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3990,Z6937,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),Z4769,(R (R Z7765 u28 28) u108 108),(R u84 Z948 84)⟩,⟨Z1789,(R Z5299 u114 114),Z1789,Z1789⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4200 u93 93),Z7096,(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z4868,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1971 u118 118),Z5390,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3321,(R (R Z5853 u114 114) u115 115),Z3321,Z3321⟩⟩,⟨⟨Z551,(R (R Z4374 u93 93) u100 100),(R Z7283 u108 108),Z551⟩,⟨Z1339,(R (R Z4975 u78 78) u93 93),Z1339,Z1339⟩,⟨Z2171,(R (R Z5497 u114 114) u124 124),Z2171,Z2171⟩,⟨Z3519,Z6626,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R (R Z6844 u28 28) u108 108),(R u1 Z36 1)⟩,⟨Z794,(R Z4599 u114 114),Z7581,Z794⟩,⟨Z1644,(R Z5227 u93 93),Z1644,Z1644⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5623 u124 124),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4021,(R Z6988 u108 108),(R Z298 u78 78)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4789,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1833,(R Z5327 u93 93),Z1833,Z1833⟩,⟨(R u120 Z2914 120),Z5734,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z452,(R Z4246 u124 124),(R Z7128 u28 28),Z452⟩,⟨(R u71 Z1175 71),(R Z4894 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R (R Z5419 u93 93) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,(R Z6014 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z583,(R (R Z4403 u93 93) u115 115),(R Z7322 u28 28),Z583⟩,⟨Z1376,(R (R (R Z4996 u78 78) u100 100) u114 114),Z1376,Z1376⟩,⟨(R u111 Z2228 111),(R (R Z5525 u93 93) u100 100),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3574,Z6725,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,Z6887,(R u65 Z69 65)⟩,⟨(R u65 Z840 65),Z4660,(R Z7623 u108 108),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5250 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z5653 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4062 u78 78),Z7040,(R u71 Z327 71)⟩,⟨Z1072,(R (R Z4814 u93 93) u100 100),Z1072,Z1072⟩,⟨Z1899,(R Z5346 u114 114),Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R Z5772 u124 124),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4275,Z7176,Z486⟩,⟨(R u120 Z1224 120),(R (R Z4938 u78 78) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2059 120),(R Z5445 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3422,Z6206,Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4456,Z7377,(R (R Z646 u78 78) u93 93)⟩,⟨(R u84 Z1425 84),(R (R Z5019 u78 78) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2254,(R (R Z5545 u93 93) u114 114),Z2254,Z2254⟩,⟨Z3620,(R Z6754 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3915,(R Z6907 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z891 84),(R Z4715 u124 124),Z7713,(R u84 Z891 84)⟩,⟨Z1743,(R Z5272 u115 115),Z1743,Z1743⟩,⟨(R u54 Z2723 54),(R (R Z5674 u100 100) u114 114),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4096 u78 78),Z7068,(R u7 Z343 7)⟩,⟨Z1105,(R Z4839 u100 100),Z1105,Z1105⟩,⟨(R u54 Z1930 54),Z5366,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5805 u114 114) u124 124),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4322 u100 100),(R Z7223 u108 108),Z522⟩,⟨(R Z1282 u93 93),(R Z4956 u78 78),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2115 121),(R Z5471 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3469,(R Z6434 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4492 u100 100) u114 114),(R Z7445 u28 28),(R u7 Z710 7)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5043 u78 78) u114 114),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z5575 u93 93) u114 114) u124 124),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3658,(R Z6775 u108 108),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z6788,(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4516,Z7461,(R u71 Z733 71)⟩,⟨Z1558,Z5193,Z1558,Z1558⟩,⟨(R u111 Z2334 111),(R Z5588 u100 100),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u84 Z181 84),Z3947,Z6920,(R u84 Z181 84)⟩,⟨(R u84 Z904 84),(R (R Z4739 u78 78) u100 100),(R Z7741 u28 28),(R u84 Z904 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5281,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2757,(R (R Z5681 u100 100) u114 114),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4103 u78 78) u115 115),Z7074,(R u71 Z364 71)⟩,⟨Z1116,(R Z4845 u100 100),Z1116,Z1116⟩,⟨(R u54 Z1943 54),Z5373,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 Z3206 126),Z5819,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z532,Z4344,(R Z7244 u108 108),Z532⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4962 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2125 121),(R Z5479 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3488,(R Z6518 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R Z6819 u28 28),(R u65 Z25 65)⟩,⟨Z773,(R Z4568 u114 114),Z7513,Z773⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5212,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z5608,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨Z269,(R Z3996 u93 93),Z6950,Z269⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4774,Z7798,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5313 u93 93),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R Z2848 u56 56),(R Z5711 u114 114),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4216,Z7107,(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),Z4876,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z5397 u114 114),Z1977,Z1977⟩,⟨Z3333,Z5958,Z3333,Z3333⟩⟩,⟨⟨Z561,(R Z4383 u93 93),Z7296,Z561⟩,⟨Z1355,(R Z4983 u78 78),Z1355,Z1355⟩,⟨Z2187,(R Z5511 u93 93),Z2187,Z2187⟩,⟨Z3545,(R Z6698 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z6859 u108 108),(R u1 Z41 1)⟩,⟨(R Z805 u78 78),(R Z4616 u124 124),(R Z7591 u28 28),(R Z805 u78 78)⟩,⟨(R Z1656 u128 128),(R Z5235 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u111 Z2489 111),(R Z5630 u124 124),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4028 u114 114),(R Z6996 u28 28),(R u7 Z315 7)⟩,⟨Z1023,(R Z4794 u115 115),Z1023,Z1023⟩,⟨Z1871,(R Z5333 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z5748 u124 124),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4256,(R Z7141 u108 108),Z460⟩,⟨(R Z1206 u56 56),(R (R Z4923 u78 78) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R (R Z5426 u93 93) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3382,(R Z6062 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4415 u93 93) u124 124),Z7336,(R Z596 u108 108)⟩,⟨Z1386,(R Z5003 u78 78),Z1386,Z1386⟩,⟨Z2243,(R Z5532 u93 93),Z2243,Z2243⟩,⟨Z3593,Z6735,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z6892,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z4675 u114 114) u115 115),(R Z7646 u28 28),(R u65 Z851 65)⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5658 u100 100) u115 115),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4074 u78 78) u100 100),Z7047,(R u71 Z332 71)⟩,⟨Z1077,(R Z4819 u93 93),Z1077,Z1077⟩,⟨Z1909,(R Z5353 u100 100),Z1909,Z1909⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5781 u115 115) u124 124),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4288,(R Z7192 u28 28),(R Z491 u78 78)⟩,⟨Z1235,(R Z4943 u78 78),Z1235,Z1235⟩,⟨(R u120 Z2076 120),(R (R Z5452 u100 100) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3434,Z6318,Z3434,Z3434⟩⟩,⟨⟨Z653,(R Z4472 u100 100),Z7403,Z653⟩,⟨(R u84 Z1434 84),(R (R Z5027 u78 78) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2259,(R (R Z5553 u93 93) u114 114),Z2259,Z2259⟩,⟨Z3639,(R Z6760 u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R Z6796 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),Z4540,Z7469,(R u71 Z742 71)⟩,⟨Z1574,Z5197,Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R (R Z5592 u100 100) u114 114),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3975 u78 78),Z6924,(R u7 (R u1 Z195 1) 7)⟩,⟨Z928,(R Z4743 u78 78),(R Z7747 u28 28),Z928⟩,⟨Z1766,Z5288,Z1766,Z1766⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z5687 u100 100) u114 114),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4115 u78 78) u124 124),Z7081,(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),(R Z4857 u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1955,Z5378,Z1955,Z1955⟩,⟨(R u127 Z3255 127),(R (R Z5830 u115 115) u124 124),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z543,Z4356,(R (R Z7253 u28 28) u108 108),Z543⟩,⟨Z1322,(R (R Z4968 u78 78) u93 93),Z1322,Z1322⟩,⟨Z2136,(R Z5486 u124 124),Z2136,Z2136⟩,⟨Z3498,(R Z6550 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,Z6832,(R u65 Z29 65)⟩,⟨Z779,(R Z4582 u124 124),(R (R Z7527 u28 28) u108 108),Z779⟩,⟨Z1633,Z5218,Z1633,Z1633⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z5612 u115 115),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z286,Z4006,Z6965,Z286⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4778 u114 114),(R Z7814 u108 108),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1820,Z5317,Z1820,Z1820⟩,⟨(R u120 Z2855 120),Z5721,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4229 u114 114),(R Z7114 u108 108),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z4883 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R (R Z5403 u114 114) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3351,Z5974,Z3351,Z3351⟩⟩,⟨⟨(R Z572 u28 28),(R Z4388 u93 93),Z7300,(R Z572 u28 28)⟩,⟨(R Z1365 u28 28),(R Z4987 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2197,(R (R Z5516 u93 93) u115 115),Z2197,Z2197⟩,⟨Z3550,Z6716,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z6865 u108 108),(R u65 Z62 65)⟩,⟨Z809,Z4636,Z7605,Z809⟩,⟨(R u1 Z1663 1),Z5239,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z5636 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4043 u124 124),Z7009,(R u71 Z319 71)⟩,⟨Z1044,(R Z4801 u100 100),Z1044,Z1044⟩,⟨Z1879,(R (R Z5338 u93 93) u124 124),Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z5757,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z464,Z4262,Z7151,Z464⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4927 u78 78),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2041,Z5433,Z2041,Z2041⟩,⟨Z3388,Z6122,Z3388,Z3388⟩⟩,⟨⟨Z603,Z4436,(R Z7353 u28 28),Z603⟩,⟨Z1390,(R Z5008 u78 78),Z1390,Z1390⟩,⟨Z2247,(R (R Z5536 u93 93) u114 114),Z2247,Z2247⟩,⟨Z3611,Z6743,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,Z6896,(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,(R (R Z4687 u114 114) u124 124),(R Z7690 u28 28),Z859⟩,⟨Z1724,(R Z5262 u114 114),Z1724,Z1724⟩,⟨Z2630,(R Z5664 u100 100),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z336 7),(R Z4082 u78 78),Z7056,(R u7 Z336 7)⟩,⟨(R u54 Z1086 54),Z4828,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1920,(R (R Z5357 u100 100) u114 114),Z1920,Z1920⟩,⟨(R u57 Z3022 57),(R Z5794 u124 124),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,Z4300,Z7204,Z503⟩,⟨(R u57 Z1245 57),(R (R Z4947 u78 78) u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),(R Z5459 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,Z6346,Z3445,Z3445⟩⟩,⟨⟨(R Z673 u30 30),(R Z4478 u100 100),Z7416,(R Z673 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5032 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2264,(R (R Z5564 u93 93) u124 124),Z2264,Z2264⟩,⟨Z3645,Z6767,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R Z6802 u108 108),(R u1 Z16 1)⟩,⟨(R u111 (R u71 Z749 71) 111),Z4556,Z7490,(R u111 (R u71 Z749 71) 111)⟩,⟨(R u127 Z1586 127),Z5201,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2391 126),Z5598,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,Z6932,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R Z4747 u78 78),(R Z7754 u28 28),(R Z942 u20 20)⟩,⟨Z1773,Z5294,Z1773,Z1773⟩,⟨(R Z2771 u125 125),(R (R (R Z5693 u100 100) u114 114) u115 115),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,Z4192,Z7086,Z387⟩,⟨(R u7 Z1132 7),(R Z4862 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R Z5384 u114 114),Z1963,Z1963⟩,⟨Z3317,(R (R Z5841 u114 114) u124 124),Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4370 u93 93),(R Z7268 u108 108),Z547⟩,⟨Z1336,(R (R Z4972 u78 78) u93 93),Z1336,Z1336⟩,⟨(R Z2160 u58 58),(R Z5492 u124 124),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3505,Z6606,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R Z6841 u28 28),(R u65 Z33 65)⟩,⟨Z784,Z4594,(R Z7557 u108 108),Z784⟩,⟨Z1638,(R Z5224 u93 93),Z1638,Z1638⟩,⟨Z2454,Z5618,Z2454,Z2454⟩⟩,⟨⟨(R Z295 u78 78),Z4014,(R Z6978 u108 108),(R Z295 u78 78)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4786,(R Z7845 u108 108),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1827,(R Z5321 u114 114),Z1827,Z1827⟩,⟨(R u127 Z2866 127),(R Z5730 u124 124),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z440,(R Z4236 u115 115),Z7122,Z440⟩,⟨(R u71 Z1171 71),(R (R Z4889 u114 114) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R (R Z5410 u115 115) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,Z6002,Z3357,Z3357⟩⟩,⟨⟨Z577,(R (R Z4399 u93 93) u114 114),(R Z7310 u28 28),Z577⟩,⟨Z1372,(R (R Z4993 u78 78) u100 100),Z1372,Z1372⟩,⟨Z2213,(R (R Z5522 u93 93) u100 100),Z2213,Z2213⟩,⟨Z3569,(R Z6721 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z6884,(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z4650 u114 114),(R Z7614 u108 108),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5247 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z5643 u115 115),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4058 u78 78),(R Z7027 u108 108),(R u71 Z324 71)⟩,⟨Z1056,Z4809,Z1056,Z1056⟩,⟨Z1894,Z5343,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z5766 u124 124),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z480,(R Z4268 u100 100),Z7162,Z480⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4933 u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2054 u56 56),Z5439,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3415,(R Z6154 u108 108),Z3415,Z3415⟩⟩,⟨⟨Z621,(R Z4447 u114 114),(R (R Z7358 u28 28) u108 108),Z621⟩,⟨Z1421,(R Z5014 u78 78),Z1421,Z1421⟩,⟨Z2251,(R Z5542 u93 93),Z2251,Z2251⟩,⟨Z3616,Z6749,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z6903,Z141⟩,⟨Z884,(R (R Z4702 u115 115) u124 124),Z7705,Z884⟩,⟨Z1735,Z5269,Z1735,Z1735⟩,⟨(R Z2637 u52 52),(R (R Z5670 u100 100) u124 124),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4087 u78 78),Z7060,(R u7 Z340 7)⟩,⟨(R u54 Z1095 54),Z4834,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1925,Z5363,Z1925,Z1925⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z5800 u124 124),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z517,(R Z4316 u93 93),(R Z7211 u108 108),Z517⟩,⟨(R u121 Z1271 121),(R Z4953 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5466,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3454,(R Z6410 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4487 u100 100),Z7437,(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1539 126),(R Z5038 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2313,(R (R Z5570 u93 93) u124 124),Z2313,Z2313⟩,⟨Z3653,Z6772,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z6811,(R u65 Z20 65)⟩,⟨Z768,Z4562,(R Z7502 u28 28),Z768⟩,⟨(R u127 Z1598 127),(R Z5206 u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z5602 u114 114),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨Z247,Z3992,Z6938,Z247⟩,⟨(R Z969 u115 115),(R Z4770 u93 93),Z7769,(R Z969 u115 115)⟩,⟨Z1790,(R (R Z5301 u114 114) u124 124),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z5703 u100 100) u124 124),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4204,(R Z7097 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z4869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u118 118),(R Z5391 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3323,(R (R (R Z5855 u114 114) u115 115) u124 124),Z3323,Z3323⟩⟩,⟨⟨Z553,(R (R Z4375 u93 93) u100 100),(R Z7289 u108 108),Z553⟩,⟨Z1340,(R (R (R Z4977 u78 78) u93 93) u124 124),Z1340,Z1340⟩,⟨Z2180,(R (R Z5501 u115 115) u124 124),Z2180,Z2180⟩,⟨Z3521,Z6634,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z6847 u28 28),(R u1 Z37 1)⟩,⟨Z801,(R Z4600 u114 114),(R Z7584 u108 108),Z801⟩,⟨Z1646,(R Z5228 u93 93),Z1646,Z1646⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5625,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4022,(R Z6992 u28 28),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4790,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1836,(R (R Z5328 u93 93) u100 100),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z5736 u124 124),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z453,(R Z4247 u124 124),(R Z7129 u28 28),Z453⟩,⟨Z1177,(R (R Z4896 u115 115) u124 124),Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z5420 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,Z6026,Z3375,Z3375⟩⟩,⟨⟨Z584,(R Z4407 u93 93),Z7325,Z584⟩,⟨Z1377,(R (R (R Z4997 u78 78) u100 100) u115 115),Z1377,Z1377⟩,⟨(R u111 Z2232 111),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3575,(R Z6727 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z6888,(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R Z4666 u124 124),(R Z7629 u108 108),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5251 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z5654 u100 100),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4064 u78 78),Z7041,(R u71 Z328 71)⟩,⟨(R Z1073 u93 93),(R Z4815 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1900,(R Z5347 u115 115),Z1900,Z1900⟩,⟨(R u121 Z2962 121),(R (R Z5774 u114 114) u115 115),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4276,(R Z7178 u28 28),(R Z487 u78 78)⟩,⟨(R u84 Z1225 84),(R Z4939 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u120 Z2064 120),(R Z5446 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3424,(R Z6218 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z647 u78 78),(R Z4462 u124 124),Z7378,(R Z647 u78 78)⟩,⟨Z1426,(R Z5021 u78 78),Z1426,Z1426⟩,⟨Z2255,(R Z5547 u93 93),Z2255,Z2255⟩,⟨Z3632,Z6755,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z163,(R Z3918 u93 93),Z6910,Z163⟩,⟨(R u84 Z892 84),(R Z4716 u124 124),(R Z7714 u108 108),(R u84 Z892 84)⟩,⟨Z1756,Z5273,Z1756,Z1756⟩,⟨(R u54 Z2725 54),(R (R Z5675 u100 100) u115 115),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4097 u78 78) u114 114),Z7070,(R u7 Z344 7)⟩,⟨Z1107,(R Z4840 u100 100),Z1107,Z1107⟩,⟨Z1931,(R Z5367 u114 114),Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5807 u115 115),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z523,(R Z4324 u100 100),Z7227,Z523⟩,⟨Z1288,(R Z4957 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z5474,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3470,(R Z6454 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4494 u100 100) u115 115),(R Z7446 u28 28),(R u7 Z713 7)⟩,⟨Z1553,(R (R (R Z5045 u78 78) u114 114) u124 124),Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5577 u93 93) u115 115),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3661,(R Z6783 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R Z6789 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4520,Z7463,(R u71 Z736 71)⟩,⟨Z1559,(R Z5194 u93 93),Z1559,Z1559⟩,⟨(R u111 Z2336 111),(R Z5589 u100 100),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u84 Z184 84),(R Z3967 u124 124),Z6921,(R u84 Z184 84)⟩,⟨Z907,(R Z4740 u78 78),(R Z7742 u28 28),Z907⟩,⟨(R Z1763 u114 114),(R Z5283 u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2758,(R (R Z5682 u100 100) u115 115),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z365 71),(R Z4108 u78 78),Z7075,(R u71 Z365 71)⟩,⟨Z1119,(R (R Z4847 u100 100) u124 124),Z1119,Z1119⟩,⟨Z1951,Z5374,Z1951,Z1951⟩,⟨(R u126 Z3209 126),(R Z5821 u124 124),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,(R Z4347 u114 114),(R Z7248 u28 28),Z535⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4964 u78 78) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5481,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3489,(R Z6534 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R Z6825 u108 108),(R u65 Z26 65)⟩,⟨Z774,(R Z4570 u115 115),Z7514,Z774⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5214,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z5609,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨Z270,Z3998,(R Z6955 u108 108),Z270⟩,⟨(R u84 Z1001 84),Z4775,(R Z7799 u108 108),(R u84 Z1001 84)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5314,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2850 u56 56) u63 63),Z5713,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R Z7108 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),(R Z4877 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5398 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3337,Z5962,Z3337,Z3337⟩⟩,⟨⟨Z564,(R Z4384 u93 93),(R Z7297 u28 28),Z564⟩,⟨Z1358,(R Z4984 u78 78),Z1358,Z1358⟩,⟨(R Z2188 u108 108),(R Z5513 u93 93),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3546,Z6713,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z6862,(R u1 Z42 1)⟩,⟨(R Z806 u78 78),Z4624,(R Z7592 u28 28),(R Z806 u78 78)⟩,⟨(R Z1657 u128 128),Z5236,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2495,(R Z5632 u114 114),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z316 7),(R Z4030 u115 115),(R (R Z6997 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1025,Z4795,Z1025,Z1025⟩,⟨Z1873,(R (R Z5334 u93 93) u114 114),Z1873,Z1873⟩,⟨(R u57 Z2946 57),Z5753,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4258 u93 93),Z7145,Z461⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4924 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5427 u93 93),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3384,Z6074,Z3384,Z3384⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4416 u93 93) u124 124),(R Z7343 u28 28),(R Z597 u108 108)⟩,⟨Z1387,(R Z5004 u78 78),Z1387,Z1387⟩,⟨Z2244,(R Z5533 u93 93),Z2244,Z2244⟩,⟨Z3595,(R Z6738 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z6893,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),(R Z4680 u114 114),(R (R Z7648 u28 28) u108 108),(R u65 Z853 65)⟩,⟨Z1712,Z5259,Z1712,Z1712⟩,⟨Z2625,(R Z5659 u100 100),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4076 u78 78) u100 100),(R Z7049 u108 108),(R u71 Z333 71)⟩,⟨Z1079,(R (R Z4820 u93 93) u114 114),Z1079,Z1079⟩,⟨Z1911,(R Z5354 u100 100),Z1911,Z1911⟩,⟨Z3018,(R Z5784 u124 124),Z3018,Z3018⟩⟩,⟨⟨(R Z492 u78 78),(R Z4290 u114 114),Z7195,(R Z492 u78 78)⟩,⟨(R u57 Z1239 57),(R Z4944 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2078 u100 100),Z5454,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3437,Z6322,Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4473 u100 100),Z7404,Z654⟩,⟨(R u84 Z1437 84),(R Z5029 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2260,(R Z5555 u93 93),Z2260,Z2260⟩,⟨Z3641,Z6764,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,Z6798,(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R Z4546 u124 124),(R Z7470 u108 108),(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),Z5198,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2382 126),(R (R Z5593 u100 100) u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u78 78),Z6925,(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R Z4744 u78 78),(R Z7749 u28 28),Z935⟩,⟨Z1767,(R Z5290 u124 124),Z1767,Z1767⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z5688 u100 100) u115 115),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4116 u78 78) u124 124),Z7083,(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z4859,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1957,(R Z5380 u124 124),Z1957,Z1957⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z5833 u124 124),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨Z544,(R Z4362 u124 124),Z7258,Z544⟩,⟨Z1326,(R (R Z4969 u78 78) u93 93),Z1326,Z1326⟩,⟨Z2151,(R Z5488 u114 114),Z2151,Z2151⟩,⟨Z3500,(R (R Z6554 u28 28) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,Z6833,(R u65 Z30 65)⟩,⟨Z780,(R Z4583 u124 124),Z7532,Z780⟩,⟨Z1634,(R Z5220 u124 124),Z1634,Z1634⟩,⟨(R u127 (R u111 Z2444 111) 127),Z5613,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z289,Z4008,(R Z6967 u108 108),Z289⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4780,(R Z7819 u108 108),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,Z5318,Z1822,Z1822⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z5723 u124 124),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4231 u114 114),(R Z7118 u28 28),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z4884 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z5404 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z5986,Z3352,Z3352⟩⟩,⟨⟨Z573,(R Z4391 u93 93),(R Z7303 u108 108),Z573⟩,⟨Z1368,(R (R Z4989 u78 78) u124 124),Z1368,Z1368⟩,⟨Z2198,(R Z5517 u93 93),Z2198,Z2198⟩,⟨Z3563,Z6717,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z6870 u108 108),(R u65 Z63 65)⟩,⟨(R Z810 u78 78),(R Z4642 u124 124),(R Z7608 u108 108),(R Z810 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5241 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R (R Z5638 u114 114) u115 115),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4044 u124 124),(R Z7012 u108 108),(R u71 Z320 71)⟩,⟨Z1046,Z4804,Z1046,Z1046⟩,⟨Z1882,(R Z5340 u100 100),Z1882,Z1882⟩,⟨(R u121 Z2951 121),(R Z5759 u124 124),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z469,Z4263,Z7153,Z469⟩,⟨(R u120 Z1217 120),(R Z4929 u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,Z5435,Z2048,Z2048⟩,⟨Z3390,(R Z6130 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z605,Z4437,(R Z7354 u28 28),Z605⟩,⟨Z1391,(R (R Z5010 u78 78) u124 124),Z1391,Z1391⟩,⟨Z2248,(R (R Z5537 u93 93) u115 115),Z2248,Z2248⟩,⟨Z3613,(R Z6744 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R Z6897 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R (R Z4688 u114 114) u124 124),(R Z7692 u28 28),Z864⟩,⟨Z1726,Z5264,Z1726,Z1726⟩,⟨Z2632,(R Z5665 u100 100),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),(R Z4083 u78 78),Z7057,(R u7 Z337 7)⟩,⟨Z1088,Z4830,Z1088,Z1088⟩,⟨Z1921,(R (R Z5358 u100 100) u115 115),Z1921,Z1921⟩,⟨(R u57 Z3032 57),(R Z5796 u114 114),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z512,(R Z4306 u124 124),(R Z7205 u28 28),Z512⟩,⟨(R u57 Z1248 57),(R Z4948 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5460,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,(R Z6362 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4482 u100 100),(R Z7419 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5034 u78 78) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2266,(R (R Z5566 u93 93) u114 114),Z2266,Z2266⟩,⟨Z3647,Z6768,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3708,Z6807,(R u1 Z17 1)⟩,⟨(R u111 (R u71 Z751 71) 111),Z4558,(R Z7491 u28 28),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u127 Z1588 127),(R Z5202 u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2396 u78 78),Z5599,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3987,Z6934,(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R (R Z4749 u78 78) u124 124),(R (R Z7755 u28 28) u108 108),Z943⟩,⟨Z1787,(R Z5296 u124 124),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z5694 u100 100) u114 114),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,Z7088,(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z4864,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,Z5386,Z1965,Z1965⟩,⟨Z3318,(R (R Z5845 u115 115) u124 124),Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4371 u93 93),Z7273,Z548⟩,⟨Z1337,(R (R (R Z4973 u78 78) u93 93) u114 114),Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5494 u114 114) u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3506,Z6610,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z6842 u28 28),(R u65 Z34 65)⟩,⟨Z790,Z4596,(R Z7568 u28 28),Z790⟩,⟨Z1640,(R Z5225 u93 93),Z1640,Z1640⟩,⟨Z2472,(R Z5619 u114 114),Z2472,Z2472⟩⟩,⟨⟨Z296,Z4017,(R Z6982 u28 28),Z296⟩,⟨(R u84 Z1010 84),(R Z4787 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,(R Z5322 u115 115),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z5732 u114 114),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z446,Z4238,(R Z7124 u108 108),Z446⟩,⟨(R u71 Z1172 71),(R Z4890 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z5413 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3359,Z6006,Z3359,Z3359⟩⟩,⟨⟨Z578,(R (R Z4400 u93 93) u114 114),Z7313,Z578⟩,⟨Z1373,(R (R Z4994 u78 78) u100 100),Z1373,Z1373⟩,⟨(R Z2214 u47 47),(R (R Z5523 u93 93) u100 100),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3570,Z6723,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z6885,(R u65 Z67 65)⟩,⟨(R u1 Z821 1),(R Z4654 u115 115),Z7617,(R u1 Z821 1)⟩,⟨(R u65 Z1694 65),(R Z5248 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),(R (R Z5645 u115 115) u124 124),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u78 78),Z7037,(R u71 Z325 71)⟩,⟨Z1062,(R Z4811 u124 124),Z1062,Z1062⟩,⟨Z1897,Z5344,Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z5768 u114 114),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,Z4272,(R Z7163 u108 108),Z481⟩,⟨Z1222,(R (R Z4935 u78 78) u124 124),Z1222,Z1222⟩,⟨(R Z2055 u56 56),(R Z5443 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3417,(R Z6194 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z625,(R Z4448 u114 114),(R Z7366 u108 108),Z625⟩,⟨(R u84 Z1422 84),(R (R Z5015 u78 78) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,(R Z5543 u93 93),Z2252,Z2252⟩,⟨Z3618,Z6750,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z156,Z3895,Z6905,Z156⟩,⟨(R Z885 u20 20),(R (R Z4703 u115 115) u124 124),(R Z7708 u108 108),(R Z885 u20 20)⟩,⟨Z1737,Z5270,Z1737,Z1737⟩,⟨Z2719,(R Z5672 u100 100),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R Z4088 u78 78),Z7061,(R u7 Z341 7)⟩,⟨Z1103,(R Z4836 u124 124),Z1103,Z1103⟩,⟨(R u54 Z1927 54),Z5364,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z5802 u114 114) u115 115),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z518,Z4318,(R Z7217 u28 28),Z518⟩,⟨(R u121 Z1276 121),(R (R Z4954 u78 78) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),(R Z5467 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3456,Z6418,Z3456,Z3456⟩⟩,⟨⟨Z705,(R Z4488 u100 100),(R Z7440 u108 108),Z705⟩,⟨(R u126 Z1541 126),(R (R Z5040 u78 78) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z5572 u93 93) u114 114) u115 115),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3654,Z6773,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z6813,(R u65 Z21 65)⟩,⟨Z770,Z4563,Z7503,Z770⟩,⟨(R Z1600 u93 93),Z5209,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u111 Z2431 111),(R Z5603 u115 115),(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨Z264,(R Z3993 u93 93),Z6939,Z264⟩,⟨(R u84 Z997 84),Z4771,(R Z7772 u108 108),(R u84 Z997 84)⟩,⟨Z1791,(R Z5303 u115 115),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5708,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4206 u100 100),Z7099,(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),(R Z4870 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u118 118),(R Z5392 u115 115),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3325,(R (R Z5858 u114 114) u124 124),Z3325,Z3325⟩⟩,⟨⟨Z555,(R (R Z4376 u93 93) u100 100),Z7293,Z555⟩,⟨Z1341,(R (R Z4979 u78 78) u100 100),Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z5504 u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3522,(R Z6638 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z6852 u108 108),(R u1 Z38 1)⟩,⟨Z802,(R Z4603 u115 115),(R Z7588 u28 28),Z802⟩,⟨Z1649,(R (R Z5229 u93 93) u114 114),Z1649,Z1649⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5626 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4023,(R Z6993 u28 28),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4791,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1839 u52 52),(R Z5329 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z5739 u114 114),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z456,(R Z4248 u124 124),(R Z7130 u28 28),Z456⟩,⟨Z1182,(R Z4899 u124 124),Z1182,Z1182⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5422 u93 93),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3376,Z6030,Z3376,Z3376⟩⟩,⟨⟨Z593,(R Z4408 u93 93),Z7332,Z593⟩,⟨Z1378,(R (R Z4998 u78 78) u100 100),Z1378,Z1378⟩,⟨(R u111 Z2233 111),(R (R (R Z5527 u93 93) u100 100) u115 115),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3579,Z6731,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z6889,(R u65 Z71 65)⟩,⟨(R u65 Z845 65),(R Z4667 u124 124),(R Z7633 u28 28),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5252 u100 100) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2566 54),(R Z5655 u100 100),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4067 u78 78) u93 93),(R Z7043 u28 28),(R u71 Z329 71)⟩,⟨(R Z1074 u93 93),(R Z4816 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1902,Z5348,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z5775 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4283,Z7179,(R Z488 u78 78)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4940 u78 78) u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u120 Z2070 120),(R Z5447 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3425,Z6234,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4463 u124 124),(R Z7379 u108 108),(R (R Z649 u78 78) u93 93)⟩,⟨(R u84 Z1428 84),(R Z5022 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2256,(R (R Z5549 u93 93) u124 124),Z2256,Z2256⟩,⟨Z3633,Z6756,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3927 u100 100),(R Z6913 u108 108),(R Z164 u20 20)⟩,⟨Z895,(R Z4734 u78 78),(R Z7723 u108 108),Z895⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5275 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u54 Z2726 54),(R Z5676 u100 100),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4098 u78 78) u114 114),Z7071,(R u71 Z361 71)⟩,⟨Z1110,(R Z4841 u100 100),Z1110,Z1110⟩,⟨(R u54 Z1934 54),(R Z5368 u115 115),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5812 u124 124),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z525,Z4330,(R Z7228 u28 28),Z525⟩,⟨Z1296,(R Z4958 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2119 121),(R Z5475 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3471,(R Z6494 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4498 u100 100),(R Z7447 u28 28),(R u7 Z716 7)⟩,⟨Z1554,(R (R Z5047 u78 78) u115 115),Z1554,Z1554⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R Z5579 u93 93) u115 115) u124 124),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3663,Z6785,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z6794,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z4532 u114 114),(R Z7464 u108 108),(R u71 Z739 71)⟩,⟨Z1564,Z5195,Z1564,Z1564⟩,⟨(R Z2346 u125 125),(R Z5590 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z189 u100 100),(R Z3973 u78 78),(R Z6922 u28 28),(R Z189 u100 100)⟩,⟨(R Z915 u114 114),(R Z4741 u78 78),(R Z7743 u28 28),(R Z915 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5285,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2761,(R Z5683 u100 100),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4113 u78 78) u124 124),Z7076,(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),(R Z4853 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1952,Z5375,Z1952,Z1952⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z5824 u114 114),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z540,(R Z4348 u114 114),(R Z7250 u28 28),Z540⟩,⟨Z1317,(R (R Z4966 u78 78) u93 93),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z5482 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3491,(R Z6538 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R Z6829 u28 28),(R u65 Z27 65)⟩,⟨Z777,(R Z4571 u115 115),Z7515,Z777⟩,⟨(R (R Z1630 u30 30) u64 64),Z5215,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z5610,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z272,(R Z4002 u100 100),(R Z6961 u28 28),Z272⟩,⟨(R u84 Z1002 84),Z4776,Z7802,(R u84 Z1002 84)⟩,⟨(R Z1817 u115 115),(R Z5315 u100 100),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z5715 u124 124),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4224,Z7109,(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z4879,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5399,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3339,Z5966,Z3339,Z3339⟩⟩,⟨⟨(R Z569 u28 28),(R Z4386 u93 93),Z7298,(R Z569 u28 28)⟩,⟨(R Z1363 u28 28),(R (R Z4985 u78 78) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R Z5514 u93 93),Z2189,Z2189⟩,⟨Z3547,Z6714,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z6863,(R u1 Z43 1)⟩,⟨(R Z807 u78 78),(R Z4628 u114 114),(R (R Z7593 u28 28) u108 108),(R Z807 u78 78)⟩,⟨(R Z1658 u128 128),Z5237,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5633 u115 115),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4036,Z7002,(R u7 Z317 7)⟩,⟨Z1028,(R Z4797 u124 124),Z1028,Z1028⟩,⟨Z1874,(R (R Z5335 u93 93) u115 115),Z1874,Z1874⟩,⟨(R u57 Z2947 57),Z5754,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,(R Z4259 u93 93),Z7146,Z462⟩,⟨(R u120 Z1212 120),(R (R Z4925 u78 78) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,(R (R Z5429 u93 93) u124 124),Z2030,Z2030⟩,⟨Z3385,(R Z6086 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z598 u108 108),(R Z4422 u100 100),Z7346,(R Z598 u108 108)⟩,⟨Z1388,(R Z5005 u78 78),Z1388,Z1388⟩,⟨Z2245,(R Z5534 u93 93),Z2245,Z2245⟩,⟨Z3596,Z6740,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z6894,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4685 u114 114) u124 124),(R Z7669 u108 108),(R u65 Z854 65)⟩,⟨Z1714,Z5260,Z1714,Z1714⟩,⟨Z2626,(R (R Z5661 u100 100) u124 124),Z2626,Z2626⟩⟩,⟨⟨Z334,(R Z4080 u78 78),Z7052,Z334⟩,⟨(R u54 Z1080 54),(R Z4822 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1914,(R Z5355 u100 100),Z1914,Z1914⟩,⟨(R u57 Z3020 57),(R Z5790 u114 114),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4291 u114 114),(R Z7198 u108 108),Z493⟩,⟨(R u57 Z1242 57),(R Z4945 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨Z3441,Z6326,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4474 u100 100),(R Z7407 u108 108),Z657⟩,⟨(R Z1443 u124 124),(R (R Z5030 u78 78) u114 114),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2261,(R Z5559 u93 93),Z2261,Z2261⟩,⟨Z3642,Z6765,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,Z6799,(R u1 Z14 1)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z4547 u124 124),(R Z7479 u108 108),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1584,Z5199,Z1584,Z1584⟩,⟨(R u126 Z2386 126),(R Z5594 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3984,Z6926,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4745 u78 78) u114 114),(R (R Z7750 u28 28) u108 108),(R Z938 u20 20)⟩,⟨Z1770,(R Z5292 u114 114),Z1770,Z1770⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5689 u100 100),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4190,Z7084,(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),Z4860,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,Z5382,Z1959,Z1959⟩,⟨(R u127 (R u111 Z3257 111) 127),(R (R Z5838 u114 114) u115 115),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z545,(R Z4363 u124 124),(R Z7261 u108 108),Z545⟩,⟨Z1328,(R (R Z4970 u78 78) u93 93),Z1328,Z1328⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5489 u115 115),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3501,(R Z6566 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R Z6835 u108 108),(R u65 Z31 65)⟩,⟨Z782,(R Z4584 u124 124),Z7547,Z782⟩,⟨Z1635,(R Z5222 u93 93),Z1635,Z1635⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z5615 u124 124),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z292,Z4010,Z6971,Z292⟩,⟨(R u84 Z1007 84),(R Z4782 u124 124),(R Z7823 u108 108),(R u84 Z1007 84)⟩,⟨Z1823,Z5319,Z1823,Z1823⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z5726 u114 114),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4232 u114 114),Z7119,(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z4885,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R (R Z5406 u114 114) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R Z5990 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z4392 u93 93),Z7308,Z574⟩,⟨Z1369,(R (R Z4991 u78 78) u100 100),Z1369,Z1369⟩,⟨(R Z2210 u47 47),(R (R Z5519 u93 93) u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3564,Z6719,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R Z6874 u108 108),(R u65 Z64 65)⟩,⟨Z811,(R Z4643 u124 124),Z7612,Z811⟩,⟨(R u1 Z1672 1),Z5243,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5639 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4054 u78 78),Z7017,(R u71 Z321 71)⟩,⟨Z1049,Z4806,Z1049,Z1049⟩,⟨Z1885,Z5341,Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z5761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z470,Z4264,(R Z7154 u108 108),Z470⟩,⟨(R u84 Z1219 84),(R Z4930 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2052,Z5436,Z2052,Z2052⟩,⟨Z3412,Z6138,Z3412,Z3412⟩⟩,⟨⟨Z609,Z4440,(R Z7355 u28 28),Z609⟩,⟨Z1392,(R Z5012 u78 78),Z1392,Z1392⟩,⟨Z2249,(R Z5538 u93 93),Z2249,Z2249⟩,⟨Z3614,Z6747,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,Z6900,(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,(R Z4695 u115 115),(R (R Z7693 u28 28) u108 108),Z873⟩,⟨Z1729,(R Z5266 u124 124),Z1729,Z1729⟩,⟨(R Z2634 u52 52),(R (R Z5666 u100 100) u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4084 u78 78),(R Z7058 u28 28),(R u7 Z338 7)⟩,⟨(R u54 Z1089 54),(R Z4832 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1923,(R Z5359 u100 100),Z1923,Z1923⟩,⟨(R u57 Z3033 57),(R Z5797 u115 115),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,(R Z4307 u124 124),Z7207,Z514⟩,⟨(R u121 Z1265 121),(R (R Z4950 u78 78) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2097 57),(R Z5462 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3451,Z6370,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4484 u100 100),(R Z7424 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5036 u78 78) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2268,(R (R Z5567 u93 93) u115 115),Z2268,Z2268⟩,⟨Z3649,(R Z6769 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z6808 u28 28),(R u1 Z18 1)⟩,⟨Z758,Z4560,Z7493,Z758⟩,⟨(R u127 Z1589 127),(R Z5203 u115 115),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u111 Z2428 111),Z5600,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3988,(R Z6936 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),Z4768,(R (R Z7759 u28 28) u108 108),(R u84 Z945 84)⟩,⟨Z1788,(R (R Z5298 u114 114) u115 115),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4199 u93 93),Z7095,(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z4866 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,(R Z5388 u124 124),Z1968,Z1968⟩,⟨Z3319,(R Z5848 u124 124),Z3319,Z3319⟩⟩,⟨⟨Z550,(R Z4372 u93 93),(R Z7274 u108 108),Z550⟩,⟨Z1338,(R (R (R Z4974 u78 78) u93 93) u115 115),Z1338,Z1338⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5495 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3517,(R Z6614 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z6843 u28 28),Z35⟩,⟨Z791,(R Z4597 u114 114),(R Z7578 u28 28),Z791⟩,⟨Z1643,(R Z5226 u93 93),Z1643,Z1643⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5621,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4020,Z6985,(R Z297 u78 78)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4788,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1831,(R Z5325 u124 124),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z5733 u115 115),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z450,Z4240,Z7127,Z450⟩,⟨(R u71 Z1174 71),(R (R Z4892 u114 114) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5418 u93 93),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3372,Z6010,Z3372,Z3372⟩⟩,⟨⟨Z580,(R (R Z4402 u93 93) u115 115),Z7320,Z580⟩,⟨Z1375,(R (R Z4995 u78 78) u100 100),Z1375,Z1375⟩,⟨(R u111 Z2226 111),(R (R Z5524 u93 93) u100 100),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3572,Z6724,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z6886,(R u65 Z68 65)⟩,⟨(R u1 Z823 1),(R Z4655 u115 115),(R Z7619 u108 108),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5249 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z5648 u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u78 78),Z7038,(R u71 Z326 71)⟩,⟨(R Z1070 u93 93),(R Z4813 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1898,Z5345,Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z5770,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z482,Z4274,(R Z7169 u108 108),Z482⟩,⟨(R u120 Z1223 120),(R Z4937 u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2058,(R Z5444 u100 100),Z2058,Z2058⟩,⟨Z3418,Z6202,Z3418,Z3418⟩⟩,⟨⟨Z638,(R Z4451 u115 115),Z7370,Z638⟩,⟨Z1423,(R Z5017 u78 78),Z1423,Z1423⟩,⟨Z2253,(R Z5544 u93 93),Z2253,Z2253⟩,⟨Z3619,Z6753,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,(R Z3898 u78 78),Z6906,Z159⟩,⟨(R Z887 u20 20),(R (R Z4704 u115 115) u124 124),Z7712,(R Z887 u20 20)⟩,⟨Z1738,(R Z5271 u114 114),Z1738,Z1738⟩,⟨(R u54 Z2722 54),(R Z5673 u100 100),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4092 u78 78),(R Z7064 u108 108),(R u7 Z342 7)⟩,⟨Z1104,(R Z4838 u100 100),Z1104,Z1104⟩,⟨Z1928,Z5365,Z1928,Z1928⟩,⟨(R u121 Z3060 121),(R Z5803 u114 114),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,Z4320,Z7220,Z519⟩,⟨(R u121 Z1277 121),(R Z4955 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5469,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3458,Z6422,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4490 u100 100) u114 114),(R Z7444 u28 28),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5042 u78 78) u114 114) u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5573 u93 93) u114 114),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3656,Z6774,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z6814 u108 108),(R u65 Z22 65)⟩,⟨Z771,Z4564,Z7505,Z771⟩,⟨Z1606,(R Z5210 u100 100),Z1606,Z1606⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5604,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨Z267,(R Z3994 u93 93),Z6940,Z267⟩,⟨(R u84 Z998 84),(R Z4772 u100 100),(R Z7778 u108 108),(R u84 Z998 84)⟩,⟨(R Z1813 u100 100),(R (R Z5305 u115 115) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z5709,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4208 u100 100),Z7101,(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),Z4872,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z5393,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3326,(R (R Z5864 u115 115) u124 124),Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4379 u93 93),Z7294,Z557⟩,⟨Z1352,(R Z4980 u78 78),Z1352,Z1352⟩,⟨(R Z2185 u108 108),(R (R Z5509 u93 93) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3524,(R Z6658 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z6856,(R u1 Z39 1)⟩,⟨Z803,Z4608,(R Z7589 u28 28),Z803⟩,⟨(R Z1654 u128 128),(R Z5231 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u111 Z2482 111),(R Z5627 u115 115),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u7 Z308 7),Z4024,(R Z6994 u28 28),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4792,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1842 u52 52),(R Z5330 u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2940 57),(R (R Z5741 u114 114) u124 124),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z457,Z4254,(R Z7132 u28 28),Z457⟩,⟨(R Z1203 u20 20),(R Z4921 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5424 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3378,Z6038,Z3378,Z3378⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4413 u93 93) u124 124),(R Z7333 u28 28),(R Z594 u108 108)⟩,⟨Z1379,(R (R (R Z5000 u78 78) u100 100) u124 124),Z1379,Z1379⟩,⟨(R u111 Z2234 111),(R (R Z5528 u93 93) u100 100),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3589,Z6732,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z6890,Z87⟩,⟨(R u65 Z847 65),(R Z4668 u124 124),(R Z7639 u108 108),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5254 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2567 54),(R Z5656 u100 100),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4068 u78 78) u93 93),Z7044,(R u71 Z330 71)⟩,⟨(R Z1075 u93 93),(R Z4817 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1903,(R Z5350 u124 124),Z1903,Z1903⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z5777 u114 114) u124 124),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z489 u78 78),Z4284,Z7181,(R Z489 u78 78)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4941 u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2071,(R (R Z5448 u100 100) u114 114),Z2071,Z2071⟩,⟨Z3427,Z6298,Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4464 u124 124),Z7383,(R (R Z650 u78 78) u93 93)⟩,⟨(R u84 Z1431 84),(R (R Z5023 u78 78) u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2257,(R Z5551 u93 93),Z2257,Z2257⟩,⟨Z3635,Z6757,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3931,Z6917,(R Z166 u20 20)⟩,⟨(R u84 Z901 84),(R Z4735 u78 78),(R Z7734 u28 28),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),Z5278,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2729 54),(R (R Z5678 u100 100) u124 124),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4099 u78 78) u114 114),(R Z7072 u28 28),(R u71 Z362 71)⟩,⟨Z1113,(R Z4842 u100 100),Z1113,Z1113⟩,⟨Z1937,Z5369,Z1937,Z1937⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5817 u114 114),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z526,Z4332,(R Z7234 u108 108),Z526⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4960 u78 78) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5476 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3472,Z6502,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4506 u100 100) u124 124),(R Z7448 u28 28),(R u7 Z719 7)⟩,⟨Z1555,(R (R (R Z5049 u78 78) u115 115) u124 124),Z1555,Z1555⟩,⟨(R u111 Z2323 111),(R (R Z5582 u93 93) u124 124),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3665,Z6786,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39510 ok39510)
