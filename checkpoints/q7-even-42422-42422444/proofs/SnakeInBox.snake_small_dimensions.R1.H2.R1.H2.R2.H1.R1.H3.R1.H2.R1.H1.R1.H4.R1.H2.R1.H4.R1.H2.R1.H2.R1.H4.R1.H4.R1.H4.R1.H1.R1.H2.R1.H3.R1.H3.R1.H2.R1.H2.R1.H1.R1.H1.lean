import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s40124 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 909809595080851478) (lf 155653)) (node (lf 1017906985415508131) (lf 8265096191712208519192) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14161584323) (lf 8486322028001467220020) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479630) (lf 137998104690700) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 792724800862027814) (lf 81000834017446539126980612)) (node (lf 3288670217) (lf 7527109337371195686940) (lf 3288670217) (lf 3288670217)) (node (lf 120410416455883) (lf 8043618185729653817398) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 1130494776941264932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 819740903148535836) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 9150422822457658785832) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 8855473085556978401338) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762365821102) (lf 1130525566756962392) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407060603027) (lf 8412417942723020161048) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691421737) (lf 8486322023603420708908) (lf 3691421737) (lf 3691421737)) (node (lf 123709622509721) (lf 8634103164865969160278) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884563640382) (lf 7453376395475658784780) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597603) (lf 3227943) (lf 7969786158045244817434) (lf 1597603)) (node (lf 125905692598437) (lf 9150566928849641881624) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 8486421107193269551156) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248821409) (lf 137999446966292) (lf 17248821409) (lf 17248821409))) (node (node (lf 385041) (lf 3490145) (lf 7969849217236121141290) (lf 385041)) (node (lf 58827831877675) (lf 8855464061865049227292) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980237) (lf 8043744286519220420662) (lf 13758980237) (lf 13758980237)) (node (lf 1126030764498763978) (lf 1130522264866586662) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 118209782145171) (lf 1008905281637974068) (lf 118209782145171) (lf 118209782145171)) (node (lf 8781505959783715651750) (lf 8412679160297501147176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237843) (lf 8634058123372137234508) (lf 121510599237843) (lf 121510599237843)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397517) (lf 9150341748868272947224) (lf 88521223397517) (lf 88521223397517)) (node (lf 11511308763640348606488) (lf 8486421102795223040044) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 52232909840411) (lf 9150639022727563657306) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 972865486348091412) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3522869) (lf 7969741125347505913888) (lf 13221601413)) (node (lf 56628540137507) (lf 9150666008041444212760) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736546106338197510) (lf 8486466143189543338036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 1130507970141470742) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 3359091) (lf 8781560002974881234992) (lf 1140957193)) (node (lf 1053944579064430763) (lf 9150359772062875484200) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1958095) (lf 8855473083357955145782) (lf 1958095) (lf 1958095)) (node (lf 69826572574827) (lf 1130512369932877872) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5972893719) (lf 1144016568994218042) (lf 5972893719) (lf 5972893719)) (node (lf 797232803100295312) (lf 9150593959243499175976) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 9150666036628746534988) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 7453250292487068925960) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112407) (lf 7822230218754297856024) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 8412697176895033917484) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 9371981942711529554020) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 999907975236206612) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098951421958) (lf 3227973) (lf 909815092638990368) (lf 9740061028098951421958)) (node (lf 8486322021408760414342) (lf 9371720694350722990108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1777861) (lf 8486529193584326639668) (lf 1777861) (lf 1777861)) (node (lf 108203214782563847118798886) (lf 1130514567479771162) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 3383707) (lf 8781623067663315697738) (lf 1204243)) (node (lf 95119232770189) (lf 7527091329569755938856) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079629) (lf 9371909862027747311674) (lf 16175079629) (lf 16175079629)) (node (lf 132507192090799) (lf 1130514570298343492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118757994471574) (lf 1117018059967332359) (lf 118757994471574) (lf 118757994471574)) (node (lf 16376045732) (lf 6715425585324827770924) (lf 16376045732) (lf 16376045732)) (node (lf 53332287348821) (lf 9150611997831264501844) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056411) (lf 7453160222693544607756) (lf 2056411) (lf 2056411))) (node (node (lf 1008894837687255184) (lf 8486322012608304431128) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 139650796044470) (lf 8634112148975479734316) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451359) (lf 1130480481410842632) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 7453223278585886048278) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3440925) (lf 7010483408616565243930) (lf 286739)) (node (lf 55528894341157) (lf 8855392002071987912728) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 9371765743541136310324) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 1130493675819008012) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112710479126669) (lf 3440987) (lf 7453376409769309945894) (lf 112710479126669)) (node (lf 97318121824421) (lf 9371783744745506291740) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314800843) (lf 8855274924974350483510) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282160193960349040680) (lf 1130512369127571492) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980840614172431630340) (lf 1035920280117379083) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449468967) (lf 8486421100596199784488) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 9371999934020294885434) (lf 14430134467) (lf 14430134467)) (node (lf 7584211049) (lf 1130534362850115672) (lf 7584211049) (lf 7584211049))) (node (node (lf 119857237680274) (lf 9371648634557661675544) (lf 119857237680274) (lf 119857237680274)) (node (lf 450585) (lf 9371765739143089799212) (lf 450585) (lf 450585)) (node (lf 15101272277) (lf 9371981935014948159574) (lf 15101272277) (lf 15101272277)) (node (lf 141304358887615) (lf 8781559983183671934988) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 8191210137324945391642) (lf 1409359877)) (node (lf 99517413499013) (lf 8855446045267516456984) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 9371864822732938641460) (lf 15369674949) (lf 15369674949)) (node (lf 6913024067) (lf 138001460477972) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 3424615) (lf 8191264189316566958122) (lf 385055)) (node (lf 90068884478223274941366282) (lf 9150638988642703196188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 8486484158687564480566) (lf 121509793800333) (lf 121509793800333)) (node (lf 925803) (lf 1130500274902138922) (lf 925803) (lf 925803))) (node (node (lf 963870386017198214) (lf 1144013270459334708) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7583703085) (lf 9150548923247225389096) (lf 7583703085) (lf 7583703085)) (node (lf 1098997070630109380) (lf 9150593979034708475980) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056419) (lf 8191029983444245594120) (lf 2056419) (lf 2056419))) (node (node (lf 990879889489084556) (lf 7822194189957278826520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1414164371814629418) (lf 9371864818334892130348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733439179) (lf 9372063002007264231514) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 972867685371379732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 3440955) (lf 7969786161343779700768) (lf 319495)) (node (lf 88859811120685952419553286) (lf 6641584557038233780252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 9371909858729212428340) (lf 15503777987) (lf 15503777987)) (node (lf 13134550210374361710628) (lf 1130522263792844822) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3288473609) (lf 3506547) (lf 7453376422963449479230) (lf 3288473609)) (node (lf 26941055131685) (lf 7527082322370501181480) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 9150639002936354357302) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574799) (lf 1130522265537675312) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48929945329673) (lf 1035945568885194763) (lf 48929945329673) (lf 48929945329673)) (node (lf 1080961229026295952) (lf 9150611973642008690728) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 8412679184486756958292) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7453340364479616499720) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022470681) (lf 8412526029114077249560) (lf 18144022470681) (lf 18144022470681)) (node (lf 12684992669) (lf 9150566939844758159404) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9150666049822886068324) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 1071967769371164692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11342585993) (lf 3260743) (lf 7453232293481722200100) (lf 11342585993)) (node (lf 26940786663461) (lf 7822230220953321111580) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760544960648) (lf 9371972909123995729972) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407143297191) (lf 1130534358689366042) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 3506559) (lf 1071978764487688286) (lf 10403111059)) (node (lf 103915728511117) (lf 8264961092519480180776) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843345) (lf 8634058113476532584506) (lf 1843345) (lf 1843345)) (node (lf 140203907735759) (lf 138001863475268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 1144040757645852683) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 7896017206044386557996) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348761) (lf 9150639019429028773972) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 7969687071156861091852) (lf 2056381) (lf 2056381))) (node (node (lf 1335331) (lf 9371765728147973521432) (lf 1335331) (lf 1335331)) (node (lf 516145) (lf 9150638997438796218412) (lf 516145) (lf 516145)) (node (lf 105785658223678075989245982) (lf 1130491476527284232) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227925) (lf 7969741119849947774998) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 720660609754202138) (lf 1204357)) (node (lf 95119098552483) (lf 8265105198911463276568) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 8412553066105004310580) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 1130507969470382092) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 774704907479523460) (lf 3211615) (lf 8191264187117543702566) (lf 774704907479523460)) (node (lf 792726454291169416) (lf 8043735265026314502172) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398221003) (lf 8412634131997808754742) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449960523) (lf 1130534359360454692) (lf 7449960523) (lf 7449960523))) (node (node (lf 84022336846697872777953286) (lf 918828891043889196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819243183) (lf 7896161319033439420456) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 8412670172889455689804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952559) (lf 138004682096744) (lf 17248952559) (lf 17248952559))) (node (node (lf 1286173) (lf 7527028270378879615000) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 8855274919476792344620) (lf 434201) (lf 434201)) (node (lf 14564368537) (lf 8486529214475047567450) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118554302) (lf 909809593067159572) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 8191264180520473935898) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 8634103130781108699160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 8412670159695316156468) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 138003608223764) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3309929) (lf 7453340386469849055280) (lf 1187975)) (node (lf 129204361732267) (lf 6715389554328785485864) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 9371927874227233570870) (lf 6375989323) (lf 6375989323)) (node (lf 925797) (lf 1103492970789290026) (lf 925797) (lf 925797))) (node (node (lf 13745439023113) (lf 1026920779659116598) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 8634058103580927934504) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 9150611993433217990732) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 7969714090555602108424) (lf 2040053) (lf 2040053))) (node (node (lf 990895282853224588) (lf 8486276976612030644248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 105015911211163) (lf 8855392013067104190508) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675162) (lf 9150612004428334268512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 972870983906312212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 3309887) (lf 8191210140623480274976) (lf 1368199)) (node (lf 100617059377319) (lf 8633832917002489233436) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044291) (lf 8855419039062914973748) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 1130493676758532122) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879456909) (lf 3408249) (lf 8781560010671462629438) (lf 11879456909)) (node (lf 3020251173) (lf 8264952085320225423400) (lf 3020251173) (lf 3020251173)) (node (lf 15101190349) (lf 9372062982216054931510) (lf 15101190349) (lf 15101190349)) (node (lf 110621361578709332567834670) (lf 1130511271360757822) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5972959257) (lf 1053962166686400519) (lf 5972959257) (lf 5972959257)) (node (lf 3959840787) (lf 9150620980841263448104) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 8412697198885266473044) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264484952) (lf 7969903241739952013320) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6509830173) (lf 9150395792063801491480) (lf 6509830173) (lf 6509830173)) (node (lf 8523341879) (lf 8855446056262632734764) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 9150639029324633423974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 7010456384819777716246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 221195) (lf 3244363) (lf 7453340379872779288612) (lf 221195)) (node (lf 26940786663433) (lf 8633886960198017777692) (lf 26940786663433) (lf 26940786663433)) (node (lf 50032947060803) (lf 8855491096656953032756) (lf 50032947060803) (lf 50032947060803)) (node (lf 130857387475110) (lf 1130507970812559392) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 15944596496403) (lf 819738704125280280) (lf 15944596496403) (lf 15944596496403)) (node (lf 846773498580123788) (lf 8855256902879259574312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 131407411994799) (lf 1130525565549002822) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 50031738724379) (lf 1117024658043895920) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 8486313016404165951532) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 9150566962934502342742) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 7453223273088327909388) (lf 2007261) (lf 2007261))) (node (node (lf 3422871587) (lf 8633913979596758794264) (lf 3422871587) (lf 3422871587)) (node (lf 175926021586976) (lf 9372062976718496792620) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025162959) (lf 1130507969201946632) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211543) (lf 7969786155846221561878) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 7969741122048971030554) (lf 1335431)) (node (lf 125905692565667) (lf 9371909843336049639448) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 9371783757939645825076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321377) (lf 137998105378828) (lf 15101321377) (lf 15101321377))) (node (node (lf 918828892453707908) (lf 3342687) (lf 999890383721447462) (lf 918828892453707908)) (node (lf 96768366002312) (lf 8265123215508996046876) (lf 96768366002312) (lf 96768366002312)) (node (lf 5167996997) (lf 9371864823832450269238) (lf 5167996997) (lf 5167996997)) (node (lf 131407411962059) (lf 1130511269750145062) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279781031942) (lf 1116987274648551468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 8634031081983163662376) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522516036) (lf 9150539935839179931724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140753663541424) (lf 720650709317615624) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 18143888187405) (lf 8412471985918548705304) (lf 18143888187405) (lf 18143888187405)) (node (lf 335897) (lf 7896125292435443646508) (lf 335897) (lf 335897)) (node (lf 136904298930329) (lf 8634112174264247173210) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249067257) (lf 909811792090447892) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 9463472261) (lf 3244337) (lf 8781623041275036631066) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 8855473066865280729112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 3285391) (lf 7453376415266868084784) (lf 1695879)) (node (lf 102816082649251) (lf 8264916056523206393896) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 8855464076158700388406) (lf 7449862223) (lf 7449862223)) (node (lf 827437) (lf 138000118644778) (lf 827437) (lf 827437))) (node (node (lf 2214797335) (lf 981886982408585274) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 8412724196293774934056) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 9150621000632472748108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523817079) (lf 6272640657369000624136) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612447) (lf 9371720692151699734552) (lf 6375612447) (lf 6375612447)) (node (lf 9224227824150619963546) (lf 8634040091381441675308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 9372026976508780085344) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 972881979022753812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 7453376406470775062560) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 7822194192156302082076) (lf 127005875298467) (lf 127005875298467)) (node (lf 13356277897) (lf 8634085131775761973300) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616103) (lf 1130507970409906202) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187977) (lf 3187075) (lf 999907975907491910) (lf 1187977)) (node (lf 97318390292645) (lf 8855247895680004816936) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079631) (lf 9150503897146556252218) (lf 16175079631) (lf 16175079631)) (node (lf 110621361574202983892762670) (lf 1130522266477199422) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 119307280507017) (lf 1026943869403299936) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557072917) (lf 9371999924124690235432) (lf 3557072917) (lf 3557072917)) (node (lf 972895731106496662) (lf 9150593983432754987092) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712106200) (lf 8191327221019652587528) (lf 16712106200) (lf 16712106200))) (node (node (lf 88521223381137) (lf 7896026202248525037592) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200551866551) (lf 8634103141776224976940) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701903) (lf 9150666053121420951658) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 24740152582149) (lf 3424597) (lf 8781559996377811468324) (lf 24740152582149)) (node (lf 3288670245) (lf 6863008536317934354460) (lf 3288670245) (lf 3288670245)) (node (lf 99739700883462732043010058) (lf 9372026952319524274228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498665) (lf 1130522264463933472) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 29139004497941) (lf 1008889888475185176) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 8412553059507934543912) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8855464078357723643962) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452463) (lf 1130525565817438282) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590831888008332066826) (lf 6862891440528599253016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12752183446) (lf 9371756731943835041836) (lf 12752183446) (lf 12752183446)) (node (lf 136903762043093) (lf 8855446079352376918102) (lf 136903762043093) (lf 136903762043093)) (node (lf 2089087) (lf 7969786150348663422988) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 8412634115505134338072) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 7896026217641687826484) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 1130522262853320712) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326231) (lf 8191210135125922136086) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 286725) (lf 3293467) (lf 8781559988681230073878) (lf 286725)) (node (lf 1351717) (lf 8412670144302153367576) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8633895980591412068404) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621446862) (lf 1130485979237498892) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 81000834017453136398098442) (lf 3490135) (lf 7453340380972290916390) (lf 81000834017453136398098442)) (node (lf 7046832169) (lf 7822257242551085383708) (lf 7046832169) (lf 7046832169)) (node (lf 120410282221763) (lf 8412553067204515938358) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 1130496975964553252) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801122309) (lf 954848891969896476) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243499) (lf 9371783751342576058408) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 9371981919621785370682) (lf 14295916739) (lf 14295916739)) (node (lf 9372026984762097385646) (lf 134704670769240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120409073885339) (lf 8486204919017992585240) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421721) (lf 8633895976193365557292) (lf 3691421721) (lf 3691421721)) (node (lf 16711885015) (lf 8855464093750886432854) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563509310) (lf 7969903243938975268876) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 873787397950718084) (lf 3260711) (lf 7231979445490303877146) (lf 873787397950718084)) (node (lf 99517145063557) (lf 9371927857734559154200) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182403) (lf 8633995059783214399540) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 137999849668628) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 647185) (lf 3514795) (lf 7453367404769078444074) (lf 647185)) (node (lf 58827831894059) (lf 9150611967044938924060) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 8634040096878999814198) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764498763946) (lf 1130525563401519142) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 819738705199775878) (lf 1053941277911760948) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1450033) (lf 8486466136592473571368) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 9150566957436944203852) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 7010438362724686807048) (lf 2056437) (lf 2056437))) (node (node (lf 103914654638221) (lf 9371702677753190219800) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 8633995055385167888428) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 9371999951612480929882) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17248952545) (lf 999887084514967572) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 7453250305681208459296) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 9372026936926361485336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504854511622) (lf 8634040095779488186420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7047258181) (lf 1130512368188047382) (lf 7047258181) (lf 7047258181))) (node (node (lf 2214731789) (lf 3391859) (lf 8191327243009885143088) (lf 2214731789)) (node (lf 1053944578930204834) (lf 9371720700947792756776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893198023) (lf 9150620988537844842550) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 1103492971191943216) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143619751945) (lf 1035944471588290644) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328744) (lf 8486529186987256873000) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748119) (lf 9372026965513663807564) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 7453277314084833198088) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596055) (lf 7896017195049270280216) (lf 6375596055) (lf 6375596055)) (node (lf 12685107357) (lf 8486484153190006341676) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 8855491123045232099428) (lf 15101305037) (lf 15101305037)) (node (lf 3383707) (lf 972888576092618772) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11342520453) (lf 3162439) (lf 8781559994178788212768) (lf 11342520453)) (node (lf 8486322024707362447494) (lf 6715425576528734748700) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1613961) (lf 8634103146174271488052) (lf 1613961) (lf 1613961)) (node (lf 131407143526599) (lf 1130522264061280282) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 3408255) (lf 999917871512141912) (lf 1543675923)) (node (lf 103915460059277) (lf 7822239234749645635624) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101173905) (lf 8265123232001670463546) (lf 15101173905) (lf 15101173905)) (node (lf 140203907735783) (lf 1130522266879852612) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118757524684936) (lf 1117018060974129252) (lf 118757524684936) (lf 118757524684936)) (node (lf 134153036538020) (lf 6862999537914772619308) (lf 134153036538020) (lf 134153036538020)) (node (lf 66526426882133) (lf 8634112170965712289876) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 7969669056758351577100) (lf 2056379) (lf 2056379))) (node (node (lf 123156108116120) (lf 8633895965198249279512) (lf 123156108116120) (lf 123156108116120)) (node (lf 139650796044462) (lf 8855473077860397006892) (lf 139650796044462) (lf 139650796044462)) (node (lf 105784551419033653416149022) (lf 137997836255240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326223) (lf 7969732112650693017622) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 7305631313796454940698) (lf 548883)) (node (lf 88253503491431971867082756) (lf 9150539907251877609496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 7822257255745224917044) (lf 14161633475) (lf 14161633475)) (node (lf 193520556818520) (lf 1130494775330652172) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 95118293049477) (lf 3490139) (lf 7969885243834116915238) (lf 95118293049477)) (node (lf 92919941079177) (lf 8412634117704157593628) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 9150422830154240180278) (lf 129207314768067) (lf 129207314768067)) (node (lf 13282196222757368004648) (lf 1130514568150859812) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83418980840616371454885892) (lf 1053934680841994280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 8633995053186144632872) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 9150666026733141884986) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 138003608305758) (lf 7584210993) (lf 7584210993))) (node (node (lf 119859250954395) (lf 6346436649659320827928) (lf 119859250954395) (lf 119859250954395)) (node (lf 991287) (lf 8043618180232095678508) (lf 991287) (lf 991287)) (node (lf 136904298930389) (lf 9150666042126304673878) (lf 136904298930389) (lf 136904298930389)) (node (lf 141304358756543) (lf 8191327223218675843084) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 855768598575562778) (lf 2483101701)) (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 7896161325630509187124) (lf 14295801989) (lf 14295801989)) (node (lf 6913024035) (lf 138001997414420) (lf 6913024035) (lf 6913024035))) (node (node (lf 647199) (lf 3457383) (lf 909820590197129258) (lf 647199)) (node (lf 90068884532267570048622602) (lf 9150666010240467468316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 8634058111277509328950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 876645) (lf 1130507971483648042) (lf 876645) (lf 876645))) (node (node (lf 963870385950048390) (lf 837769590141796359) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62125695672337) (lf 9371909852132142661672) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269653364932) (lf 8486529206778466173004) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 5903651732698609958920) (lf 2056403) (lf 2056403))) (node (node (lf 990895282853224602) (lf 7895981166252251250712) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1414164371814629402) (lf 7896161321232462676012) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 8486529217773582450784) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 909818389160312852) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3506491) (lf 8191147090228696973344) (lf 581639)) (node (lf 88859811120685952352403462) (lf 6715371533333206204444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430101703) (lf 8265123228703135580212) (lf 14430101703) (lf 14430101703)) (node (lf 125909316706469) (lf 1130525562327777302) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 3539315) (lf 7969903271426765963326) (lf 3288604689)) (node (lf 26941055131661) (lf 7822230227550390878248) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 9371999931821271629878) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 1130525564072607792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5972893717) (lf 1053959969609433174) (lf 5972893717) (lf 5972893717)) (node (lf 1080961228892078224) (lf 9371972902526925963304) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631495) (lf 8486466160781729382484) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7969849198544423469064) (lf 2039929) (lf 2039929))) (node (node (lf 2214846493) (lf 8486313005409049673752) (lf 2214846493) (lf 2214846493)) (node (lf 1564735) (lf 9371927868729675431980) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 9372026978707803340900) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 999917870841004052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11342651529) (lf 3293511) (lf 747687705076613156) (lf 11342651529)) (node (lf 2751782949) (lf 8043591149838238384156) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8634112153373526245428) (lf 1663051) (lf 1663051)) (node (lf 130857387704518) (lf 1130494776672829472) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 103915460010125) (lf 8412535045109425029160) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974417) (lf 9150566947541339553850) (lf 1974417) (lf 1974417)) (node (lf 140203907735727) (lf 1130534361507938372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 32437673631771) (lf 1080992560946429959) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309015) (lf 8043591158634331406380) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882073) (lf 9150666041026793046100) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 7010483400919983849484) (lf 2105589) (lf 2105589))) (node (node (lf 2617548835) (lf 7822257240352062128152) (lf 2617548835) (lf 2617548835)) (node (lf 516129) (lf 9371999926323713490988) (lf 516129) (lf 516129)) (node (lf 123710025195735) (lf 1130494775062216712) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277077) (lf 7453250300183650320406) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 7453223280784909303834) (lf 1335429)) (node (lf 99517145063587) (lf 8412679151501408124952) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412128323) (lf 8633913994989921583156) (lf 46734412128323) (lf 46734412128323)) (node (lf 193520556769312) (lf 1130512367516958732) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 918820095555379332) (lf 3244383) (lf 909818391173873702) (lf 918820095555379332)) (node (lf 96768366002340) (lf 8265096193911231774748) (lf 96768366002340) (lf 96768366002340)) (node (lf 1053962173263995074) (lf 8633995060882726027318) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7449960491) (lf 1130496976098770982) (lf 7449960491) (lf 7449960491))) (node (node (lf 84023517438318590189256710) (lf 981879282806915079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 8265096200508301541416) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8486457149184428113996) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 6124949611188743929864) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143888236565) (lf 7822176175558769311768) (lf 18143888236565) (lf 18143888236565)) (node (lf 991285) (lf 9150422824656682041388) (lf 991285) (lf 991285)) (node (lf 136903762026649) (lf 8634103167064992415834) (lf 136903762026649) (lf 136903762026649)) (node (lf 1153061709118423230) (lf 972859988789870612) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 909811794104107034) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 8855464059666025971736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 8634031088580233429044) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 138004682096660) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 3342697) (lf 7969849220534656024624) (lf 1433745)) (node (lf 102815948431523) (lf 7527046293573482151976) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 8412724203990356328502) (lf 7449731147) (lf 7449731147)) (node (lf 925773) (lf 1130514568553513002) (lf 925773) (lf 925773))) (node (node (lf 1677910037) (lf 1035927978913873974) (lf 1677910037) (lf 1677910037)) (node (lf 97318524526761) (lf 8855419032465845207080) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775720983) (lf 9371972922318135263308) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 6125057697579801018376) (lf 2007269) (lf 2007269))) (node (node (lf 2214846491) (lf 8633850929201975492632) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844155546) (lf 9150539918246993887276) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9224371956933029609626) (lf 8855473106447699329120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260675) (lf 909823886718533652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3350935) (lf 8781505950983259668512) (lf 1630343)) (node (lf 127005338443943) (lf 8855193845887406506012) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489704943750) (lf 9150566944242804670516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134155788124324) (lf 1130494776270176282) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187981) (lf 3424633) (lf 8191327250706466537534) (lf 1187981)) (node (lf 3020251149) (lf 8412526037910170271784) (lf 3020251149) (lf 3020251149)) (node (lf 16174932173) (lf 8043699252721969889338) (lf 16174932173) (lf 16174932173)) (node (lf 110620845065368920025317422) (lf 1130512370872401982) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972893705) (lf 1053962168632688730) (lf 5972893705) (lf 5972893705)) (node (lf 1482805) (lf 9371981909726180720680) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 8412724220483030745172) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140754200461528) (lf 8191264170624869285896) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 2214797329) (lf 9371756720948718764056) (lf 2214797329) (lf 2214797329)) (node (lf 69823216705591) (lf 9150593961442522431532) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 9371999958209550696550) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149)))) (node (node (node (lf 352267) (lf 3260747) (lf 7969903257133114802212) (lf 352267)) (node (lf 2751782921) (lf 8855247889082935050268) (lf 2751782921) (lf 2751782921)) (node (lf 58829979623499) (lf 9150639001836842729524) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071983720075411622) (lf 1130512368859136032) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29139004465171) (lf 954846692946640920) (lf 29139004465171) (lf 29139004465171)) (node (lf 846771849111306380) (lf 9150404808059149271080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839167571) (lf 9371954898024021098554) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485263) (lf 138001997692998) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 32437673615379) (lf 6198808653873847435288) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015642742935) (lf 8633886968994110799916) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 9371927891819419615318) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007229) (lf 7453232280287582666764) (lf 2007229) (lf 2007229))) (node (node (lf 6644097059) (lf 9150422813661565763608) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 6863008549512073887796) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 1130512367248523272) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 7453250302382673575962) (lf 1597575)) (node (lf 125906229436579) (lf 8265123213309972791320) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295802051) (lf 7896125296833490157620) (lf 14295802051) (lf 14295802051)) (node (lf 15101304993) (lf 1130534357749841932) (lf 15101304993) (lf 15101304993))) (node (node (lf 139275) (lf 3375457) (lf 8781650069469870669862) (lf 139275)) (node (lf 96768365985928) (lf 9371954881531346681884) (lf 96768365985928) (lf 96768365985928)) (node (lf 42336231399437) (lf 8412670160794827784246) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 1130512369261789222) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100615582834835) (lf 1144008872412823596) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 8855392010868080934952) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 8412679180088710447180) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974931) (lf 855758700151996424) (lf 974931) (lf 974931))) (node (node (lf 1279039888305635348) (lf 8486258962213521129496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 991273) (lf 8043699245025388494892) (lf 991273) (lf 991273)) (node (lf 16711884953) (lf 8855473103149164445786) (lf 16711884953) (lf 16711884953)) (node (lf 17249067249) (lf 972862187813158932) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 7453223284083444187168) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 9150620972045170425880) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151012419) (lf 8043744285419708792884) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442819) (lf 1130494776001740822) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 3309935) (lf 7969903263730184568880) (lf 1695919)) (node (lf 129205167055019) (lf 8412490009113151242280) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695947) (lf 9150611981338590085174) (lf 1695947) (lf 1695947)) (node (lf 630829) (lf 1130534359763107882) (lf 630829) (lf 630829))) (node (node (lf 48930482233367) (lf 1035930177937129530) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 8486511172588747358248) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 8855491109851092566092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 6715425574329711493144) (lf 2080595991) (lf 2080595991)) (node (lf 1126003273486385306) (lf 9150548925446248644652) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853205) (lf 9372063005305799114848) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 972885277557686292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3457347) (lf 7969885240535582031904) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777863) (lf 8855446060660679245876) (lf 1777863) (lf 1777863)) (node (lf 65427989127207) (lf 1130511268944838682) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879587985) (lf 3219847) (lf 8781650087062056714310) (lf 11879587985)) (node (lf 103915728511147) (lf 9150395800859894513704) (lf 103915728511147) (lf 103915728511147)) (node (lf 1843405) (lf 8412670162993851039802) (lf 1843405) (lf 1843405)) (node (lf 132507192090855) (lf 1130525565012131902) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 119307817394313) (lf 1035951068658057312) (lf 119307817394313) (lf 119307817394313)) (node (lf 1387137825643986964) (lf 9150666016837537234984) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999917878962077846) (lf 8486529211176512684116) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140754200461528) (lf 855760899175251980) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 123705863938201) (lf 8043600154838469885976) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551866543) (lf 8855464070661142249516) (lf 140200551866543) (lf 140200551866543)) (node (lf 52232909938767) (lf 9372026982006338224234) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 7453205264187376533526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217805837) (lf 3490133) (lf 8191327236412815376420) (lf 42334217805837)) (node (lf 26940786647049) (lf 8043600157037493141532) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 9372062981116543303732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 1130525562998865952) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46731190542357) (lf 1116976279532273688) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 8486340035802906968104) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 9150611983537613340730) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017742) (lf 134703731245130) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590957989897477251082) (lf 7822122132363240767512) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12282282134) (lf 7527091331768779194412) (lf 12282282134) (lf 12282282134)) (node (lf 119311441764505) (lf 9150593984532266614870) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975227999) (lf 7453340366678639755276) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11476983971) (lf 9150503878454858579992) (lf 11476983971) (lf 11476983971)) (node (lf 97322144410151951708749891) (lf 8043600170231632674868) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699579599) (lf 1130525561388253192) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162395) (lf 7453367393773962166294) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 8191327228716233981974) (lf 548869)) (node (lf 55528088969251) (lf 8486457120597125791768) (lf 55528088969251) (lf 55528088969251)) (node (lf 13624729795) (lf 8855256909476329340980) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 1130488178260787212) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 81000834017453136196747268) (lf 3359067) (lf 7969849215037097885734) (lf 81000834017453136196747268)) (node (lf 57727649128457) (lf 8043618171436002656284) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206375243971) (lf 8486340043499488362550) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738601) (lf 1130500274499485732) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83417800140907063963435012) (lf 819747500218302504) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 8043699242826365239336) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 8855491099955487916090) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 138003205652568) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120409073868947) (lf 8855139800492854706200) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120623157) (lf 8855256905078282829868) (lf 8120623157) (lf 8120623157)) (node (lf 14564384921) (lf 9150611998930776129622) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884026638398) (lf 8191264172823892541452) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1089541) (lf 3309863) (lf 7453340374375221149722) (lf 1089541)) (node (lf 125906229469349) (lf 8412724187497681911832) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295867589) (lf 8855355988668131672116) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 138000118136852) (lf 6913040483) (lf 6913040483))) (node (node (lf 253963) (lf 3539297) (lf 7453376411968333201450) (lf 253963)) (node (lf 58827831861283) (lf 8634112140179386712092) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758931085) (lf 9150548930943806783542) (lf 13758931085) (lf 13758931085)) (node (lf 1126030764498567338) (lf 137999850209318) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 963853893275631750) (lf 1116991671687872519) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3288703017) (lf 8634040089182418419752) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406084) (lf 8412724216084984234060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 7453160220494521352200) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682637) (lf 6641602569237720039448) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576050203) (lf 8855355984270085161004) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 9150666044325327929434) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1157564758855909600) (lf 1071944679626637332) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 73735) (lf 3359035) (lf 7969759139746015428640) (lf 73735)) (node (lf 88859811084653856798556166) (lf 9372062965723380514840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 8855401024664405458996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 1103492969447112726) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3424627) (lf 8781623053369664536624) (lf 3288473613)) (node (lf 1053944579064422562) (lf 6715425583125804515368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972619) (lf 9371981917422762115126) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 1130514568956166192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214797333) (lf 1008923973335646294) (lf 2214797333) (lf 2214797333)) (node (lf 8855234388183685070992) (lf 8634103139577201721384) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881991) (lf 9372062994310682837068) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7969786148149640167432) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858207) (lf 8043591147639215128600) (lf 6375858207) (lf 6375858207)) (node (lf 12685058221) (lf 8634058105779951190060) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 9150639028225121796196) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 999910174259494932) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001391241) (lf 3211591) (lf 8191327234213792120864) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 6862999529118679597084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237449) (lf 8855464075059188760628) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 1130525562596212762) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812111379) (lf 3441023) (lf 8781650096957661364312) (lf 1812111379)) (node (lf 103915728511141) (lf 7896026211044618059816) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174915729) (lf 8412697184591615311930) (lf 16174915729) (lf 16174915729)) (node (lf 132507192058063) (lf 1130525565414785092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972865490711134344) (lf 1117018059967332363) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 8855473099850629562452) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105595) (lf 7010456379322219577356) (lf 2105595) (lf 2105595))) (node (node (lf 123156108116112) (lf 8855256894083166552088) (lf 123156108116112) (lf 123156108116112)) (node (lf 139650796011694) (lf 9371981911925203976236) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424664121374) (lf 1130485978969063432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3522845) (lf 7453205266386399789082) (lf 548899)) (node (lf 88255274378863047984037892) (lf 9371900836136794882072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 8043618184630142189620) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 1130496974353940492) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479093893) (lf 3539291) (lf 8191246172719034187814) (lf 112710479093893)) (node (lf 97318121824393) (lf 8633995046589074866204) (lf 97318121824393) (lf 97318121824393)) (node (lf 981897982156300482) (lf 9371783759039157452854) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13282196226605860044840) (lf 1130522264732368932) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1237015) (lf 1116985075625295912) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 8855355982071061905448) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 9372026955618059157562) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 1130534363252768862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 981886983818403986) (lf 6641584554839210524696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120623129) (lf 8412553061706957799468) (lf 8120623129) (lf 8120623129)) (node (lf 123709622493337) (lf 9372062999808240975958) (lf 123709622493337) (lf 123709622493337)) (node (lf 140203773386943) (lf 720658405899026452) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 7969885237237047148570) (lf 4630585349)) (node (lf 125905692565637) (lf 9371954879332323426328) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 8043735278220454035508) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 134703730999316) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 3178857) (lf 8781559999676346351658) (lf 647215)) (node (lf 90068884532267569981440010) (lf 9372026939125384740892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8855419040162426601526) (lf 1695823) (lf 1695823)) (node (lf 876621) (lf 1130511270018580522) (lf 876621) (lf 876621))) (node (node (lf 1253401) (lf 963870384875814966) (lf 1253401) (lf 1253401)) (node (lf 7583703081) (lf 8412697174696010661928) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716100) (lf 8634103159368411021388) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1859795) (lf 7453178234893030866952) (lf 1859795) (lf 1859795))) (node (node (lf 8117414157133615939724) (lf 8043555118842196099096) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1414164371814563866) (lf 8412670155297269645356) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 8634103170363527299168) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 972868784883023892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 3522875) (lf 7453340377673756033056) (lf 1122439)) (node (lf 100616656707747) (lf 8412471988117571960860) (lf 100616656707747) (lf 100616656707747)) (node (lf 15503843527) (lf 8412697181293080428596) (lf 15503843527) (lf 15503843527)) (node (lf 134155788370116) (lf 1130534358420930582) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 9731940489) (lf 3252619) (lf 8191264200311683235902) (lf 9731940489)) (node (lf 3288703019) (lf 7896017203845363302440) (lf 3288703019) (lf 3288703019)) (node (lf 16040845519) (lf 9150666024534118629430) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833871) (lf 138000521297968) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214797321) (lf 1117010364392734806) (lf 2214797321) (lf 2214797321)) (node (lf 3959857203) (lf 8634112146776456478760) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 8855401042256591503444) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147497) (lf 7453376393276635529224) (lf 8121147497) (lf 8121147497))) (node (node (lf 2214830105) (lf 8633886957998994522136) (lf 2214830105) (lf 2214830105)) (node (lf 4228341815) (lf 8412724198492798189612) (lf 4228341815) (lf 4228341815)) (node (lf 8265136760400524181660) (lf 9372063007504822370404) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293449) (lf 1071975465952673812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 6198790635083801870468) (lf 3342663) (lf 7453250307880231714852) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 8264952078723155656732) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 8855473082258443518004) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857387704486) (lf 1130496975696117792) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14161240211) (lf 702645113813434392) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580123812) (lf 8486322021404397453352) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16175079569) (lf 9371927876426256826426) (lf 16175079569) (lf 16175079569)) (node (lf 140203773485287) (lf 1130514570432561222) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 32437539397651) (lf 1117021359509012586) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691307031) (lf 8264952087519248678956) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 9372026969911710318676) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 7453205258689818394636) (lf 2105565) (lf 2105565))) (node (node (lf 2885984291) (lf 8043618169236979400728) (lf 2885984291) (lf 2885984291)) (node (lf 4228259873) (lf 9150666019036560490540) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195727) (lf 1130496974085505032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293461) (lf 7969759134248457289750) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7969732114849716273178) (lf 1597573)) (node (lf 125905424130211) (lf 8855401009271242670104) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042021443) (lf 8855274923874838855732) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321433) (lf 1130514566540247052) (lf 15101321433) (lf 15101321433))) (node (node (lf 918828891648401540) (lf 3277151) (lf 8781559997477323096102) (lf 918828891648401540)) (node (lf 792726454291169416) (lf 8855392004271011168284) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398212802) (lf 8855355989767643299894) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 1130500274633703462) (lf 7181262891) (lf 7181262891))) (node (node (lf 84023517546404981246148614) (lf 1008900883591462956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11745452199) (lf 8412670153098246389800) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 8634031101774372962380) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194289) (lf 7453115184498247565320) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143888236557) (lf 7895963151853741735960) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 9371783753541599313964) (lf 8120606761) (lf 8120606761)) (node (lf 16711950553) (lf 8855464095949909688410) (lf 16711950553) (lf 16711950553)) (node (lf 9445881521099197104318) (lf 999881586956746772) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630683653) (lf 3178801) (lf 8781559990880253329434) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 9150611964845915668504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 8855392017465150701620) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 1130488178931875862) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695889) (lf 3162479) (lf 8191210149419573297200) (lf 1695889)) (node (lf 129204227498147) (lf 7895981175048344272936) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 925741) (lf 1130522265135022122) (lf 925741) (lf 925741))) (node (node (lf 48929945346069) (lf 1116992772206690358) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849709) (lf 9150566937645734903848) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 8634112166567665778764) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 7453223270889304653832) (lf 2007253) (lf 2007253))) (node (node (lf 2214846487) (lf 8855211858086892765208) (lf 2214846487) (lf 2214846487)) (node (lf 1126004373065261226) (lf 8043744281021662281772) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9224362949183415074970) (lf 9150639026026098540640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3285391) (lf 972874282441244692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3408193) (lf 7453367399271520305184) (lf 1122313)) (node (lf 127005875314855) (lf 9150341751067296202780) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630405) (lf 9371927873127721943092) (lf 1630405) (lf 1630405)) (node (lf 1892455) (lf 1130496975293464602) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 3449251) (lf 7969903275824812474438) (lf 10805715081)) (node (lf 26941055082509) (lf 8486313014205142695976) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843407) (lf 8486421110491804434490) (lf 1843407) (lf 1843407)) (node (lf 110621361578709332567638062) (lf 1103492972131467326) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520954929289) (lf 1117012563415990362) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187621) (lf 8855491090059883266088) (lf 3557187621) (lf 3557187621)) (node (lf 8191327264458147414166) (lf 8486511196778003169364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17181909236) (lf 909801898499457032) (lf 17181909236) (lf 17181909236))) (node (node (lf 6509830169) (lf 7527091320773662916632) (lf 6509830169) (lf 6509830169)) (node (lf 96114251522628260181950494) (lf 9371954890327439704108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 9150666050922397696102) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7969687076654419230742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 614411) (lf 3375445) (lf 8191264186018032074788) (lf 614411)) (node (lf 7046766631) (lf 9150395794262824747036) (lf 7046766631) (lf 7046766631)) (node (lf 58829979639883) (lf 9371999930721760002100) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 1103492970118201376) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46731190509587) (lf 963853892201398296) (lf 46731190509587) (lf 46731190509587)) (node (lf 846773498580074636) (lf 9371765736944066543656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107603027) (lf 8486529196882861523002) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 1130534361642156102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 50031738740763) (lf 6346382606463792283672) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 8855247897879028072492) (lf 104465886920854) (lf 104465886920854)) (node (lf 123709622509781) (lf 8412724221582542372950) (lf 123709622509781) (lf 123709622509781)) (node (lf 1810621) (lf 7453250294686092181516) (lf 1810621) (lf 1810621))) (node (node (lf 11208532131) (lf 9371783742546483036184) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 7527091336166825705524) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1103492968507588616) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277079) (lf 7453340372176197894166) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335443) (lf 3162407) (lf 7969759136447480545306) (lf 1335443)) (node (lf 99517413531813) (lf 8412697165899917639704) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369543875) (lf 8265060178308352278580) (lf 15369543875) (lf 15369543875)) (node (lf 15101272225) (lf 137998775795732) (lf 15101272225) (lf 15101272225))) (node (node (lf 139271) (lf 3408225) (lf 7453277332776530870314) (lf 139271)) (node (lf 1400875) (lf 8486529180390187106332) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 8634031089679745056822) (lf 5167996941) (lf 5167996941)) (node (lf 131407411765419) (lf 1103492970520854566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118207768879251) (lf 819754097288069172) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 9150539916047970631720) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 8634040108973627719756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974899) (lf 909801896485748744) (lf 974899) (lf 974899))) (node (node (lf 1279039888305635340) (lf 8633832914803465977880) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 991257) (lf 8265060173910305767468) (lf 991257) (lf 991257)) (node (lf 9150593986187843240088) (lf 9371981937213971415130) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249067233) (lf 855771894291628052) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 7969732118148251156512) (lf 13221568645)) (node (lf 1368103) (lf 8855491081263790243864) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 8265105214304626065460) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442787) (lf 1130496975025029142) (lf 15772442787) (lf 15772442787))) (node (node (lf 113261375783046) (lf 3342703) (lf 8191264192615101841456) (lf 113261375783046)) (node (lf 837765199746654370) (lf 8633850937998068514856) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1695943) (lf 9371972910223507357750) (lf 1695943) (lf 1695943)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 1053944576446644282) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833297) (lf 8634085125178692206632) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 9150639015030982262860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 6862999526919656341528) (lf 4228112411) (lf 4228112411)) (node (lf 1126004372998013082) (lf 9371909854331165917228) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 8855473108646722584676) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 909835981346619412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061023700435124228) (lf 3178821) (lf 7969903254934091546656) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 8855211860285916020764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630345) (lf 9150593965840568942644) (lf 1630345) (lf 1630345)) (node (lf 57731273252903) (lf 1130512368456482842) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1319057) (lf 3416479) (lf 8191327257303536304202) (lf 1319057)) (node (lf 97318390292621) (lf 9371756729744811786280) (lf 97318390292621) (lf 97318390292621)) (node (lf 1974477) (lf 9150539925943575281722) (lf 1974477) (lf 1974477)) (node (lf 140203907735787) (lf 138001460822078) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87971199107208) (lf 1117015861950873696) (lf 87971199107208) (lf 87971199107208)) (node (lf 134153036538020) (lf 9372026945722454507560) (lf 134153036538020) (lf 134153036538020)) (node (lf 999917328870719638) (lf 8634103163766457532500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 909804095509004300) (lf 2089211) (lf 2089211))) (node (node (lf 123705863938193) (lf 8264961083723387158552) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833775) (lf 9150611975841031946284) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 9372063010803357253738) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 7969714098252183502870) (lf 3244303) (lf 3244303)))) (node (node (node (lf 80999653353768227677749252) (lf 3539285) (lf 7453250308979743342630) (lf 80999653353768227677749252)) (node (lf 2751766537) (lf 8412535038512355262492) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385855918090) (lf 7527109351664846848054) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454243881) (lf 137999447556128) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46732801155093) (lf 1143997877296545816) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 8633913988392851816488) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 9371972912422530613306) (lf 6107586627) (lf 6107586627)) (node (lf 9372026984762366017710) (lf 138002266128458) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590957989897410068490) (lf 7895909108658213191704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465886920854) (lf 8043600165833586163756) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101272279) (lf 9371954913417183887446) (lf 15101272279) (lf 15101272279)) (node (lf 69826438225983) (lf 7969849200743446724620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235080355) (lf 7896161310237346398232) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 8264961099116549947444) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973774) (lf 137997836943368) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 7453376400973216923670) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286731) (lf 3391773) (lf 6125039693076896153626) (lf 286731)) (node (lf 55528894308389) (lf 8634031073187070640152) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 9150404814656219037748) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 1130491476795719692) (lf 1843297) (lf 1843297))) (node (node (lf 95118293082253) (lf 3391835) (lf 7453367402570055188518) (lf 95118293082253)) (node (lf 7046766601) (lf 8633913981795782049820) (lf 7046766601) (lf 7046766601)) (node (lf 129207314784459) (lf 8633913996089433210934) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 1130507971080994852) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980732527781374738436) (lf 1008898684568207400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 8412634124301227360296) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 9150639005135377612858) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 1103512765085892696) (lf 1974385) (lf 1974385))) (node (node (lf 102265051635858) (lf 9150287705672744402968) (lf 102265051635858) (lf 102265051635858)) (node (lf 450601) (lf 9150404810258172526636) (lf 450601) (lf 450601)) (node (lf 136903762043033) (lf 9150621006130030886998) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358887647) (lf 909804097522712588) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3326247) (lf 7969849208440028119066) (lf 872488965)) (node (lf 125905424130181) (lf 8486511163792654336024) (lf 125905424130181) (lf 125905424130181)) (node (lf 15369609413) (lf 9150503893848021368884) (lf 15369609413) (lf 15369609413)) (node (lf 7181492323) (lf 138000520839188) (lf 7181492323) (lf 7181492323))) (node (node (lf 253959) (lf 3391845) (lf 7969903260431649685546) (lf 253959)) (node (lf 90067113590792198824411146) (lf 9150620974244193681436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738445) (lf 8412697182392592056374) (lf 14832738445) (lf 14832738445)) (node (lf 1126029114627145898) (lf 1130534359494672422) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 7896026202252887867526) (lf 1116991672695062580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3288702993) (lf 8855401018067335692328) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 8634085144969901506636) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 846764701413228684) (lf 7527046284777389129752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 32439015923739) (lf 9150503889449974857772) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 9372026973210245202010) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162371) (lf 909817289648668692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3391803) (lf 7453277327278972731424) (lf 188423)) (node (lf 88859811120682653817520134) (lf 6346436651858344083484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036163) (lf 9150548929844295155764) (lf 14430036163) (lf 14430036163)) (node (lf 6778560549) (lf 1130514567211335702) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731785) (lf 3473779) (lf 7453367415764194721854) (lf 2214731785)) (node (lf 1417261) (lf 6862999535715749363752) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8855491097756464660534) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 1103500667773452336) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1677893641) (lf 1035945571099918422) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026328720) (lf 8855464068462118993960) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 8265105231896812109908) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 792708308187611144) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 8264952076524132401176) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 8855419034664868462636) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9371999957110039068772) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 111057654333460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268844169) (lf 3227975) (lf 8781623044573571514400) (lf 10268844169)) (node (lf 1384489) (lf 7527082315773431414812) (lf 1384489) (lf 1384489)) (node (lf 1777801) (lf 9150611980239078457396) (lf 1777801) (lf 1777801)) (node (lf 127008828350631) (lf 137999044902938) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 3473791) (lf 1071975465952804952) (lf 1812127763)) (node (lf 97318390243469) (lf 8043600163634562908200) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974497) (lf 8486484160886587736122) (lf 1974497) (lf 1974497)) (node (lf 132507192058031) (lf 134703328591940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118757994471560) (lf 1144040758250029158) (lf 118757994471560) (lf 118757994471560)) (node (lf 3691405351) (lf 7822230229749414133804) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769431) (lf 8855491114249139077204) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056413) (lf 7453178237092054122508) (lf 2056413) (lf 2056413))) (node (node (lf 123156108083344) (lf 9150404799263056248856) (lf 123156108083344) (lf 123156108083344)) (node (lf 1144019321196298414) (lf 8855491092258906521644) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424395685918) (lf 1130488177992351752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195157) (lf 7453232285785140805654) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 7969714100451206758426) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 8043744270026546003992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 8264979113515059462196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818464) (lf 1130500272888872972) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 112711552966797) (lf 3162463) (lf 7969903258232626429990) (lf 112711552966797)) (node (lf 97318121808009) (lf 9150503880653881835548) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576194228418) (lf 8043699250522946633782) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1925227) (lf 1130525563267301412) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 819749699241558060) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 9150503887250951602216) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 9372062984415078187066) (lf 14698569875) (lf 14698569875)) (node (lf 7584161841) (lf 134706147213416) (lf 7584161841) (lf 7584161841))) (node (node (lf 119859250946194) (lf 6715371531134182948888) (lf 119859250946194) (lf 119859250946194)) (node (lf 434217) (lf 8633913990591875072044) (lf 434217) (lf 434217)) (node (lf 16711885013) (lf 9150593986731289870426) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118554334) (lf 855766396733407252) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 7969903251635556663322) (lf 1409392645)) (node (lf 125906229436549) (lf 8486529178191163850776) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 8265096207105371308084) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 138002265882644) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 3228009) (lf 8191327239711350259754) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 6641602578033813061672) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 9150566945342316298294) (lf 5302214727) (lf 5302214727)) (node (lf 876589) (lf 1130512369530224682) (lf 876589) (lf 876589))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 18143619768341) (lf 18143619768341)) (node (lf 7583703057) (lf 8486484150990983086120) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 8855464088253328293964) (lf 1761367) (lf 1761367)) (node (lf 137455329886418) (lf 7453205256490795139080) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 990895282651873420) (lf 8412490000317058220056) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1414162721943142426) (lf 8634031084182186917932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675210) (lf 8855464099248444571744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227907) (lf 909820588183601172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3277119) (lf 7969849211738563002400) (lf 1237127)) (node (lf 127004935774371) (lf 8486258964412544385052) (lf 127004935774371) (lf 127004935774371)) (node (lf 15503909063) (lf 8634058110177997701172) (lf 15503909063) (lf 15503909063)) (node (lf 134155788370084) (lf 1130491477735243802) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 10805715085) (lf 3375481) (lf 909831585313407038) (lf 10805715085)) (node (lf 24741897609229) (lf 8043591156435308150824) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695949) (lf 9372026953419035902006) (lf 1695949) (lf 1695949)) (node (lf 69826438324303) (lf 1130534360165761072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 48930482233353) (lf 1035947770123173978) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959873587) (lf 8855473075661373751336) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032793) (lf 8191246156226359771144) (lf 8121032793) (lf 8121032793))) (node (node (lf 53328528777241) (lf 8855247886883911794712) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341883) (lf 8634085127377715462188) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 8855491124144743727206) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 5903651740395191353366) (lf 3326217) (lf 3326217)))) (node (node (node (lf 106507) (lf 3195211) (lf 7453277329477995986980) (lf 106507)) (node (lf 3288670247) (lf 8412526031313100505116) (lf 3288670247) (lf 3288670247)) (node (lf 58829174317131) (lf 9150620987438333214772) (lf 58829174317131) (lf 58829174317131)) (node (lf 127008761233574) (lf 1130500274231050272) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 115459056910483) (lf 810731504870522904) (lf 115459056910483) (lf 115459056910483)) (node (lf 792728653582860428) (lf 8633895973994342301736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 8634085135074296856634) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 131407411994831) (lf 1130522267014070342) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029725442067) (lf 1144042957273284714) (lf 50029725442067) (lf 50029725442067)) (node (lf 7986405415) (lf 8412526040109193527340) (lf 7986405415) (lf 7986405415)) (node (lf 53332287332377) (lf 8634058128869695373398) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105533) (lf 7969714092754625363980) (lf 2105533) (lf 2105533))) (node (node (lf 2886000675) (lf 8412553050711841521688) (lf 2886000675) (lf 2886000675)) (node (lf 401441) (lf 9372026947921477763116) (lf 401441) (lf 401441)) (node (lf 140202833862875) (lf 1130500272620437512) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 7453277321781414592534) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 7453232287984164061210) (lf 1204359)) (node (lf 99517413499043) (lf 9150548914451132366872) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 9150422829054728552500) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 1130525561656688652) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 918828892453732493) (lf 3318163) (lf 8191327237512327004198) (lf 918828892453732493)) (node (lf 92919873962120) (lf 9150539909450900865052) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 9150503894947532996662) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 1130507971215212582) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546408279848181766) (lf 1026915282100977708) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819226795) (lf 8486457129393218813992) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 8855392030659290234956) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952497) (lf 675614712372822024) (lf 17248952497) (lf 17248952497))) (node (node (lf 15944730714125) (lf 8264898033328603856920) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120606745) (lf 7822338316140471222316) (lf 8120606745) (lf 8120606745)) (node (lf 15101272217) (lf 9150612001129799385178) (lf 15101272217) (lf 15101272217)) (node (lf 1148555359906676926) (lf 855768595756695572) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3211569) (lf 8191327230915257237530) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 9371972893730832941080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 9150539922645040398388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 1130491477466808342) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 3244399) (lf 7453367408067613327408) (lf 1433735)) (node (lf 129205167038635) (lf 8043555127638289121320) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 8634103147273783115830) (lf 7449731143) (lf 7449731143)) (node (lf 827469) (lf 1130525563669954602) (lf 827469) (lf 827469))) (node (node (lf 18143619768329) (lf 1144014369970962486) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 9371927866530652176424) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 8855473095452583051340) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 738665112659066888) (lf 2007221) (lf 2007221))) (node (node (lf 4228128799) (lf 9150359763266782461976) (lf 4228128799) (lf 4228128799)) (node (lf 1126004373065261210) (lf 8412679162496524402732) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 909831583300042772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 7969876233336327274528) (lf 22541666230281)) (node (lf 100617059360931) (lf 6641602571436743295004) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564253893) (lf 8412724202890844700724) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616135) (lf 1130500273828397082) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456905) (lf 3506553) (lf 8191327255104513048646) (lf 11879456905)) (node (lf 3288703013) (lf 8633886966795087544360) (lf 3288703013) (lf 3288703013)) (node (lf 1974479) (lf 8633995063081749282874) (lf 1974479) (lf 1974479)) (node (lf 110621361578709332299202606) (lf 1130514569895690302) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 119307817394327) (lf 1144034161180262490) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187605) (lf 9150638995239772962856) (lf 3557187605) (lf 3557187605)) (node (lf 999917878962176150) (lf 8855446078252865290324) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140754200461528) (lf 8781559980984648679432) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 87046200935750735069642768) (lf 7822239225953552613400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 8486529189186280128556) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701911) (lf 9372063008604333998182) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8191048005539336503318) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155085) (lf 3391829) (lf 909817291662245924) (lf 1155085)) (node (lf 57727112241161) (lf 9371756723147742019612) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979607107) (lf 9150666023434607001652) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755045) (lf 1130514567882424352) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122323) (lf 981868290710913048) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 8043618178033072422952) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 8634103149472806371386) (lf 5704933443) (lf 5704933443)) (node (lf 140203773452495) (lf 1130522267282505802) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 85231410240267290920763402) (lf 6641530511643681980440) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12752183462) (lf 9150395803058917769260) (lf 12752183462) (lf 12752183462)) (node (lf 14564384981) (lf 8486511197877514797142) (lf 14564384981) (lf 14564384981)) (node (lf 1153058959936684220) (lf 7453277316283856453644) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 11476967587) (lf 7822338305145354944536) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 7822239241346715402292) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 1130514566271811592) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293463) (lf 7969849206241004863510) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597587) (lf 3211559) (lf 7453277323980437848090) (lf 1597587)) (node (lf 95119098552453) (lf 8634058094784834912280) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289283) (lf 8412634130898297126964) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 137999044263956) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 253969) (lf 3440993) (lf 7453340383171314171946) (lf 253969)) (node (lf 32438747504683) (lf 8634103132980131954716) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980293) (lf 9150539923744552026166) (lf 13758980293) (lf 13758980293)) (node (lf 129207851638955) (lf 1130514568285077542) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118209782161559) (lf 954862086109429812) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 8265105207707556298792) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 9150548943038434689100) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 679987) (lf 972852292208459784) (lf 679987) (lf 679987))) (node (node (lf 1279038238836817932) (lf 8855193843688383250456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8120508441) (lf 8412634126500250615852) (lf 8120508441) (lf 8120508441)) (node (lf 1794139) (lf 8855491117547673960538) (lf 1794139) (lf 1794139)) (node (lf 17249018097) (lf 909815090625380372) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 7453232291282698944544) (lf 11074117765)) (node (lf 56628540153895) (lf 9150638986443679940632) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512300269574) (lf 8412679166894570913844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8634112179769926238370) (lf 1130500273559961622) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 3482023) (lf 909823888732012592) (lf 1187857)) (node (lf 1053937981860438178) (lf 8855211866882985787432) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1827023) (lf 8634112154473037873206) (lf 1827023) (lf 1827023)) (node (lf 62129856929895) (lf 1103489672657010736) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48929945346057) (lf 1116994971229945914) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030800529) (lf 8855446054063609479208) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215052822) (lf 9371999943915899535436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 747672311913824264) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375596059) (lf 7527082313574408159256) (lf 6375596059) (lf 6375596059)) (node (lf 12685107381) (lf 8265123224305089069100) (lf 12685107381) (lf 12685107381)) (node (lf 14832853149) (lf 9150621013826612281444) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 972886377069330452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 8191264183819008819232) (lf 9740061028098481635332)) (node (lf 8486285992611741450374) (lf 9150359765465805717532) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564253833) (lf 9371954894725486215220) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 1103492969715548186) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1450129) (lf 3359103) (lf 972888577166475338) (lf 1450129)) (node (lf 103915460059301) (lf 6863008542915004121128) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679505) (lf 8043744288718243676218) (lf 1679505) (lf 1679505)) (node (lf 132507192090831) (lf 1130534361105285182) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 972865490711134344) (lf 1144037459715145824) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16376103093) (lf 9372062974519473537064) (lf 16376103093) (lf 16376103093)) (node (lf 1777753) (lf 8855464092651374805076) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 972854491231715340) (lf 2056427) (lf 2056427))) (node (node (lf 88521156264080) (lf 8412535036313332006936) (lf 88521156264080) (lf 88521156264080)) (node (lf 105015844192430) (lf 9371972904725949218860) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825364451407) (lf 9372063014101892137072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 8191075027137100775446) (lf 3260687) (lf 3260687)))) (node (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 7046766629) (lf 9150404801462079504412) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385788735498) (lf 7822257256844736544822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 1130534359092019232) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46731190509573) (lf 810733703893778460) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449485359) (lf 8855274917277769089064) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8634112156672061128762) (lf 14430150867) (lf 14430150867)) (node (lf 8855513644349823500462) (lf 1130534361910591562) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 102814874558611) (lf 8043483061248158040088) (lf 102814874558611) (lf 102814874558611)) (node (lf 450613) (lf 8412535047308448284716) (lf 450613) (lf 450613)) (node (lf 136904298930391) (lf 8486529212276024311894) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640414) (lf 7453367388276404027404) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15235113123) (lf 8043735262827291246616) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8412535051706494795828) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 1130534357481406472) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244315) (lf 7969903249436533407766) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p40124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c0c881a10022007407080e91c66386c726802f00fa1f443ea87a90f621e9c3f487b504ce08d47488207040a0414085800f026a04c420a8f091bfe119477547b58ec61d743da83e2a3531d8c3b081b3036a46a28d7c0a9014e46b60f782428f6b02a405380a50ec61d843ae80bb06360c5c8d58ea71d763c340f786050c0214bc1f083650486207c41187ad0f6a20ac3fa82a7235a39a40c780e101d2393471981b5022a39fc09a86171e1146b63b287610e4606ec0ba8e4d0a8e047c3ab89ad073a2f228d5c7630ec2070c0df91a99c9a39a48d3c0e9031d46960578835234723643ec51a18ec21d7c25a84b1233f3bd48978efea33b1d8c3ae80b707cd2ade3b0875d0e562b0c55b898b0bba175455a8ab90b02155a8cdc7630eba466605983e6a32f07d412e51958eca1c8c3aa519380a20c6c0fa825ea32302cc1f1518f8e721e0487dd0fb0ea1162e2c587290e4611843264bdf8e52463a2c5c58b17bd463e12a866ca31b00540108230a3031efc7344bdf8eca1d843af87290e4619343a98427083a2fa45e48ba7092611cc77f47c38ece1cac39184290a491efe3b18761031d15062a0918117b9162e784874f1e2115062a0876117821d745ef83cb231a3c343c288df11ca1f0c3df88751102463c2af857f0b32162c30b8bb7135e2eb473f874109f214ec097851aa31f1d943918756a31b1d845e0875d17be1d9439185dd176e462e2bf87568a831d845e0875d17be2f342ea8f0d0a8202ec30051898ec61d741f051878ec646163ae9183863e0f8a8c0c7690e460e4c1af8b6e8f231e6c37187908f7b1cd421285c70a4915062a087bd07bd45ee39a85790ead07f60fe872e8f831f0446b487f839e18323dec7bd17ba45ec43f517f87561c7c2d2517d823e0dea8bdc39b073a2aec4d7917980d6047c8bbc58502c545d60b8819a922f1ce43c1483d91ba20f243fc87f0a82457c1ee87bd122e2f728b0c3c7218b1cdc1af49178a82457c3c68bb70e7a2f342b3891722c2227c3df88d30ea243145ed84bf22db13ac05e50c58e0e1c24359870f218a2e7c26f8346a2c32edc8b68bcc90ff1ef45ee8bb7179a159c2e7916110fe1f0c44d860aa2c32edc3de8bdd0b9e45828b6c56722d7173c30551618e7a2f342b3839307360e745b78abb135e1cdc0358591175a13cc29d810d06be05741e3914981ba07923ded16122ae2edc5e685cf0b1e2eb43de81d522d51ef6279855f0c1a22743de88770a3645248b5c59b135d45868ab87310a82457c3c58756a2bf0f8c05d8602a2af160c8b751498e6203ec07e8a5b22ae2dba2a0c3cb179a173c3b1916116fe0f645ef916b0a821f0c46f87830f0a1c6c39c873f17ba2f5c8ba8bad2292157c2c389af03aa45b48af860ca29345845bf83d917be0f2c2e785410f86237c3c1873917ba1cc439f8bd70f0a45248b5876322e22f6c3608bd90c6a1cbc2838601098a1a828b8c73122e145d639884ff0af21cbc31a8bd90d822f6c8b8c79f0ea545b6398851b01f603f452d8b6f07860d7a2a0cbcd22c22dfc1eb916b07b2173c44d916d0c1a071c0e881d514b626bc08f81610a82161c8b88bdd0e6e45ce1c98b6ea2e31d8c39791710c0213242c28558a2e30f0c3b185bf030616d489581ff0d3e0afa8b6cbcd0abe45b45d6856d17ba45be3988758a2db45ac5e6916d03a2075452d915d135d45b644d8bcd0b9e183a8b5d16116fe0f645ef876307962f342e78bb70c0617fc3a084c50f06237c3e1889b22d62eb428085bb0b6a060c52d81d10e6a18342af8526a2d7158430551698c1a13cc44f916790f2146a8b0c38b17ba45841bf8b6ea2c30efc8b051658e861e0a8b1c3c322c31cc41af515f90ee237444e515d8e6a13fc2bd85c90a4d456e39a835ea2b313d428d5157878e0d7a462c8c50e414556404887991aa21e28a9c75d0f2145463988754a29f222c451884a910b2384442514d81b60d028a5c8e110fd0ede3b183b6907f235441f51498d7a173c1e5878d0f0a2f7a8a3c01d003e18fa8a2c1ff06320afa3a4c7490ad2043c29d5143862e0af28a0c315057d44fe305913d91a6235444f513b8e66193289cc7990ea944de0fb912aa26b0edc89581f722670c5c15f42df83ee0b7c15e5131809a035c147806ca2231014888512f8986101424a4d39a25e44c433a86811a7144c66a086771a6d44be6988d2f0cf634aa3adc7a10eb544b6198881d11b220d21ddc76307820eea895c763077544a626485510bf921a6434912791721fd2892c3bf06b9448e05c8022a24307e4397511f81aa05540ef511d899a02f27e0c72d0aad3e567e58f950a6a3f0288dc59f0eba4434887488f91b2223a88cc0b103c916562ca875aa22f1cc43ab51158eba1d7c3b18d08a227036c1a351118986123230dc6210c361dda887cdf70b4237ea2aac4550aa944261ff9108a21b1864885c4bf0c01442624f84bb09191536117821b004515062a6854102c1441e2e58776a20b0c64160510383f60af2453c8dd114d44062e18776a1ff09541bd50fd89aa13a405e50fb919e43e647088dea1ef03b40c450f58e5a19bc335831d04b9355e87a8d570ac635e287ac5670ada3532879c5030a0a008a878d0f10d5e2d541128c70a1e343c45ba8225157d43c6110822b15b143be1a783cd075143b60fd831504c943ae1c5839b15e1) (ReplayFast.packedGroup 6 0x47e474d84671d4a1d5475085530e9e14c46c351f983de09128fbc0a3013a207441287a90f7222b443591f708ce3bbc779874f0e1a1a328fbc44108860fd4298846308ce3b8a8ecc26723a2029c74a91f723b2026c05f91b1241e3aa48fc8298a40b0fe422051f9807207bc1038e570612481440f88250f5a1ee48fc886b1d9612fc8ff80490ec21d742c58ec50c0a47ec2978ec10cbe0fe422252058612012490951f9a3fe20ac43791f90b163b1434b85a1055211f416384970129162e3b0875f0b152ee63b1875d177147d61fc8537088947668fb91d11d2a029c904920f1d5247d48ec9204a3eb07bc184804904ce47d4909c2452423196476651fb8ec21d748fd51f5840e395c8ff830900921d843ae88210f621f748fa80aea41f1d8c3af920d862e0b041708292a417197c22052098ec61d7c03880731cae3aa43df8317240f007416252059c7e47fc184804904ce02bc3ee87b110420db402487630ebe090c8d681e91d52480618b82c4a3b348048ec9203a39e39ba8fbc7630eba47dc1f05201836606d472b82071c7d47ee2a88604a3ef47440538e952382081475481ef0612099c0248365048620843d887dd1c1e01bc8ff91f7015e030c73791fb06f547fe3b0875f096612dc8fecec5225e3b028fdce0f00de1d843ae910d1d9612e405780c11bde081c3b48767035e447a8fcc4b9097612f47628ec10d2e0fe42d0847ea3ef1d843ae837b040e395c8fac1bf03663b2c8f9d10d1cdd47c68978ef0a3df01640008110a3db236c41b51eb897602f28f4c8cd0fe5479e1f78e72a3cb1d9438c51e38fe6478646687dc90771ee441d51df837606fc72551dd800a11028edc07100e639528ecce57037638fa8ebce55037638f28eac8d90fdd474e02c80af2347468c3e2423391722002053c233014e1da43b1875d23720bb48e2c31707c546d625680bc9a730bec02487630eba02bc3ee87b107c220841b2824297bf46b44d6c36507c108ce3b1875d17aa08cc8e280a705ce3b3c4d68dff01920b8475d8ea703de474c5ef82f9236a1d8c3ae918107c23a9c0248365048634e4152c2a5103946060c881de935b471405382e11d763a9c0f791d317be06445df8e69236a0b9c76782f90466077c024812d02aa39348c0836d037626b2119c2331cfd474e8e280a705ce3b3c8e8826f1d4d47463b1875d17a946fe0dd811097bf46241b291c5014e0b9c7678bdf1bfe01141708ebb05f21d8c3ae83e306363a9c13891ad103a1ea48df51cf83422efa8dfc281019201143e28e33235700a40a380589a7301140968059005238ca5efc7630eba0f848e280a705ce3b3c01f82331cfe473c753826f05c23aec0f78049009a0be403991b5058e1d943b0875f0eba1c8c1b2837b040e05541218e6900da207c11087ad1e221d5438c8bdf0ffa20ac15491d1223e023c71984911a72039477f847302f246ac8df51d18ec61d745b151cf809a46d4394831b03ea0a2c05e825f239b11343354233a38a029c1738232a397236440e51c9809a01b28e3c8db0ff9471605391c3a37247063b487630ebe0bc417a831710e546d63b1875d232121ce0fb82c4814f081475d80a7236a46e476782cb1c36033c1028ebb236a46e476780a70596386c1648e91007e02440d08e690322029c1028ebb236a46e476782cb1c360b24748803f012a1d843ae887309423bfc2d091bfa21a3c328dec8d910c521ce76782cb1c3621cc2508efea377236c3ed48739d9e0b2c70d8e3301ca01cc24b87610eba44342528f0d1dd646840df8872a3731d8c3ae91b786220f8a439c3f702f211e440088b910e546d673f83ef233a0c44767519d8ec6462e3ae83e297ab0c6c1f14bbf8ec61d840c54bb5809e01441bd919c94c31ea43e2805893731ec43e48060935b0444121891b8fea22e44114913822201642a0c7ef054b23643e242a391b61f9a053c7630eba0f8c053831b06223a9c1378ece814f029c1028ebb00e61d943b187610ebe1d74391854112262f145c582a505460f841f18365016602ec18d83111d4e3b3c12188210f621f748d883ef1cfe246c5da811f135a079c1ce918b1791246e3ae87611796244c29786051e1a46842eb80af177e0cbc2738bc68a8315043b287630eba1c8c1f083e3016602ec1888ecf23620fbc73f891b177a047c4dc81e7073a462c5f8491b8eba1d8c5ca82071cd205c4530891b0ec21d7c29786051e1a17442d08bd51dfe076c24a801f024946c63b1875d07c60c6c5dcc37b07c1162e25084908a832ee42c585410ec61d741f083e306ca0dcc17b83171d4e3aec02481ef048601cc40f87ad10561aac1544bb9814e1d8c3b0875d1c9a2ee478683e301760c5c3028ebb0a5e46c48c0c0e101ce46025dcce4d014e1d8c3b085dd17721684734818f040a03848d88ebaa3670d64019820aa363011c3b1875d07c20f8c1b282f70636046475387f703de090c8d4c7b910492ee62ee85cf0b1615043b0875f0e563bfc897855d0d562ee28d3c18f003e12545b1c0bb07c51ed61f1836386360dea11dc825015e1ee43f0423387de3b3a103c7630ec2469a102c7630ebe042e18b82c0814f1ed40538e690b16150413387690e46042c1af81358466004c11d410b8ed21d8c3b087231d220d8c1038b6b02ea2d8a053d1a91cfe029c052809f0b1615043b187610316)) (q (ReplayFast.packedGroup 6 0x236441442d585aa48147065251819a01b2927c7610ebe3acc8978eae9a7307bc69c524d862e1d8c3af82c503d234e2925c7610ebe12449178497004e01fa924c049235a092432f8eaea48f233441052459c7a38946f6924382620442920c0c9018a378216ac2d505963a0a91fc8cd0f911eb602482710f5948f63b0875f096612dc91dce9f225e3a6a91cc047015e478c08c52378ec21d7429785370c0a3a8a91ac8e1108948ce30e81e6a4630db465f522f8ec21d7c89784910942384a916c6571b9d48ae26d81e6a45306d40dd8e4ea3db20ac8f68330a40b0b2470451b18ebe1d746658cc70d8a32fa04ec09d23611eb60148058813b1d8c3ae91c501391ea674f865f1dd9027604e91d10f5a1ea49028e9ea44f236c3e951a5a34a0cc2902d1d1014e1d7c3b0912f244147662c58e0a8f53029c8e8809d0f5a1ea48ec8267240a029c779c65f0cb23bca912c36523591ec63b0875f1ca6398432f912f1cb91eb6103809d23a2029c3d68e530cb2399a3d6c0a70f521a5c04e91d10f5a1ec475191fb24433a6c5efc6571d491eb605387a9040e476c8ec82cd0f5926b63ec8829015e05d415647ad83de012434b82ff04ce1d8c3ae82a910561eb440f8bde8f631d943b0875f0eba16846d186c50e32367a3d4c20723b6027405391d905fe099c8e887630ec21d7c3ae8e931caa012432f8eaf225e47ec9108eb31d6e12cc0df85a1015e1f6c3ee87ad0f621ff443788210f5248944d68242a44b0b1c3af87610cbe3abc8978eb30966002400681eb02f211e4741819100f6383490dc0d312d700fc04847a9809212cc17f80af0fb61eb443787d90f5220d469c8331001a1afc23f409d840e029c8ec82ff04ce47443b0875f013a44bc8fd896b24363a4c75b8e551d6612e4911c075244201248fd8eb70ec61d740df80af0fba1ec41f0882106ca0922910c0c908ba37b28cdc2c700ea01243ed87dd0f5a1ec43fe886f104209241228365001200348cd817908f2064424b807b012e383290dc7630ebe0c5c16082c504220a4a4b5c09d23f6081c05391d905fe099c8e8896b240a1a5c90f8e5324363a8a90fc073009207bc8fc82a9103e487646d882aa437029c8e8826723b2027490286970ec21d7c39485a1243319b46cc520580e647ec3af8761225e081c7308e9f1df206fc0f784b91a72032422e8df692d70ca44b551e1a3c220824b5d1fb040e0bfc133920509661a5c36988b70f6220844b58ea3242f01248fc496b84ce1d9438c87610ebe25ac6cf91f90b42394a902c2cb05920b1c03991fb0ebe1d8489782ff1c2a3a7c7458ef9009247e401f84b9103e20843d687b10ffa22dc36982a1240947ee26491faa40b1d7c3b0912f040e398406984bd012247ec0c88ef9037e05dc0728e2ea3ef1b046ce512d9d3e37dc8fc80c922593c060d98195015e01fc774c7d911b21f4273ec04101292f9601c80908fc71d8c3af875d1a061b0467f47b98ed21d9c01c81ae813b474473e87290ce6029c8ec82ff04ce02748e082050f7238347498eaf018a12dc3f18ded00d61d9c3b2872b0e46118c23387191d721d4c75a85250e1a359451c85711ba91f8e0138e8d00ba09143e2800d0f52218c22047b9840e02748e0820523b647443948673014e476417f82670ec21d7c3ae87e31dd21ee425d849109ba3c041658be117ca446e3608be29e0339f47058e131bc247e425b8e8c9dd3099c0358ee88fc7099c3b0875d019603240628e071bc24434780409da3a21ca4339820723b2099c053809d23ee476c90b87b90b1712ec2c547b985fe1d843af87bb0f72032c0648de91bce37dc88d86971b311eee25984b71dd91ee673e87630ec21d7c3dc8e9b1cba3bb48fc8697104233fc6cc87b102ea48323dcc7bb23f2209474687b91bee21ac90247bb8ec61d843af8e531d3e1a5c1fc8cff1b3211040ba886d015e1eec3f14e8d903a20943d487b90f8a21ac7465217a3a247dc73e80a723b20bfc1338e931d5e37b425b80c901a6485c05d858b1d660fe4220886310d61ea43dc87c5104a01740018244a42f081c72a91db009e1d8c3ae83e7017a0d9425f82491d6e20840df92158f6248363ee80aea3ef1d8c3af831705820b8414851dd815e1f643ee87a90f621f144338e8da3ba017204ed1d10e5219cc05391d904ce01ac04e8ee91d193c1605784410fba23344334ee385c20b02746c06b23b2474405387650ec61d7c23184670e323a34386920d1d713a363b287230ea61d9c39585250e5219343b1875f147236f46b28dd50ae23ad47828ee3062e0b0432282e11d193ba673e87290ce60bfc3b387650e561c8c23184670e3214943a98ee90e1a28e48fb8d651baa20d42b887a91d42483e40e91f89dd339f47798ee91d4a12dc1fa91f908824826412889710d547de3b1875f1b9e340415083309cfb01240258e9a813b03348e887290ce6029c8ec80cb013a47dc3b287610ebe1d7425f910d0e32162c73e8e770e1a1a5c6e751f7809e1d843ae84bf221a02f418b8e6c813b027417f82671e0248248fb920ea42707a4162520f80d600e402782670ed21cac394872308c6119c3268553025204941b2801d04920a4c1af8e9305c208e2904c7630ebe483475b4f01813a0bfc9048ea323f2119c40e8f011e161ea43a7870d115a1a32904c09d05fe1d94395872323ee) (q (ReplayFast.packedGroup 6 0x4a8e0fd831505894a5610487230eca1d7c4e6839f25294a8644b87b6a53f0c3c12e529d8e5615740ab8552a53702bc8d1d1a300b506360d8818c827704ec71b814f1bc904ee09f813b1bd14a667248e79026e37e2940c3f9087d21162c98844a3871c5438047c18f8221ea8cbc30f232d3886471888791ba221a422c8450411328e8f4882c908b1d8c3ae83e10e461d843b2875f07360e1c1cc8cc9199632ac4f187570b0e166465185ff0bba3b6a104c7690e461d7c104884515de0dfc1af8ad6908b211408683790ec61d74940884491a723544694b3d8fc202ba422c75f0412211456b8b258ed21c8c1af490b9cb2081c720484586a621143af876304122bf43ae8b590ec2242c71a91cf031e00740088e1d06b238e411883cf23863902485c75f0412242c1c8899c9217081c42282090ece1c8c3b2875f0e56055c3ab8e630a4e2d5c58c83850ac62bbc08f8b24908b1d7c3b1820915fa1d745ac83cf0ebe1d8c1048afd0ed21d9c3918761108a393c10387bf031638dc710801103622cf43af890b133a49440988de8908b1d7c1048845133a1d8c57e87690e462cf659e88e311ba211c1af8c9d15ad211642281451c3a081c70f48839106228c474487791ba21da422c8450ec61d741f09281821a1ed259ec7610ebe2cc43ae8b590ece1d949408b57122e173c2ea85dd167a2c942c08622a5031d743af8b590e461d943ab85870b322c941a88b3c908b21147384c9d869a0eaa422ce59040e1d7c3b1820915fa1d745ac884524f20de457748458ebe1d745ac8e410ec22cc43918765109a2164475813906f226745779165071617745ab8b250b0e1d5a104c20906aa49fc4228c9d25024a3673883ef1d794a0664e82071c82011c75e87610eba1d7c3b1818f0316473c00e801f03223844714806f018a00bc03e87d311b61f6c94082c501760bdc18c84951dbe3b5c25980af221a070c76d52818ed21c8c3af82f106f20d7c5c1927d86fe2dca64ec20706f2164e3af87630b264a7488a4b8f84a20dda422d28d06ab082493f8b8f0e461ca43ae875f06aa3964422833b0b260f3c6ed837705120954733864f1ba619d46e3484586aa39645c7875d0ebe0f3c5f54593879a1d743af83cf19950d561038379171e1d743af835506762fac5c183cf24fa39021aac379171e1d743af8355079e0f34665435586f22e3c39187650ebe390493e8b8306aa08843aa8edd196e33243408cc686ab1d843af8cab0ed21c8c3b2835d1d0e300c1ac835507260e441d58cc913c621143ab859311c2157c64e887522b149f63b487230eca1d7c1b6837f07163a5c144835d25292e3e3b487230ebe1d8c88a8b8f0666467494d820706f2321c1e88e4106da0dfc74b8c1305120d72104c75d0ec64a0493e820925324a6a94ec3d1190d4a6e72c91150ed21c8c3b2875f0ec60f44643837705120d743aa8c130726341a94cc7230eca1d7c3b1820706f2321c1c587551a0d49f6104927f251a0b1c9498207222a1d7c3b18379190e0f4475e927d1d554a3693f928ba51a3962943c2ad105a2334410928587a246b28c4d1b91cad0d463a085d70f05082693f928b1cb21efc94591891cb2081c7208047058e4a4c755829f04123a5c8d68825112e1fdc9438351109a216447580e11c5204cc088811503861d043c14209858e4a4c755820706f2082475e927d859638441f791cf1ce108263b487230e521d7c1448e8706ba193c6018209196d46269459189250a0d9493e820706da390294bced709663b7a949c75f0ec64a4a942c20706ca49f472080471d2e4a5c743828b051237c475e9283027a032402c87c711b638a43f380e306fe4a1294bc7690e46080c1ae836524fa1d943af8e2906b20e2c94ac75518e549f63ae876324fa0f9a8c4d28b1cb20d948c4529385864a3e00e87be86a30d44945d28b079a0f3c9475291805a0172947c75d0ebe332c9478e510ed21c8c394875d0ebe0d7463a864f0412371a947c3cb06ee0a24946c3e91cad4a2e1e6820707960f3c943c75d0ebe0de4665435187560eb41a8834f069a0a7c943927f058e39646f882071c824a2470880cd17ca06847148e71025e081c72080cd17ca068473881b51c52011c08887ef0fea236445c87e510464a148d680331d2e0a2c7435289859e0b2c743828f1d794a1e93f8e59040e39049448e71239e384471480c102624a1a944c2071c82031c09b9287a506011402c87c711b61f9c942c7610ec638a4082819103154a0e0148e28a50349f41f1527fa33a49f618f8311013949e61a783d30755380609b81311c42473c7005261894a025246fc8e111be245a8f2c7e711b61f1a55ec3230eba1d7c9309187014e49e45618abd0d82479455f527b9caa1a5c7305279a3a209bc1418ea4a4ef03540aa806ca21f443c6f3527584de3a8a5e5c1750bc239925dec7610eba1d7c5f58bcb177a2ea429b84731dd949ce3b0875d221949c61418f0aa4df1ca43ae875f24db19bc382526b898202f2934c2f905f63a4a933c35904154996001805ca4c7133430052618646461c04e523b896a12c491d525f84f63a0292ec0cd17c9496e92d925d1c02064c702525d8332065470f525b9c42393c0cb8e06a4b3013406c806ca4af39dc0da8e46a45348a471a81b31c6d495673681b3036a39541038e3ca4a702bc8dd882aa40b) (ReplayFast.packedGroup 6 0x233441682aca7330324257933ca68f01142205321808a1d7c3b192b7058a3a8c0fb830726423a3a770d34706320c7418982f7017616840df8f0100e21d843af8ee1225e12442c5849507e64e749cf84dd008a1d743af86fb0caa4e8474d8ec104e24e629d0c045096a4854957539f8192030470752af808a4aba9cec5a1037e01c402293071d52493c74980c1004e12d413893229dc30c6418e831305ee01147598ec51d3e03240f782711dfa4e6c77684551dc200b402e87c511b220a416682a6a737032425a865d26794e660f7875d0ebe1d8c37d8655048a08ec41085df119a34344168329054d4e5e138823aa7271abc15653478b421d743af876327261304380934727231d843af9390a72b46e476253938b421d843ae875f09821c049c79391892a006c9c0538f89821d7c3ae87010e2a4e3405e805100a649ba9bec75f0ec60b1400c937ca71b3b1406e938b87da39da9c0c7610ebe4e04248537d8ed21d7c3b182c1058a02f40fb937ca70f10fc02d937f8a5e04b40924f019e024e1c05b831f26fe3b6a9c3c75d0ec64e1c1f18edaa70f1d7c3b183a526fe3adc00c82c49e0305c40ba8071008a3c049c382f706260c7c18c93351d564cac75e80c1004e0b2c774807ca70f13043b0875d0ebe1c049c38491092a13949c4c01b01794e1e3ae8f010b421d8c9a3c3e31dad3c062d087610ebe1d8c1d28f010032006c05b80b9058a4d1a9bfc7690eba1d7c3b183a51d6e0c6416082c503ee13049bf538589821ca43ae875f0ec60c7c1f3870527070dcc337538189ca02f2780c5a10ed21d743af8763074a3c049ab831905820b140fb937b1dda12f49bfc701017a1c549bec0d305e94dee3b1875f06320b140108761098e1252780c3a50b4205c40ba8071008a1d843af8439096a3c0406e84c126f23acc98384910182009c05e849700fe0bdc7744f01896a10e42d08071008a1d843ae875f09824de47598e6d260e12440638027092e3c0417b82fd26ce1c029bcc4c10e521d743af92b7063249b29bbc31905894dd67459321815e09b40159320a6e748fc02e537188b6155a9b7c75d0ebe1c0498087151d814db678685371c994d5639584390aba1d843af8edb1c823b7c70885370b164d546b7536b8b16385a9b4c58b1c354cd676d8e110b424cd2983ceb71c1a168498353678e2a3aa29b2ce411c8e4c7e9a1847e8c131f7c45c88951d563abc7368eb71d761df42f28609263d4d8e3be92fea6c30e949a2c69726864d129afce4b0b42391a9aece4d0966391a9add24f09663aea9a9d2fb26a5467e3b0875f233d4d663b0875f1da63b6c89785a11dad4d5e92785a11d6d4d5634b8ed6a6a73aac1828edea6a3125c248534f8262016a9a6c13102254d2e022813702254d26104927b1cd111fe34b847ea5f70c0c97d5347892a3aca9a2c2ab0d7611ea980c75d0ebe4c029a1c303074a002c006817d08ee0ab29a0c3eb1cdd4cfe073836b02214cf614291dd808a477299dd12f1df14ce616682a88f771eec77a84af1dfd4cde3ec80aea66b162c76b5333808a0182998d30505fa3aaa997d1db1caa07bc11d532d87da3b12995c7610ebe12c425a8ed7265344bc7695327a64e0c241858e96a64f3a9c1838edea3e347c477c532587da39b2991c0af26431f6446c87c500b94c7e22d8eb4a63b1d843ae8eab1d661df42d08d9ca63701c474c8e0b005a065403f53178d2e4c5a98cc69719d108ee11d8244a62f0aa435d847ca62b04f448952ef8ec21d7c25984b725dd4bb697680ae918723744618720a54f01f49538824a6270f3c56f52f38ec21d743b192f3079a0f446765311808a09b40158058a61f04dc063827105f6244a986c6550e094c2e75d92cf1d214c26022805aa60f162c759530586060be475e530387d639ea980c6690e094bfe34b8ef8a5fb00a4711523b8ec21d7c91d52fb86163aea97cc7650e3219a47608e7307da3b4a97bc36b1dad4bd61b58eaa922701148f78897104a090c0048003122547be02287cd0fee47ba8d0c4b9234147868f08248a5e71d843ae876325e332c41e78c80a5df39dc8978e72a5db1f7c45c884ea5d709dc76e52e9858e0d02973cebd06e238fa972c75d0ec64b8e18883e6a5c3039c0dd8073074a0dc40bb92c923d21ffa8ddc00f015e46ec3d54e85912e20c2439c75f0ec63a144398ea8a59f07dc96752df90ce10fa430c8cd10c14b761868e9290db214c43652db8ebe1d8c16e82c09dd33ba405752d983ee08c296bc7db015d4b560148045018e064c02d91e5a3ca0412969cea9074a3af2968c41d0a994b3e3af876305b20b0a94cc13b25314b3602280c100fa016c965d23f0fa94b260738110a58f0e9415352c589f217442d252c380e60a9a8e6c6e50e524732960c149027e387295fc30f06814af63b4875f0ec64aee17a82f325730c3416252b78ebe1d8c95152b591c6211e46e8846a56722e44174e018ed21d843b1818b0ece06c403b82071c0238740a18e368413082410388450eba1d8c958c7b506f14abe4338440a55b1d8c8db52ab855201f4954c831254f225c3eb529581a20b9c1a0420984120e3c94a52a581a20b9c4b552958ed21c8c1af929504121d7c952839b18e54a963b0875f189e1d7463a87230eca1d5c2c38599188617fc2ee8e64a52b1da439192a506be4a52952c38f0411)))) (q (q (ReplayFast.packedGroup 6 0x2a24770894106421b5c6e98305234206fc03880450ec21d7c05787d911b21f445ca91d11d7a3a6499a4ce18596340a5cac94106421f861878cf28daf06fc03883a51dd60c3c67087610ebe3bac05d849507e60c3c181829d225e468402287690eba1d8c0578ead0fba1f843be88cd112e219c45d858b05e22e5478086d7268e0ca47604f018ec61d743af8d090eca1afc38c8d0c9dd701443af87610976124476fc4df01793ab61f48ece9d330b2c25d8d03a6a24e52427c02b00b90c8654489411dc23ab4190884f01824cd41888ce0909f3b844a08a891d5a0c846e987610ebe02ec24a83ff07e60bdc89791a1037e01c402280af0fb21f7446c88cd0f8a219c42783111dd64e8432f8e951d3200b4140805c909f3b846e9804526b2482c74b43218ec21d7c05d849507e60bdc89787290ce60a748d081bf00e201143ae876307960e94190884f015e030491793690efa340c32f91d8909f0bdc3948673037e1d743af87630fbe22e44278edf0efa0f546818d090d7e343419b8b03047e488276fc7df1172213c3ee88cd10ce46840228ea71dea44542ee843e9d5b25047568edf01824cd48dc8ce09dbf2a247708ead1ba60c143af8761128244bc8d081bf00e2011405787d90fba236446687d11dbe3bac2c591090976124424a849700360fcc05e92af01ba197c98d8e6a9dd73b4c74d93931d813b7e67989409d5b3b843af8761128244bc3948673151206fc038875d0ec60e94756877d1a06342435f8d0d09764e42756cead01824da2756cea703de0c0c3af87612342011405787d90fb6236446d87c510560a9c6798ecf1dd60b2c1ff8e1b0946124a679c75f0ec212ec06f938909292a263ae8763151233cc95b8bd51d5533ce7708a891ba646840df807119e63ab417b8317061a4d6474b8ebd0cbe032413891dc9d5b33cc4a087610ebe1d8c9d24dd3814e3b7a679ca890ebe1d844a0912f1dc246840df8071008a3aec7498eab0612374c9d5921519e5374e7708ebb1d260c245448eab06224e72679c82106121d743b183e706ca09cc9244a8992823b848d081bf00e201143b487610ebe3c0405d82f70922125424b8021002a0fcc1ff8a89256e0c3c7568ea9005a032498380af00ee1f6417888d90fa21f1442e808100ba106416a82670c8208d2544c9410ec21d7c78080bb092a008417b80b70ec6374c18682c3151233862c5939e95130b1c770875f0ec2250489787290ce612541ff801f092246840df807102d201143b487670eba1d8c39580af0fb21f7c46c88b90f8a213c775877d0b16492c68483d51a060d9435f8d0d09c233cc2e88ce10aba154c0918157035a496c544524b80e2011405787d911b21f443af87610922125c0b880832496382c707865f1dc93bae0228ea71d9e3bac13892909ba73b8475d8dd301824c1a780c9411dc24eac78092b726ae4adc8d08071037e011497d80af0fc2225c45d8ebb0efa4e3432b8eb8a71b4e3436c53ab8ebe1d8c05f80c1260e0b1400c91ea9e033b841e593270ebe1d844a091a1037e01c40228763015e1f6446c87d11e02374c9d2c2c500424e8e25d8494a72b009c0404dd38efa3b848d08071037e0f2c9938045015e1f8444b88bb0ebe1d844a0912f0e5219cc3ae93571d26197c6e9938d8d521b5a780c0710ec21d7c3b18ebb05820b14163802103ee124c7488497094200ac0408e1a9283168477091a1037e01c44a08f011d664e3476b831b062247349d1538d8b4225049c6830f27514e3677085a11dfe1df47808eb3074a3a7c1b483cb0eba1d8c1bb8c8ca22b0da41ea4f019dc2468403881bf12820bdc02285a1061a3b1406492b71d3e3bfc18b8ed70efa3b9477ec6591df93b9605787e1112e22ec38586d692833b842d08eff234206fc03880451e023acc1828ee512823b5c8e680af0fb61f7446d88cd105620848e89114a39b03249ca49419d661d743b183a50efa250405e80df27193b9677085a11dfe3c047598305234206fc03880450e521d743af8763097a3b9405780c91d8a46e476b83a50efa34249d284bd1dda1d743b191cd1dfa195c6814ee59dc2168477f8f011d660c143ae87630fba233441093a71dae0f9c1b28ee523a23a7a9d3c7e1112e22ec77f830523420e943be93a6a7530fa476253a7897a3bb477f93a70e0e1b5c32b8efca74f1d743af87631a121ca49d2cd0d0d7e19ac68153759dfe1ca43ae876326e93c0677085a11dfe46840df80711e0203240608ec525b638529d1ce9f1d8a4e4e1388d38a6eb19cc3d48d02a22b0c143ae87631d3e445476b83e706ca3b9288ace9f03de0c1403883a527260a9a780c0450ebe1d8c95b82c51d3e07dc18493749dcb011413991ac9dc301c402287610ebe3c047709115098e4dec24a8eb707fe3b94016858b1c2e03048ef82f706260c747658ea3059607bc13882a727030174943d23f1059477e26387610ebe125400d875d27021c0288acee11e0201c40228ef923be0bdc189831d063e0c647658ea31db63adc06481ef04e206f49d18ef1274a11d49439114a74b011405787d911b211543e292911dc94e8e257823b0cba3c2a8efc4c11dc23be478080710eba1d7c38087151d964df47858eb72746477c0d9804f1cf6037405e53a385f20a14064875d0ebe1c1432a804527323bc49808ea303de47e411d882108ea) (q (ReplayFast.packedGroup 6 0x213c90586050a5e10fc4158071001a1a4c156520b897e0b5a8eec3a5060606f40389344909f47744278eff063a4e3a8eed1dd02de0c0c03881bd008a02bc3ee88cd1042213c74f8ec504e20da48d651dda3ba0c3c427938f1dfd477621c82d70e521d743af884f1dfe1334780c31324d9213e0b7830300e206f402280af0fba233443387db11b620ac3fe82d72686213a0b7c2d702de3b963b0875f1d5b13143ae8ea18c023a4626d849082df06f416b87610eba34e4748816f096e1eec259935b00a647ec95b935d221a48f41b88e77261e3b14186911482df3a4418581bd05ae01c402287610eba02bc3ee88cd10ce1fcc0b792b71d663a8475791fb099238f430280e70a5e1514089813f1d693a861fc884f897e11c602287610eba3c020b7ce91061606f416b8ead02de11c416b81bd061601c402280af0fba23343f9884f1a0701143b0875d1d3647ec2648e3b0c0a039c2978545022604fc750484f8616011405787dd119a1fcc3ec88d9106a0f2c3b0875d0ebe1d8c68180bb0c0a14bc8ec91fb0a8a0df47648271109e0b0c16383310b261afc3608ee4909f1f7446688210fb223643e2804503d207dc1218371109e38e2764c04525ce3b2471f813f022d476676087610eba0fb48868e729a071d7c3b182c1058a0b1c0f481f71a0613249be4d038fb2236441a881506163b04744827100560834358833088e30c2c03881bd008a02bc3ee88cd1042219c3ec88d90f8a1d7c3b1843908e23a7c3d48ec504e2091412481e9001a000c1b28371058a111402c8e47016e14bc681447180e2011405787dd119a219c3b0875d07f211c474a827b01763c06302852f087d09ee3ec88d90f8a01143af8763058a07dc740802b04f60172238c3f9008a02bc3ee88cd10ce1d843ae8f0082df01c402280af05ae1d7c3b1830d259e2a2416082c5058e00640f4816f222a11c477651158992382606f80bc88e31f6c46d87ab0fb223643e88071008a3a24709802b08e105be0388045015e1f6c46d87ab0fb223643e88e0900563c2c74f8e0b07f205ba785c0450cbe09b411d4e098fb6236c3d587d911b21f4403880451d1638241fc802702df05bc03e4ead861601c40de8045015e1f7446688670ec21d747598e931e163abc8fd84c91d5a38f2785c0450ec21d741fc8f018cbe111429784bf0c093a4616b8d3907963aec77f92b71d221eec23a8ee3a3f60df42c94e919d764adc75383cb264e06f403880450ec21d7405787d90fba236446687c510ce3a6476782711d223bd48fd84c91c9a3ab630280e706e214bc91c4e9187f201143b0875d0ebe1d8c21f805d0a5e009c01586051c363a4405d8ee29d331f7446688210fb223643e28ebb256e3a9c1e59327008a1d7c3b1930b061a09b40f59311058a090c0968019003a0d941b881231c9934e60de8071008a1d743af84cd1a724adc18e93010e023abc7808e9910ce23343ee80af05fa4d9a69cc7610eba133430281bd1a723bac7568f0123f615147708e931d6a3aa471e813f04e20dc44894f019d1e4de47574e8f887212bc7474eeb85fa0c1c74a4ead9a7213340de8071008a1d743af80af0fba233443388211d323bac7578ead06324c32775c7610eba1334302852f037a01c48fd8ee11d260c8471e4ee186324df2756c0450ebe1d8c74d8eaf1d820c64162827103d2091274cc7610eba1334302852f008a4a0421c8e8fa6f23aca69cc75d099a2d663af83132385250606d80bc8643039c1b8923885af1d84394875f0ec63b841908f0d05ae44bc77889411d1e24ec76d8b5902ea46e476591d1013a49d475186730cbe2bea5accf0d16b20c1425b8071008a07bc8dc865f1a7208ea49dce8f00e206f41d2893a9d1f03049b5493b9e1a0c143af8761225e3bc425b8045015e1f6446c87d112763b2c2c584bb19c2385a49dc75f0ec244bc7868ef1096e0c1402280af0fb223643e287dd119a219c41087e11e1a0c1477884b7008a1ca43b18ea30ce607bc32f824b12761104221836506e200142978e4b00b6340e096812892833b841908f0d0ebe1d8416b912f1de212dc0388eb7256e3a8c184865f1d1e250476d81bd1a053a3e1908eb705ae03249d5830d1d95340e95b8ea30ebe1d848978ef11a06477469cc2711d95340e186932085af3b841908f0d0e521d7c3b18ef905ae02fc06480c11d96385c8dc8edb15123adc34b83a5127a340c18780bd097a3bc43358f0b0cae33fa681cf0d1d46340c32c8f0a9a071ca43af87630cda33fa5e5cea31e1a1ca43af87631de219cc5cac65f19fd2a2618692da85af3b841908f0d1df212cc16b8edb12823adc34b8a8916b347447514a899dc20c844a08eb700e205a43ae875f0ec646e4765809d04e22d6469c8bcb15f925063ae876323890b5e77083211e1a12cc0388045037a0c2c05787db11b61ff4415886f05ae4adc9b08eb68daf0ab4004817685af3b841908f0d096601c40de8045061602bc3ed88db10563a8c16b8eb70d2e0e940f782ac85af0c847518ee11e1a12cc03881bd008a0c2c05786d71d9609c416b870d1e150b5e185875f0ec6469416382c303ee0b5c74746d78fb6236c3d587d911b21f441908071008a1d7c3b1830d25b60b041628e17058e07a40138471a72a01f4238816f82de003a190cee112822a2419086d7172a03048e89334972b) (ReplayFast.packedGroup 6 0x4d0c23c817b054e125c03d8191058e025c70d5213a64e00143b087290eba1d7c3b186732642484c32f894f1b32339c6ce83a50efa1b0475b931b1b35484e3ed88db1056001403887610ebe1d8c74c83a503de11b4674520b89824c9c90984bd2415484e00287610e521d7421c867324263a8c7538bdf8efa2f7c6ce5213837a01c402280af0fba233441080bb000a1d843ae875f0ec64d1432f8ce71b3a0e941e9877d1d6e484c1255345837a01c402280af000a1d843af87631e1a3a6425d93a7074a4cd634a8ce8a65b0c3405e53218ec21ca43ae875f0ec63bc477a86730efa36746768da312ae1afc1d28da71d5e4c6e186930aa61b011405787d911b21f1402e800304754c2e3af876305824c1e19e80bca4eb010404945e98efa17a2905c0bb000a1d84394875d0ebe1d8c7788e9b1dea19cc3be8ced1b4636741d286bf1d5e369c96782c106763a241368b36a3cf3a9c735c65d1e210b5e21c843f08860fcc1fc92db0f523bfa0b7ce1115123aaa09dc3770251001616b816f000a031c06492f923723bda002c75d0ec604ec5ea91e702764adc002920b02de1d843af8ed31d7a44bc66b9331252e39aa8f3c13b24162ee606f91f2827700143b082d70eba04ec93a910d23ce47ec5dc52df81ce4d2a8f3d1e71d8149d68dc813b82761af4002816f0ec21d7c7699275225e4a5a09dc16f1ba6461c09d5269a30e374a09dc2d702de482c3b0875d0c0a18043f080050c0e14bc03880550ebe3a5c7698ebd25be4be489791fb1dc24434934813b03663b5c7208eab1cd611d407381ef26961fbc3fa88d91172203c41781d702e20ab2980c57d0ab149d69938e6b800a0b5c3b0875d24161814297816f00e2011476991fb0a8a390476c80e7037604fc5acc0af23c6044a3f0c75d16b1001616b87610eba482c302852f0c0205bc03880450fc239ac93a8dd323a212dc75e92df25f20bfc0d9814f015e1f643ee88d9119a1f14433805b000a10fa93ac4390ec20b5c3ae86010c0a05bc038875f0e560c7438293010caa49cc8ef8615245215649c28ebd260a3b749cc8ed69cd71f8421c920b02de0b5c03880450ec21ca43ae876324ea374c33984b708e23c0443388cd0fba02bc0d981751dee4be404e910d1cd6197c1388afaa5f31d843ae91c2a4eb482c21c926d24ea12bc16b87610eba18040b7875f24de0c7c7488ed6a4df10e4937526d8e521d743af82f724d94b7e30a8ed8a4eb1f8421c82d70ec21d7490586050a5e01c40229275015e1f643ee88d9119a1f14433843f07e600141fc92db00ba3b141388e9ea4eb05bc16b87610eba06cc937831f2387443473847e188721d8416b875d24161804302816f00e201143b1872b24ea1f8418792732386374c3dd9301060a48a405792df25f23b5a914c1690eba1d8c0d992291ce20dcc1f352df87f214bc02287dd119a4b7a980d2b70ec21d7430086050ec61cac75592f98c2a0f9c1b98558a3870c3c8e152758872482c0b782d700e2011449e8dd3096e49d42388867119a1f7405781b324e646e47384471896e10e43b0875d0c0a14bc022847107e60fe496d87a908854b6e3b0875f092949d617b932701be2ed65da80bc88e312dc238524b8e0e1d743af87631a121b14680c7630fc63402780c2ff06123a520b7c2d70ec21d743af8763079605bc05f80c70192030477b8ee3074a3c0425f91f3245e443473b8e731cd6014c8fd924b06fa38dc73f91d986e21a5c6434f0185ae05bc06380c123b2032477b8ee3074a02fc90591f30b163c028f9c051061e02f28ecc7610eba44347034f0188721d84394875d0ebe1d8c49e8673221a39dc73f8e6b0d2e2e5277bc7610eba47ca771c7610eba44347368a891c0d3ab675d8a891c3524f6394875d0ebe3c02236c6af054d05be236816e909f0c748ef446d8ec21d7c75682d682df05bc1d281bd05ae01c402287610eba213c25686050a5e47742368eed00a647ec2a28e471dee039c09f81130fea22e4417893d221a39dc1f68ec5061e445266bc31d260124f672384ad06060f2c3ae87631d3e0df40f78371055a323448986cf04e23bfc9258ec488db0b5c0b7884f23ba1d843ae84ad0c020e9418181bd00e21d7c3b184b308da11d466b893d1dc6476478487f509c2138c45c8d05017a20bc18782ab06523b3a8ecc31d25b53b8e3af8763127a12b41e58ee324961eec93a8ea723f60dc41be8c869dc70f2c77191d8a5b71d743af84e10e01492e394875d0ebe0c4c38291150cdd47763b0875d087212bc3dd910d271e39dc189932c909f05bc18181bd05ae01c402287610eba02bc3ed87dd11b623343fe882b10de1fcc427924b23ba3bb48fd84c91c8e1814073852f0a8a044c09f8ef6a497213c0b7830300e206f402280af0fba23343f983cb05ae4854784924b0eba1d7c18e87010e0a4b6c93992f89e131d843ae92150c0a14bc0228ef524ea15140738113027e3c2296dc30f06464dba925c76105ae1d7490a86010c0a14bc0b7830300e206f402280af0fba23343f9875f1a0607bc190927524964a04957c4e70df54a060228655047609c413b8ecca4970c4c92552759dea47ec7264321837a01c4190524ba42a470c77a80532229470e3ae875f2385485626484cd1de9213e0b7830300e206f402280af0fba233443387db11b60e9416b87610eba))) (q (ReplayFast.packedGroup 6 0x1b2c719430b81a6024213dce810e5210e433993272436016c0028071008a1d843ae875f0ec609ec74b8eab1ba609c432f8d99047636740f486c105af0b0c16391a484f700147408729087219cc90d8071008a4c9c05787dd119a219c02d87610eba0b5c7538e9304f611c45ef8ea284f702ec13d42d7800a3a0439484390ce6486c0388045264e02bc3ee88cd1042016c3af876304e20c2c90582d70e0e469416392f305860d940f4824285af1ca421c8673000a1d843ae875f05ae197c8fb8d9a85af01c402280af0fba23343f9886700b60b5c786939b1e21482e21c87610eba1d8c75d92490cbe339c1e98d9c86173a0439484390ce6486c0388045264e02bc3ed88db10de016c3af8763017612fc25d920b06160b12905cebb1276197c98e4e81a436016c2368071008a482c9369305015e1f6446c87c51d024a167698e9704e211549488ed09d0301c402280af0fb6236c41587fd00b600143b0875d0ec60e94676817d02f600240c882a7058e0b2c1648e81008a02bc3ee88cd104209c4942526d898211b49368ee11d5549b690d84c100b611b417e92aca43706f40d992f91d69482e905846d260a016c0028071008a02bc3ed88db0ffa20ac9368e97074a05f40bd800903220a9c16382cb05923a06705921b1d0149b63ee88cd1042011413891ad23f20d9432e92f31db948a61bb92f2a41710e402d84c126f249b475581bd24150c2e0f492dc80b711b400287610ebe016c1858ecf23a2027474a88731d8247f4764c4bd17863aa434b827316612f0e18b937c90e7474474a809d1d9e1da43b087290ebe1d8c21c865f0ce636646738b2f04da21cc14e869705423b145e1858b05e121ce754831710e50c2e8c3805b88da001403880451d7a06f49698ecf061602bc3ed87dd11b623343fe882b10de1fcc02d8ec123fa3b2495b931f1d513b2625e8ebd1d9e06f400287651d2a3b247658da78efa1c643b0875d0ebe368c3948da70d7e19b46ce405b88da3af40de8071008a4b4c767830b015e1f744668867000a48a495b805aa4533b3c91484bf08e14b4e23684c1000a1d843af8763262e47f47708ea925a64cd298bc46d1d7a06f421c937900b7016c75451fd8ec21d7c8fe52df80ba000c96ec071008a02bc3ee88cd10420014138824306ca4bca764c7610eba18142a8852f0a8a3b22956cee1241547de8fb8d98a45310e439486730ec21d7475e8e951d9e3b2c909c77d0cbe367202dc071008a11b498280af0fba233443387db11b61ff43ec88d90f8a0a7400287610ec64b4c49c817d01c2002c00080e7087e016c9bf8e3ea41701c402280af0fba233441087db11b61ff43ec88d90f8a00147498eab04e20174000800302fa0f3412151e19d9614dc71f4d9b8ec21d743af8da71b3e1b2c6cd4f019d7a3c147674479a64e3c04053446d88f20144187846d095a3822236c479061e11b40de9229237249cc75a446d88f20c3c3ae876307c611b423c830f256e01440028e09233b12fc2608e991de23c247828d729e1312f47694f058ec21d743b183a50efa33b2778c4c1097a3bd274cc4bd1d5d11b623c830f233a11e4187846d00a23822236c479256e01c4022846d09824d4c0578e99097e3b6a74cc7db11b621bc2608479256e12fc49d446d88f20c3c95b800500e201142609353015e1f6c46d886f08da3aac6e98cf31ade3b5a236c071008a02bc3ed88db10561ff400287610ebe1d8c74c83a519d205f4004846c9d3311e418792b7000a1d843ae875f1d321df46798da30d223aca777c605260218026b9c7610ebe1d8c7788eb71e1a44bc1d293191df124ee00280711e1a3adc49d8ef91adf0fe423f4ce38ec21d743af8d6e99bf1d843ae876319da338c2eb8cde9adf35bc22186cb1ae53ad60de81bf1db53a46001805888f31d7495684789d13478405745e5860246b223cc0050ec21d7c23c80df0bca12b43f092971ce64ca22f2c47901be001403880450ec21d742f28edb25f212fc0d987e10c0a4c9c739852f015e3b4c3ee91fb119a39043f992de8bcb11e406f8e97000a01c402287610ebe06fc2f287e1264e374c05787db11b620ac4378e731da6014c8978ed7017a0c3475581ef262d39ce6e98e970ec21ca43ae875f0ec610e432f8673129e36646738d9d017a1b041868d9b1d560cd41508bc28bcb11e474b8071008a12ec25e84c11dae3b4c9938dd307f2197c7824479800a11e425685e50fc2255c407c761095a1d74300875f1d221eea2f2c4ad0ec21d7c2f291a11e1a12dc259933b2641179625687e088f306f4038804508f212fc3f09327015e1f7446688670fe60b5c2388d0308f212fc0de8071008a00143f09327015e1f7446688670fe60b5c23887d911b2203c3e287610eba1804303910d0c2a17944abd1fb06fa4bca2f2ce731dde053c0eb93110322065474492a51c250b5e3b0875d0c0a14bc02282d71e1111e600287610eba1d8c90587e108f23a8c753877d01be33b44ab80bd074a4b7223cc1bd00e2011490587e1264e02bc3ef88b9112a00143b0875d0ebe1d8c9098439225e11e42f283a519d24d8c67645e580a617942f4ceb701be4cb22f2c053037a00143be85e90bca037c05e830d000a1d843ae876508b63ad488b85671b5111e60de8071008a02bc3ed88db10de20ac3fe80051d32467c06f83a503de) (q (ReplayFast.packedGroup 6 0x2f0e002800b015a4c9c05d82090ec21d7c3b18bc3040e063c1be801d01c20b1402b80c7018224e44a986971cee473c70a49398e5210e43398eb7129e24e25e1c4ad01760014104875f0ec639a47298e6124f601d49678a89058a394470281e901823c2a02bc4ad000a0824022805700e602bc3ee88cd0fe62ed434b8e9f1c8e255c7174bb5808a393471989571d4d015e25680bb008a015402b8e931c7a01d41b880af23c64912598ce471c5e01cc014813125352bde0e08e4d1c8e27b634b8e3c92af0dc492149539cfe473c70d494f9d76197c74949398eba3aec7498e3d10e71df41b88cc4901f14dc9a647e186f209922f4c3071d2511f632e8e6688e32efc0c78017017a034406d81b0851310fc8de87c4815b13043f0400d800a1d843af87631cb200347554057800a1d843af87631cc23acc006d207031d002e0e081c51c96081c73240058ec21d7c002800b017e03240068057273e162c8e680ad014e474404e88731d2a3b2476040ad863e13045da4057a372003600580c9018e001400680ad00ae3bdc7808eca80af02b4002800d0ec21ca43af847100a20c3c67980571ba6382476b84bd1e121a5c76e866b0cae366202bc005001611c41878cf3015a02fc3b0875f0ec60e9467491f3097e015c78292fe80af0014005800d017e11c43b1876123e612f425f80c70e461ca43b28e7f1e1a015c57b82890c9e3c44335875519ca339c33b8cea80af12f425f800b000a1d843b1805713da4a7426a8cde88e302b4002800b0182003405f87610e521d743af8d031c22374c74b858b1dae1a5c6d1895308da12f405e92eb16620cdc6cf86c5243111b674b8dd30ec21ca43af86731da6197c6cc40ad800a002c064800d018e1d843ae80ad1dee3af47678ea91d964adc3be8e9508da48446ce446d80160324056800d1d524adc5ef40ad800a002c060800d018e1ca47568ee302de340c02892b7061e3adc6798e09097a467475c866b0cae4c7202dc7610e521d7421c865f0ce6253c6ce877d0bd1003626087e1001603240028ebd25e613043f0800b0192003475e83a50ec600143b080bf127202f418e837680170014236800b095a02b402d8471014e474404e827b096e48f45e1935b04e211f2238d18700b511be76284b11d95016e005846d000a1d843ae875f0ec6016c23791a104f611c41d28ce919da1b3c23f4471801611bc8d087610ebe4a5c76d912f101d11be02d800b095a11c40288cd7063a477c2378ed3095e3b5a237c75f0eba12b438091df000a1d843b183a5271e33a423780bd09ca334a238c957001602ac256804500aa1d843ae8ce11a064cac74b8edb1da609c430292f9221a15442a2852f1c824a64073934b0fde23643e28059005a11c2681c005245133864ab805b001612b43b0875d0ebe12bc25a8ce11db63a8476b4ce1801612d4257846d000a0e946708ee523b9338614e87690ec21d8c77c858b05e2385c1658b8a92af002c256846d12ae0c749b791df095e3b124abc46d1d7a002c0028ce11d8247f425889571d953386005846d095e12d47628ee51d95016e005846d0ec21d743af805b234209ec49d84b709662d8c886880f25de44bc1f68ed696c71d843af91f092771d843ae8dd308ff3c34886847987da39fa13dd1ff1d9d016e005846d00b63aac13d924f08d612c469c8eb684f712d47478ee51d6d016e2568ee0801b3b84754400b88da001402d800b001a029c8e8809d08f209ec140847d808a01543b087290eba1d7c3b18af7166e2cc436582a10d2e1b04597912d225e19ca13dc46d001600348e88479013a029c02d800500e205a402287610e521d743af827b17863a4c1388b3716621b2c3608b2f0ce610e4927922323ae02bc8cd91a484f71d74005876316c500368c3800b80b611b40028071008a1d843af921b04f64adc99880af0fb6236c3fe882b10de340c6cd893b19c2374c769912f1dae1a5c23f847d0016003424b81790552064416382cb1c22034c04b4ce1a33a4cc490d80710ec21d7c3b183a519d205f400480e501ce0a9c165922f1c664d9478286971ae647ec776493b9b36340c90d8071008a016c236827b256e4cc405787db11b621bc3ec88d90fa200143b0875f1276374c6b78ed70b1612ec6708e109277366c681921b00e2011402d846d04f64adc99880af0fba233443387db11b621bc3fe80050ec21d743af8763074a33a4676817d001603946d38e331e0a1b2c49d84450a5e18126d3c7630ec200141d2875d19da12fc49d877d1c65366e02d827b256e0fa47554d03a43601c4022805b08da09ec95b9331015e1f6c46d882b0ffa1d743af831d1a06366c260870519ae1954769933d1db9366e18e8051000a01c43ae875f074a05f400482a7059613048ef8705017a4e3c32a80d31c32335c9cc8e129a070c7495b875d0ebe13043828cd70caa3abc99e8eb888e31154768427b84f6486c03880451d024c9c05787d911b21f1402d847125092f7e394866c88e309ec90d8071008a3a0499380af0fba23343f9846d000a1d942388ea71a06369c7514471a4363a04993805b04e201c402280af0fb223643e292de84f7486c03880451d024c9c05787dd119a20843ed88db0ffa016c21c827b08e20e9474b8dd304e2197c8fc44718e5219cc00280710ec21d743af876319d233b40be8ce701ca) (ReplayFast.packedGroup 6 0x3b3a02bc439014a00340029327029e081c02b800b097e338202bc00d014a4c9c0a787610ec6063c070801d040e334c21c875d0e56015c77780a5264e00340a7820719a61d843b1818f003a038402b84390f76011443180af0fba23343f98bdf014a0034993814f040e218c3b08763031e03841be8cd308721eec237854525260b1c3f148638e5610e42ae87290ce601d477f8e471df21ea429b89488fc709c421c87290ce6011466f91a50cbe1f8c1e68e888a8b3b149738e3f23c201d491c446f829e081c66987610ec6063c00e80e100ae10e43dd8045171224e44a98ec500e607bc3d4939680af1d7c3b180bb058a015a0a7c4390f7600143b0875d1cd2398472988630cbe01d40028e5704e2032402283691d11029600284c1029e0294028831d19ae39746818bbe814b130400680050ec21d743b18cf3040e2efc0c78191002e340c18c846f014a07040db800b19c238fc70e8e3d1c6e18142a28029239e392470192c105964b32237c00d098233cc1038bbf19a61d843b1818f002e340c18c80e11dd601143ae846f0c0a14bc5308e931c76388c74f80730262044c3fa88b90fbe33940574a6189821d843ae846f0c021d7c95784c10ec21d7423786050a5e00346798207177e334c3b1818f002e340c18c80e11dd6011432a8a6104e235cc8fc807303de209494088970fee33947238371023133961be8005041211d49794a61801a4b9c71f8e271d9a04c413b891288df00342608cf3040e2efc66987610ec6063c00b8d0306323bac022846f1d2a3a4c97e8e3b1c463a8c0398131247602bc75287d9050a2982237c00d0982053c6798207177e334c3b08763031e005c681831901c2007c775846f04e235cc6cd8d991a72391c6728e2e9b37390c6728e2a9b331cac9b884529a7307bc03980450caa4a048fc84b1104a392c718889706e204c48f7446f801a3b1476092e71c7e11bc03a92391a7214bc2294d03817a1da43b38d029ae738946728e3c9a733aa423781ef250133ce0028e61000a3b8472a86950411053e26087690ece1d843b1814f177e063c00b8cf3063a02f4681c0dd01a606c2679c4c10872053c1038ce1001a334c775926f06322e247628ced9d3e391c717827119cb0dc4098891299c300143b0875d0e5607040db800b1c6e181430086170ab1334e06380c924064e7a5c4c3f9095e01d477587610ec6063c0708207008a02bc3ec87db0fba236446d88cd0f8a1eac3f9882108e22e245efce3b1c4648dc9a64b898ec21d8c0c780e1040e01140f7800f0052389c70e827106e246b2238c2071d52389471e84711d25053e260800d000a1d843ae875f1cae398417e8075029e0c7438286551cce4e64431c1b700164434727414f87f212bc00680051cae03243b0875d1ca609c45c486050c02053c2be8e62829f1d843ae86050a5e0014022843f10c623643e2910d00c2053c7274b89800a394c03a82fd001639949cd8e6692d3099c1b2825c90d74c149988ea88fc300a49a7447182621eb2006c00504121d843af8763015a11c472c8dd3031e007c00686970b174e8c76b400d88e200341868eaa88e302b43f0858b256e0c3c2388cd28b171f8400287610ebe1d8c2c5886b225e125472e801f031d21ae2c580ad264e1f840028209008a1d843ae876310d6081c0c7847106fa038418689690c0a14bc5b18b890d2e3a7c7238e2f03de0dc409881150fea22e44118efd04952e261038eb31c7a07044b34b63808a393475d8ea703820dc45da87f51172208c8d682771e2125a618687610ec6063c0708207000a0824022875d0016254c4b3924f16c63a7c7238e2f03de1df41b88131191a044415087f5171222e419a8823199e1afc12549678ec21d8c0c780e1040e0014104804500ea12cc34b8e931c4a38f4098837102221fd445c87df015e031c0608e6d239e38324a9c00500161d843b1818f01c2081c0228ebb1e1a2ed403991a10fea22e43ef8953015d21ae0028209008a1d743af87631cba39a47298e611786014c03a84b3259e2a2418682c1261644547288e05017a002c73281eb04da030419c877d04761afc5ae458b815a1f8400280450ec21d743af858b0c0a14bc435846b0922125424b801f07e60ffc3df8e5b1cd21ec401684b7088a218c46c885d08320014355820890d71f843b0875d0b1618142978601087202b4993872b10d6081c980486b88721eec00280451cd2394c7308bc30cbe0fe496784451ca221ac0f5826d112e2094122458b815a1ca421c8673264e1f8400280450ec21d743af800b12ce11ac24a801f07e61efc7348e650f6212dc3be844112d2219c46687dd015e03042c58e0492cf02b439484390ce64c9c3f0800504121d7439587bb12ce081c238837d0aba0c3449c807319be1a5c3d48ef91c8e1df45ef4cdf8ec21d8c0c780e1040e00140058e4d26da3a9c1b8923912a7031c060895292cf1ca421c8673000a1d747348e531cca2f0c06f877d0cbe0c344b380bc88e31da43b387610ec611c25e1c00526911f86002820901762f0c95b87e119be3bc23f0c0bb017202b495b8cd3040e1d843b1818f003a1f8439484390cd5334e00282091cd233cc93d4bc3800a12fc05d82090ec21d7c3b18bc31de2334c0c7801d058a337e74c869719e612f47764cd3897a39725e1c0bb19e62f0a5efc5371b11))))) (q (q (q (ReplayFast.packedGroup 6 0x383401c845d0cda3bcc98e8eb70c02136c0d5809280b73aec2598e9300921d843ae87dd119a219c02d91fb0c0a3abc29783f9129e111202dcebb09663a4c7558eb70b42016c30440a79d761ca474c84bf097a253c75b8673263902760028ded01ae013c18980bd1d66395475584cd00af3adc006c5a12451001e003830306023a5a003c5e91d5500163ae8763000e2f5400387610eba1d7c3b1809d234e001c002875d0ec600348e28e54801b00340028e571ca609c43af8761013a44bc72e846b00ae02ac04f80a9000e011421f80a70f623a348fc409d800e1d843af876304f6063c00e92010ec21d8c13d818f00220074103800d000e0014104843f014e02740a782d7239e470455e82d504620d4c238869705963852238c7610ec6063c0708bbf0322081c0068057013e38942388e3d005204c48f2446f91721faa16bc057000a082492a869724ad09ee003875d0ec64714003875d0ec6460c5e140a5899a24f202bc007014a474402b40a5800e0b5c8dc8cd280af015c3b0875f0ec602940c7801f092a02ec13d40a580ae00343af8761225e001c00280450e52394c72e8e5704e20bec05280a7013a19cc25b865f265e24249264057800e1d743b18bd5000e015c16b820719a60dec97242d78192001c002918880af001c3ae876300ae0bdc1f382d7040e0dea16bc007000a394c17d918880af001c3b0875f0ec6015c0c7801d24020b5c0068007000a082402280550eba1d8c21f80a7013a053c25b84b3247a1b3436186cf249e09c458182a1225910fe3b19185000d0b5e003827b062e0b5c03980751d650b5e0028209001a001c02b827b062e0c7c0a780a7008a02bc3ec88d90f8a11c434b93931d3d09ee3b1918b000d015e00680070796001472b8e611ca6015c259926880af09c40028e6100ea001c022875d0ec602bc92687dd17863954466831f104248941f3400da372001e00287610ebe1d8c0038e59031e007c2c58005000e242c72c87610ec6063c714813101c2005c00e800d19a64a0c104875d00ea015c74b92b71d5621ac34b8dd3063a0a2413d81c3036a470c76d427b808a09ec0574289895a12bc66b8ed284f701143ec87dd11b223343e287f300b225a40884057800a001c4858057038606d40dbd2f91db5015e00680071d7a00144858e590ec21d8c0c78e290262334c3d687c511b21fbc3ec82fb00ea0384022875d015e044c25684b10a5e181476d4007801a00143b0875d0ebe015c897800700a24adc435884f04f606dc00584c50c02338410386191c9d09ee3af8761225e00143b1828904f63972144c75f0ec21d8c144827b000a01143b0875d1cae38d48ed8e69019212dc05787dd119a219c25d92db07e610fc29785370c0a3992144c005008a081c72b91db1cd2032425b80af0fb21f7446c88cd0f8a219c25d92db003e0fcc1ff8e5b005a4e1a003c75f0ec2015c897800d000a01143ae8007013e02ac00584c50c0a4b6c670852f07e60ffc1038e5b1cae3974729802d04e20a2402e4007801a3bac3af876100ae44bc2358005000e47f472e8e9b0192081c1388d9a800f003402b875f0ec21d8c003827b831e007c9d140079dd602942358005008a39a472b8e530f6212dc0648271261a3a340038244814b1d7c3b0912f000a0114263937b25b6007c1ff87bf1cb6395c72e8e531caa00b4064827100ba1f1446c881d08fa47e202bc0050412029413d92b71786081c57b80a504f64adc5e18761001a334c10380050412053c97d8057008a1d7416b919f1c8e38bc7598029026201cc23780af23423be488683ed25dd11be02291a285af029413d92b717861d840068cd3040e0014104814f25f601143ae807505ae02bc25884b308fd0b5e0028209256e151402287d911b21f1416b86970fc2389216bc7d911b21f1402287e11c6509ee02b80a5001a00143b0875d264e0b5c103827b038206dc005910d1c6d09ee00680a500ae4c9c16b8cd3040e09ec67691fc84f70294993800d00ae0b5c103837d08de1eec13d84b1096624ea3ddd293058e01d43b08763031e03845df819119a6081c02280af0fb21f7446c88cd0fa21f143f98bb50f761f8c97e8e3b1c4601f40988e0b00b20b8492f47e380ea011405787dd119a20843ec88d9106a1f441638005041209c419886bf25e608ec1248473000607ac1b880811c720b8470147bb808a38fc71389571d2911be3b08763031e0384103896716c50b5e0028e691786395c7308e5d1ca601d425982d70382002c8fd8e3485af09c40648005041201143af8763015e1f643ee88d9119a1f14410846f1c6a0dc474482430d7e07a416b446f84e20324002875f0ec611bc00e82c51c3e02cc3d6812d0286052472792331cc511be0298005008a11bc98880591ca2009401681f700460ff472d446f80a60114096812306ca49941214057814a0034002820900ae4adc5e1820719a62bdc5e1820725f610e43dd804508de1f8c5988eb28fc71d843b1818f01c2081c97d8439000a0824022875d0e5601d42a280af0fba23343f984bf0c0a180429785590c2e3804089446f97861d843b1818f01c2081c21c87bb000a0824022846f00ea02bc3ee88cd0fe615143f1869726da4d3471947e3808a38944078eb68a8b27b4726446f808a3acc7238e2f1df201cc098853716b1053e7628ea90d2e) (q (ReplayFast.packedGroup 6 0x5bc14680db061e1da40ba42a786d64d7a0bac2f3068105be14680510076465c93b837882b31d843b18ceb072630320a7cdd31d7a00146f887290eca1d7c22e87191dba19ac769870d245900f601e8159251900f60ac82a702b2053c22e800d02b21da40a7843f02de036495b876702ea00f41458478807b053c1d2803d01b24adc02887690ece1ca4395925108c6103c33582d508f30bb40d58be485ab014439581f504c2008c13dc11b01dd05d695b8175097e0e94394875f0ec60b54335827b08f23b3a2c5c1f5046905be95b816e887f00340ac843f029d00f63b387610ebe1d8c01c87b9007a496c2558a85150e11cc54042d58ec21d7416a443f863a130406c8051017905660ac843f001911f62278558887f0c3c02880a482b3003495b91db00a200143b0875f0e563ad423e8df11dae3aac7388edb051a035c25885a1015a374c9a9869712a210fc7698d6f10e221bc46688db10ce1f6c05780c31c224d5401c806d02b23b642a9853119c511f623e84cb87d639da23ec00d256e02b498185a108fa3c1423fc3eb1cfd11f61f58e6c88ef494c15644758996335a006c00d000e4a2a006c7610eba003476b8475221a3b6c1bb85a11d2e00146f887230ec21d942338ed90eae3b743a78caf06da0e247208155144111d60068007251911c618c870480af1d7402b83cf193111b666086cb236111160028ded221e3c146fd42a7a7163b12006c0072752001c15383e90ec21d74886800c854f0fa400393408413118c25541b78fbe02ba006c00d1d9505d63b4876705e206b40b783a502ea06dc2d083ed1cf506de3b0876317160fb41658e0682eb1d843b18e6f1c1e3b2c0ca85a11509053e002814f1bdd05be9928ea8829f0fb46f440a78d2e164a03cc04925c1015e3b0875f0ec6321c640847318f9001e3af8763000e0c3416280190276001c3b1875f061a0b1400c800500ae379c06b80bd015a39a47298e590e521d743398e5d0cbe01e41be8e3506e233143be84bf1cc901e602b80791cb1015e3b180070ebe0c3416280190276001c14e80a702de4b3c74380311d2e012405692971ba63b5c03893270ec61d7c18682c503d23b4c1fc865f00ae390407381bb001e1eac46d87db10ca02bc8fa80c3036d015e0028df1000e1d8c3af830d058a00640528056814f1d8c003875f061a0b1400c80a70277037c25e80bc814f1d8c003875f061a0b1400c80a500f20df405687290ce61d740538e9f1c8e3bfc3d488731df1029e056807906fa029c15392f2814f1ca43398761014e3a9c74d8ea31d4a168432b8ca8814f1cac2ae8761014e32a46508ef326da3bd2053c75f0b423c3477980a680f31d8c003875f061a0b1400c8079014b037c040c4bf017901e60568763000e1d7c18682c500ae1ca433980050ec21d746f58dff1be6443c9098dfa80af007400c872b06ee048c09581590aa5002e7748080800f1ca43af8763000e002c9a481bd03763ad476b8e971d56374c72091fb0d2e19cc769846d0cbe05d467f400b80f239640e0800b00ae38d203cc1bd03763ad47208057a3f60292003c00723b6015c1be80ad269204ec10480791dae3a5c6e98e410d2e0db40a7443f800a11746f8414f81ce07bc02484390ec21d743af8cab26b21324302852f02321fd445c88230496196476e407986fa001c3b0875d0ebe1d8c1d280791d3e391c77f804903de039c1b88c8d190e1df43658ef90496132430288250a5e225c3fb811880f30df40038439074a053c06b807905af0da421f42a78b424d7c1b88ea280f30e943b0875d0ebe1d8c4958c81190e11d42d085450d2e11dc0738ea71e1a48540f786050a5e0c8408c87f50fe622e446687b3105e1ffc00782a702ee009403c82c70322024470d4209827602b402b837d0e521d7c33982091dae3a5c7698dd31c82197c34b9230841302b4394867302764d2402b837d0ec60e941048e9f1c8e3bfc3d483711909082609d80ad2692015c1be83a504121ca433982d7087f0dac71d42d78ebe1d8c1b88e431c9a15145ca42098e5219cc3af8763190e321434b8ea71cd63bd20a7c0050ebe1d8c6f58de523b237fa09dc0ad00ae0df40028ded1d563acc7498e3d06e2117475d87290ebe3abc339894f014f1a4465f405b899602f202bc057015a4d24104805b08ba04ea02dc13b01ae1d843ae872b029e016c053910d0aa5053e39486730276035c3b487670ebe1d8c0a78ed71d2e3b4c6e98e730cbe1a5c67f817103562a920a7c7290ce61d843ae83a5029e3a7c7768eff26ea197c3be8d011df20b562738600829f0e9439486730ec21d743af8763029e180416a869719fe3bcc91042d58e5219cc3b0875f0ec63a9c77a8f110cba339c67f847309b633520a7c3a50eba1d7c3b1814f0d2e34243be8bca829f1ca43398ef51e1a16840a7427b8d2e492c682420980ae02b425f84bd04123b5c77c8eff074a1df49ba420984123b6c78683a50d2e2f2a104c7290ce616848ce814f08da1a5c6e9414f8ec21d8c1d28f0523ce339a09dc0050ec21ca43af87631bd637c46fb8dff074a1a5c674910f23f619cc5ca8df2814f055404ec57d03cd016e0aa804f0275015e3b0875d00b6443472a8eb300ae3aaa02dceb3013a3aec2598e93009200146f680d71caa001c8ed87690ece1d84394875d1cda029c02d80af0186) (ReplayFast.packedGroup 6 0x5da239c3ed207d11160398813102222e446d882f0ffa1b5a053c0a7088a420c8589025213e114c7fa446d87de4132229c0e703760bec024836d04de46b441188b90fea04440998fb6888b0fa480f907f213a3fbc03881bd074a039c18381ef055a20b441888cd112e1fcc401813f02ee04b40e68191208e10fe06a81de87ab117485242d588ba42220bec17d1fa60b540998f9885ab0dc40e082fd03190a261f6900c831b012413791ad104a225c3fb811101c63e620bec1ef00e60bf41d282ad105a2334410804905fa056413791ac827f06f402483712591029e05382892049018606480608233012403084530f8a195446c920e814f029c0c6907f20fa3cf480b8fe702b20462098c073055a0aac0f682c712d641a208cc0e7037a032402283a500e60bf4098817d02ee064408c909105aa04dc81f80cf027d0b560de80c9008a0e9403982fd25921fbc3fa88d911721f1416a882f064a0aaa16ac04500e647bc44b88311d220ab209fc12d027e10fc8474119851a48e408c85df0fee0b541ea428d8bba176c97683d4826301143ff88cd0fe64b240988faa831b0564183818d1e5a407c7e980c904e2070448981311f310636183804900e20a341d281ef055a20b44668821031a46b2146c28d213910fe30b81e0881f014c229428d860e06f47f58f4104e20a321d9c2a705590d5630086030a0e16d2153d2b31001029e053828902b20a9c16bc3e920fd0b5644b8850854f06f4183817507d23d0c7f78f77027a0304489428d81924c520bac26f02e90a2684190b11e923fd417d80c904e204f4104c1bb06da244a103c3e9213906361f4817584e63d0a0b7c3e907d6411a056c159015a05bc2d98cb1079e0ef4640416f8eea1a9c1dc872d0b6e4bc20acc36906d63f9a056ccab199616cc1e787750766321a053d017204a3cb480f8fd3060e09c41b880c9027a0704489403d807644c200bc8d90ff5003601e800d27523b5a006c00d02d2081c1bc8845007a00143b0876300ea05bc8e78bbf031e064400e8017014e242c6f88ebd1c2238a402380d5018a00bc05692b71d561a5c1658dd300fa0c7423a82890faa02f41328ed3119a133432a886723ea3b6a056c00d02de473c0538e11177e38a401781691216011c01e8ebd0ec21d8c0c7801d032201d410383790e521d743b2875f1d2e0db413780ad1d560b1418c8dd30e3219b476e870d08da333a056c2fb018a46b416592a6814f0034103803d02de473c0b48379108a05d4056815906d6029a0bac3e91c7d05be01e928d007a0fa49a041598ece08220a7c00f25422092056c075177e06448e78207000a1d843ae8def1bca49046f08de305fa011c0e0802f015a01f43e988db0fb602bc258910d1bf502b600282c705964a4c6f6406d81c604bc088403d801a05a401e80ad04ce0d54146806c815b00f4028800d040e0de4947929e80db00f495b806c80af007c21b403d801a081c0b480050ed21c8c3b0876306fa00f48e7818f003a05bc0ac8057121637c474b8e111c523aac147928906be3a1c95e836d02e9015e3b08763031e00740b791cf02d2211410387670eba1cac036828f257a02b4886846708ba155c0a784630956015c77f8e471c2a3a2c77c82cf0efa2ef20bac35916c105be3af876325710566006803d02d2081c1be884502de056476b416f8ec21d8c0c78011003a473c0b48845040e1da43b387230e521d741af806d05ae02b4886846308ba1934255866d029e08dc02b92bd1d163bfc70a87a9059e2e02053c0a725e501b60028df71bda1a5c0568dfe807b00340368ed70ebe1d8c01e8169040e0df442281599d561a5c0568dd280db00343b487670ec21d7c3b1806d15120c34162801d031901b6006820706fa01b40568169108a081c395845d08ce156426587610eba015c26d85ff029e1a5c23f414f92723aba02bd2f30a8a11cc02b83711d261a5c75340a788e6015a036c169108a00143af87631bee02b46ff86971bda00f6186928f0589003601e928b007a003495b80ad269100f600692b7000a1da439187610eca00f40538df11dae3aac0ac8ebd00da0a2c3aa8e8705da0d74164814f0b4249cc76d414f96d60e4c5e4406d814e003401e8159256e3aac76b80051be2014421f837900da374c34b814e80db3af40028df101aa4adc75580510ed20c7412e801303ea01b474382ed24e604b41648279156e3b6a0acc0051be2035495b80510ed21c8c3b2828d02de103c74382f3007201b40ad8ed90eae0d7471483591dba09fc3a78ada814f00f400687230ec21d743b280a702ea0a9c16a828b0eaa4ea488687690e460d741d283e91d9616840ac42a782ea0e94053803d001a014416a82a7087f447c3dc9276854f0de4979927327521d8c2d082a71d9649c456f42d5814e00141f48dee82eb003495b80a707d23aa2053c1bd007a003495b91db00a21da406d80ad26a605d416a828d02de103c16382f3007249dc036812d06f24a7c0f492c7105a23343f9843f014e391c97b8047259110fe0de8e4d008e4cfa207c28d01b64afa16ad2b7000a1d843ae8dff221a11120bac03d01b6003495b8051000a1da439187610ec637b4146816f1d0605d401c927700da38f4096804701ce4bd4964835d06f238943f7803306b223645f98bfb0fca05c40824175801a00f400292b71bda))) (q (ReplayFast.packedGroup 6 0xaa4229c2c7245602520bec2d702fa3fd4229902485af0b5c8414061808a0182146c1c5051911fe181847e801701bc005423b809208ea428c0491d110ece18183b2909f01cc9634321860e0c82426c0e525a921163b1913480db06d4036413b80a604ea421c1b5261d2106180921e8b2b1cc42ca405d808a017202cc04500b1017e022805e82ef01c40bb42438092090a042c06f01090aa603982a882f301c40bc44418096110203ec06f00f911ee03a847a8887012c221417b80e205ea123c049048d092e024824a848b0124122424980920922089c047022504560238114822f011c08b4111808e044203fc06f00fd020e0378082855b01cc15642ab80e60aaa2a2c7310a8920d646a88c490632354454482b91aa2202403c8dd100d1ebe46687ae905323344574819919a20623f4c8cd0fd1209646c93368f4f23643d3482191b222d240ec85910ad206e42c884c902f2164420480d90b22032409c8a31141203e451888a9017228c43d48019146202a1fdc8bf07f51ff645f88aa8f6f23843db47fb90a622f23fac85311651fce42988988fdf225c45d47eb912e22c23f3c89710351f8e45c88948fc322e442147df9172204a3d5c8db0f551f7646d885e8fb7236c40b472191961c823ecc8c90e411f4e46387208f6f230439043fb90b60fea007c7b7001d1ece3d9800e8f5f1ebc00747ab8f56003a3d3c7a7001d179602485e48f93039c02391be8e4706cc39147bb819a00e48e447b9809a49da3c8c75d0f211ec61df915a8f5b1cc489c475b8e621d6a327c7330c9d0d8639b836084bb014412e46a38ebe1a8a132c05104c90986028826084bf014412f426380a2098a3cbc75d0f2d1e563ae87948f1f1d743c747938eba1e4a293c7350a4d16c63b085b08d4f1d7c35345b38ec216ca2dac7610b6916be3b085ae8253013c094412b809e04aa093c04f024d049602781248ca71ccc32946518e661942296c7350a5914a639a85288a4b1cd4292452b8e6a14aa352c75f0d491a863af86a086bb1cdc1ae43bd8ec60ef21dcc76307710ed63b183b48f531cdc892477d80a243b23acc0051bf11b3e0028df68c9b00146fe40afa0fe02bc091c283212502be05390170c9a056c847812d019a013407381bb008e41fc83e82f900e63a7436782c717ca06440d281a3024623343ee87ff015e05dc25683a3017a0f8418f9095097242443abc78b0eed048e07381bb008e1fcc0918113006a14d48438459211119ce3fa88b90fbe19ca367c0cd0376011c83f82f900e61b3c0c887570552000c09188cd0fba19ca3abc04d1056236c41b875386621cae1af90928d9f00e406682f900e63a745f2809303ca170c36782a9026207b41d1906907c20bac3ce87768d9f011c41588db0fb619ce0a480ae8c9b03342f4ce9d0bb6068c239c61b03cd0d7e386909503530c7c9354149809a12b405e831f212a12dc16a41238266039c0dd80470fd21fcc082837f2591029e05381a92106048c23690b08247427c0f7902500e242c417d8fb702463dec06282cb005e065c9554123a04a3edc84f81ef00e242c417d835f1e920324091812d08e5048e7db902506be3d2401490b10192039484f81ef00e20bec0248ed5009e048c094801d002203ac2ed8191034a16d42f480ab037e43342a390cb0e5e05243d687c50f8e236446d8829135a1f9c1548a1f020a0b1c164862f06a608e483845e9805209c4064807105f601243268149219615242a390c90bd24332326c0c903de01c417d84738f5a1f1446c882926710d7e038909f216205542ed81a3009e00e493b81550b6e00747db8ed506be11cc0a58467219511ce01c80cf1daa0bf416382c9012a41c411c84270c9a18bc2338759139a278c1c28a3e85fb099c0f782fb00920aa441688cd104246b41c5837f03ce27443d08594835306a4239872b040e0bf403986cf1f32405c7968f67005207bc0648271059619cc15446cf80e60bf40de83a50ea607bc156882d119a1b3a3aacf1d032e3c523a9c0731ee63eac16580e5032e0aac153817688e706a4239872ba03e41fc366d09d00e20e9418381ef0d991c8e03880e5032605da239c473040d1b5e31d80228bd312d49914473835217a423946cd855a20b446686cc8d870324304c045137220b2239c4730512182417e807303de0e94156882d119a1f2402480e50766064c79780c904e246aa304c3ed1f3d17a603982fd0352029c2f481ef0c1204b436788cd105a0ab41d28f2d1f321a4415286c28d9f0bf4366c8210d8701241b4817523591a4606487ac8c1307bc03982fd009e048c00e801101c2182472f8f2d1f32032413880290bb6068c33982a906be0b1c1648369028e404c4f182390c5e1a9a339c049270118260679181076517a6067807305fa06a40538f3d202e011406481bd074a17a40968fab050200a407280590f8a23643fd882902ee064409845e9809e048c7d58281005203841d281bd0192011403985db032205dc9b987fe8bb7033c0ef41a9814e0fa480f81a920fd16de0278155024506a684e830703de05bc0278155223e048c0c880e10765069e0d48775034d164e25a83d48a8b160c3a944cb899606540c98f5c89973db40cb8f9e88ff01cc1d282ad1062225c3eb83b3000201f223cc2a91062225c3eb918100f911d60c8911e876701cc0de83a50766) (q (ReplayFast.packedGroup 6 0xbe40538541087e3db416582a91d0a1f5c7b684cb106e3e7a21fc1ef05f210fc78a82cb05523a143eb8f150eaa20dc78e443f81aa1e24459843f10760b2c7c388a303ce17140d7876f078e16542738a410726273a457c0d5009a22ba451c0d51146079a41dc1ef05f20aa4416924710760d9412148b382aa22d416588b2916b222c7b048b383de0be41548e850fae222c7c88f61116300bc0cb807c915f485c32c865d1f123e04454c31f00b5228e06a804d0e1a3e2426a886e9077079c4d985c5035e0f0c41d86a48f131e241784837805e01f23c4c1ef058e20dc06a804d0792447c44588a920011b1e3bb87890d4a137451e4541815e07bc05385411e5e033401c86c7106e0b1c164925d012a40ec2e581ab0ede0f1c451806b046204d40fc88ab884e44ea451c4dd139e0e4c8a88a40906f0be48f682a88d8f00e4066883724ba02542e581ab07860f1c194804d03de012417c807310820aa4363882d1d0a2cf492391af037e0d9482f83e10f1a1a9493e48379f3e218c81d81ef00720334026804905f201cc16382eb10820aa44168e85248e090c3638837167a024c0df81bb0356417c7ed85c50b7e44a482c865d20c120de1b280e5019a013473a8e770d8e2cf40df81bb20be3f6c41b87770b8616f4254912920aa416401a83f50f5d20de3c5912b07c11b1e25686c7017a0c7c831470b91163f6a2a0c0af014e150478e82cd0e151e2618f878907c51c2e4318f350fde37d436781ef05f20aa4416921d248e20dc121833106ca228c0d2877710f61c2c7ab48a38fde37d436780cf05ad1fbe01f80cf05d6068c0484541819e029c05780390fde0b1c92e80950322068c0d2854101ca228c0aa815b11163ffc0f7804900e612947fd80350a2e041c3f287a707ea11747fe48a98e1a06a480148a38072033c22944438cba110a450c01d218a08e244cce471c8a1dda44bc2930f7515062a08155112b3e44445c36d1103179448d87c88a8338b4717804d019e3f1c440877703ce1e8430f87a30a823f0a440c70d1f92133c437c31f017920ee18f83de8fdf02bc0f782f9055220b490e9247106e090c198836d0072033c039870f1df640040aa87b9223e0bf40d190c48ea705dc395c36507460f7a0abc1ed00560aa49438058815f02bc0ab45e9806207b423fc07d25520aa20abc3ef207d0526163819124b902be17c80a7015e3dcc16580c50292055c13380d51f56065c072802f00fa1f543e887e923d2481415481ed20d200ec3dc91c91fce04b41c0c7c9070204120a4cf73018a0b2c17c8fab032e00bc03e87d50fae48fc41d833102923cf4201c14700b1052606a804d0e55048e0a48824815f048c057415785023cf2057c0af06ca029c74f8e9d05f23eac072886320d217a4096815701923cf42338155211e3f9c3e487f10546487419382a90006100c0c881070a2e05ba201c0cf08fe49720abc12d007e03941b280cf05f201cc3398f3d005201643e287c723aa0a8c3e48fe7009e047c08d8157211e100c0d280930b860792201c03f025a3a7c74e87530322068c0ed81072256144c28b90870eee100401191210a2216cc3c5915e8803100c200872e8ea700fc0678e9f1d3a11fc0484673825a0d940aa8fe7008e06ec33987c88bd3033c74f85e88d9b119c84745418e9e29021afc0590a821f22057c0af1e7a0a040578f3d014e1b347d59069007e032406780e50052051c02c87c70f9a0a8c41d835f10de064408387ef1fce013c0ab908f0a2e421c3a982c724c121ee18f878907c91d4e17c875290e71e6488b486f8f8a481401f80cf1d3e3a7417c8091012604c417583a307c207943ce910086bf033c2ed819103461fbc7f3812922560d7c0f347ef8052051c06480590f8e0a8c07281050f8a47540dd837f02211b364318faa86bf0f7c1f0831f05ab1e742f9878e815f048c0538e9f1d3a3eac072804d019e0be43668191034606944338fe7037604cc05780a308ce423c849835f0fde044c29a82d48fdf1fc43fb91c70fde05dc1d183df07c20c7c435c7790daa4252433c0cf02aa44ac3bb81e70f3a0f82432c0cf0eee18840f3486385f20b2442fc033040d1b3674f8e9d1f5600e406782f924ba024c16384a5210e00d4103906908ff0bac16bc61b03c9081e0f683590552082c40c882c82df118c84340a785ae05bc053901f213a081c7bb446d85a611fa103d0b103de3ecc0bec19710c5029e0538207213d029e16b82fb02de0034053836503de05f47b382cb08da0aa20bec1ef05f605f4236c82d248e09bc1214289a48e17920bec2ad05520e941658f7a82df0b5c0b7817d21621b3480f4137826e1f220bec17d10bd09c6163823082fb0b5c0b7800d014e0d941448f4904e217948d487cd02fa3eda144c36502ea07bc17d85e5103e46a490e87cd055a0e947968f9902fb051c348416f82fa0a240b790b0851305f416b800d014e0d94144904307da427a144c46d05124092236c26f08d9218e07283b288db07bc17d85e5103e487415683a508d905f601c82d7001a029c1b2817d2162407c84e8303074a07bc156882d248e090c13387b906e905f60be885f87d2427a42dc2fb01462166231845d214642ac85283f50cba092442bd2090881214e28b89c082fb0b5c01c800d014e0d940be87b902aa00e406681ef05f6099c2f2881f243a) (ReplayFast.packedGroup 6 0x3acc75880cf03e602ac0df90a908ea42b47d780290d221f143e391cb1042090412486550cbe42942648551080f103c16bc409080e1cba120d01b01ca033c13780711d663ac417d847f20da1fbc12086d90ef2443425f861905ae0d562df83548483012432a82410cbe1eac85283f3099211e223fc36706de1f6c151804903d60d6410782450f56042431284150cbe13dc1fd87d288eb0c7c88e432f8c5e1a9a194c0710092009401f804100b23ebc83690a30f8e03940f5835905461f6c3d58109082a083a0f9c0cf05f609bc1048feb009e01c40248faf01ca1a443e28017104a12b405e831f215a12e425b90a9214a18642a8861f0bf907c605380af00c2406c0f881f3037e06ec8548feb20363dd406a826f05f63ebc0728197005e42ac23a8365065e092440f8827244e0a8c3fa807d020a0ca423f465b88ce429a23fc3930d1911d6855815501aa3acc75885b7025203ac2a3872f214e45bc197874f147e18d451d447386b201f408287e90fa907ce03081f11eea02bc80d80a7079611cc0aa8feb03e63eba239c061015e119c22e90a7214a42ac3a7865d22de28fc51d86350cdd0cbe85582fd809a196432e90ad115242920f9c02f032e039413782fb06da1f243f887f70546471c8d48105020e05e40bb8243049242ac1ab84f5075207cc32d86c283e3029c057806104de406c7598eb105f600e40c681f103763fac0aa87b90526035423941f19f5e039406a807100920f2c17e82430492000c0f981f1065e4b5c90682a3238e47a40888feb02aa176c0c890ab02f205dc083865b075213d4361432f809a12b405e831f215a196485542fd81aa01348d48b3d095a02f418f90ad059b117425b90a4831b3ac4759836506da3fac0aa85db034606944334061815e0bec0f7818d05960aa4416924700c209bc1c485e480c302bc0f782fb031a0b2c154882d248e48fc062807700c209bc2f283ef06da40347e98f99065e00bc796847508fd0636030818d1f32051c0a58f2d08ce40ba0c6c3ef00c23d9c80680af014e063479681ef05f63e6434887c5240a0b34154418d831a033c1378e5f1cc201cc01c8f9910c6404c3f782fd04de218c80987ef0072033c72f8e6103de0bec071836d03861794818881f1046487489382a9022a0b1c2978091034a186c25f87570c050636067826f1cbe39847cc886320261b1c0648f2d031a3f4c0aa84728d8f3e64067826f00e60bec02486c71e5a1a443e291cb104a179490b84ad06da3f4c02780bd063e40d432c90328d8f09bc7cc886320261fbc01f80cf1cbe3984039818d05fb3f4c0aa87b90bb60694862912b05fa0b1c19486c70129063617d836d031922ce87084b921b911be3c6846e915f0db43e445e9859e17a223fc2cb08fd02be80b80af20f9187e30f81e49147448411a42c987ea0b223d9c65d10811c8605e831f21811b3e32c865d218222a485c46c390361c82237c31f0e050c9e0a886ce80c30fbc03042c988de1eca030c0af04de02bc0f782f9064e032403082c91eda0b2c01382a9105a48fc361805885930374164443f83de10fa197c0c90d2201640138f5c85930c9c05782c9059a0cba23cc551081d0cbe096832e8593018419380af03de11e47ae82c906ca17948d487cd11321a42164c0af03de0c9c23c806111320b2223cc0c905f201cc165802708f122660a38f5c8593029c0f381df0b8a06bc1e183c707be0c7c35289e306fe2732030c32700c21b0c164461f8b3e187a361c1471f3d187e0c88178887f472c902832b84861cac15642a782ee0a9c15642c980c20c9c164903b007e02bc0f782f91f3e039434880290f8a1f1c8e592050546090c15482c7087e06441854061864e02bc0538061028e04b406780051c5a054c44c8fc31f4e1fbc2ed81a503ce187c3bb4061819201848d487cd26650186195803f019e07bc17c8243242e0d9403087c50f8e481415182a9055a0b1c1d1809107be064418f86c31f9219647e3432b859a0caa361c0e5005210fe1bf8104865f07bc17c86c305510b2606482f90592055a195c0c903de0be40ab82a91f4e20b491f8690864f02bc193843f03de0be4197832b1e290cbe233832f05963e0c0a58f5c86570b2c195443f864e10fc4518f2e90af0fd432e8857242d228e233905d02963e7a44cc1ef05f20b241954289851220b2436c3e110770f7c18f878e8d9f437c32e90d4887f033c193812d087e150678e814b24663d42229c31f017a12b42668b3d037e3d4a21fc0cf025a02bc01c8453065f07bc17c832b855220b4923838904850c9e05782f9014e10fc05180c5064e3db478a8f87115e118c4138f7f08ba21b47c0865d07ea1102193c43f014602fc05782f9014e0c9c797804d065e210490b832b104e1fec36981a920c50cbe830865d08ba4162193c327014e02bc2a0883b0fde37d436780a3013e02fc0f782f9055220b44178833248e08cc3fd824306ca3c74072832f05ae06440bb83a307c20f7c3bc831f112f1b547ab44738fde11ca41dcf1d10c63cd23c4c4bd081d150619380a7017e02bc0f782f910820aa4416924704860d942a087ef0f12055441d81a51116391c72290010eee196443d90029077055401c809303ca129c310888b11311e2602680bf065e079c27390fd147a0c7c3524541912e05544458fe110c63e4221fc0af03de)))) (q (q (ReplayFast.packedGroup 6 0x394014813105561ffa0adc03f05ce08c2098c3a5037a05da084c00f01a2018479e907d202e0644952906900560b44841831103ca181c08480a1013e028c09d86190c3a4224848908f0a62017c3e29205111e056c0984109805607b402280591f561f1c3ed82a30f8a01c407283590f4e082c1078109058e105414f42d19e7a4a94834802b01a20c0c1d28131105a0aae91f805e853f0244020908684e344ac1f14061801e035c03082d11ee6405c138903f032a099c06183eb21060c447d580e5005e11cc3ea87e9071e0412138cf7304ce035c83e8fab01ca00bc0cb827121060c441a08349058e1c1c14f906900761ee47f381bb05561f543ff88b700fa05dc05080a307460f8c38a886a855703943f491e9070109c60cb802f01ca0c0c1d281bd02fa05dc0f481ed0ffe200c83487e91d0a00ec08282ab06a609c2168c061001e0b44207829f20d10b46168861fa07e0fac84144d585ce025425ac4dd06950b46007806104ce00e480b907d0f720a7c83487ef081e420c1ba83b9252a0e940ac83130d4a321a14fc27f21250186007907d202e018481f83eb21060b447b98195053e41a401d828f0622035c0d38a51068211fe17286a703f218bc862823688e74ba403e429f8186065414f85e885a3003c80b907d00c240fc1f582d12105029618880a485a3103c83482fb05a20a7e7d581ed01ca00cc1ac80af0fca1fb400b87e70e460a7c105440f86220782168cfab00660b4410342fb83263eaa0adc1710bc50526154921d236a4b5a091c2c7012a13741a340a78aee13fc3de4061801e035c026907d202e018418881491ee6029c0ad81551fce3eac09180a102de41a4106c28f069207c626b80bc82df00bc0f84123832e00bc073908f0622035c0268123060a42540b79069051e0d243899093222e1d3c5ab81758dbe02f20b7c02f059e11ca091c1bb008e0c4406b80710bd241a41478341058e01f409187d0814f035c01e81df20d206440f68031059e05bc05080a7055105be167803103da01f43ea881904160d647d541498622035c74f90171d3a05bc0aa8fe71f5606ec0738149014205d483481e1851e4a520bac31101ae07b40198207058e49741a3819103460694153877707461e6c1f14149809a02f40a48305098242520a4d01702aa3f9c07381bb008e013405e84ad00e206dc3398b3d04660f7c74283a3029204c20b7c04d01ae02f426a81e680c341f480b800f21060e940308f7302de41a4147803b0f723eac1ba8159032e2b7c52583c3077105be1d2830303da00c416782ad014f20b440c820d212619140b74061a02e420c0de907d074a003c05381551fce05647d580e7022201843f89069238e4a940a4c19102ed029e83e90172106003c01e90691f5601860f6830301ca00cc1d98149040d003e0538061001e05d47a181471f6505d683f840f213a05d482381451f6505d606a817503c241fa11dc7fb104d05d602682fa801f018480f8071213a41fc1808049014e003c7a1817511163fbc027823b208e06cc06384b51eee009c02c87c5104a10fc059847e896b031c0d9804f00e20c0402493330f8a2094069847f88fe12d485c423b847642722edd1cb242d08ee4458fef009e0c0411d80bf096a42e42c990c10cbe485c8d487cd1f6616de014805e8b27013c0d444b58602115485f90b70d9e00b41ead21706cf0a9402f423b91163fbc02781ef00e20c0402493330f8a1f1c8e592270546179490b836f06ce3ecc07280290f4e18a411d8f77032e041c03f84f708261f4c1fd865d217d08ee06786cf217d003e030907f081e0184007907f213a029c1ea823a88ff12b425b8720847741fc80f9047036601c418081ef217e117485c865d242e08ec40f84b7096a487486090bd055a0c7c3c683a307c511e69138810801f018483f800f081f09d485f400f80c2427483f800f07ab028c0f0c46303c242da0f8c2cf040d0786180845d217e215c85c400f80c2427483f901f11163fbc05381ef00e20c040f08f7707aa07c40df90bd217e103c1b285e5103e209c8d49227054648743fa82ad02d605cc7d98049005e003c083807f07e6144c24b8413216e119422c8437217642e4320874f0cba1a2a207d0bf02aa0354026907f0252151c2a884750d9e42ec8b786710e9e28ea1eac03b1f6641bc1aac1970bd107c606a804d00e20c0402481f106ca17948d48b3d05f712b405e831f08ba430425b90b883e3035402681ef00e20c0402485b701c23ecc0cb802f217e1b3c90b881f244e0a8c3d5807f020e118c20990b683c3018484e907f203e222c7f781551d863b142ed81a3034a2192057c033013b0d640824061814e02bc03081f1013a06367a081471f5d01763e2805c813b027482181451f5d0276137809d018a06347ba409d84de406c17d81e1015606ec7f5809d10b10786096826f05f6103c7f5809d21560f5406a901b00e23acc32e8851095a164c25b90a9215a18643c681e106aa443204ec0d5025a0d940948faf02960274853440f8282196a0f9cfaf0296196a0f8c06103e20fbc82141f1815e018413780a703e203140648f751e8206360c6885a83e302bc030901b03e207cc2078f7488df1334237440f84de3d0401380590f8e489c7d78409832e090603f86bb00f907ce03080af05f6406c13781f11e8208247f5804f014e) (q (ReplayFast.packedGroup 6 0x1b6603b831106021b640aa911f03ce064425a85c50bd21d4c1338341079206ba3a9c03d009a0c4405e84ad0bea0cac0df90748db30c4418081ef0db2099c1a082c7055220b474291e90fae22c4390c8af1f211b661888301087e1f4434585e907723f8414783411f220b1c41b468b832e22520acc1590d161a440ac868b1eda1b3e0d9861e8d8f1b74352468b809a0c4418081ef00e6012405e84ad0d8e099c34581b3167a3a1497482a88d8f013430f81b3037e029482f469184ea3e1a345c40f0ce709ac81d465b84d63f8230fc04d0bb70c44239c0bd095a0caa0acc04d062205640aa911f007a079c2398f71096a09ac05e84ad0bea0cac0df8f84896b0f8c1e1912a88e705540f3911f032200f40268311060207bc0d187bb017a099c256843f0fca0cac0df846d06ca1794895881f07c648742fa82ad1f8a05cc057907488db44ac1ef432b860207bc0398049241a2cf49238e85065505668dc8311060205640c883b91ec239141388f911fc203941358445815e105621f87e487730c4418081ef0376039c15383a307be0d9444083b90f910566188830102b23d847c892a524ba3f84163826b10bd056618081ef009206ec0ac88b5115e0ee613387f1068248740f0c2c705510566026807302b1009600780df0006003c01290251e5a07841d0c3eb2019078618081e1032203847b383b90bd23f4c8098155007903860c880391f320da41dc8fd302aa1ee401e8267202617948198359103e208c15187e1015e0e84070874f024a079c2be902e83c30c040f782d11ece0ee47e98155007a404c16781e087730dc40e08f9901c604443fb91a90bca0b4e13a903285a30c040f792a524ba404c16381e184d60aa41b48288804b000c0f7800f004a07841c082d108da3d22168c3010bd201dc1689071051e00ec0d3815b060217a48388a5108fe0b4c52342d183de05f4168438180ee132a0f0c1ef02f607847a4817d1e39078618085e903c241c4147803b0f720a320f0c1ef02fa01e47c88155007a3e9a0bdc0770322065c3aa80ad9f6e0c040f783a5055a20b48f4813f223e3e42012c003060207bc0398049001e0094056809d03c23d2479783a500f211141568f2503ae20bc90e804f0c0e08cc96b817b095a167c2e98f53225202f47a68313096e3d5a0f0c1e11ef60fac7b641e1800607840074321a35246d459e41e185f60c040f78fb701ca0c84868831303c20aa41638715068d078641687e9015e07848384321813a0bec7db80e50642413401c830103de01cc024838105520b1c04a84b5053f0c04133828f053d0e06417921d04661f7c96b817903ae12e425b859f0c0e433489490c886430bec146c28d1fe90c16189929485f707bc1d980e505a30fac7cf40ad804a000c0f780ad05573d241d980e51e3902b6012800303de02b47bd83b301ca3d72056c04d004a000c18081ef00e601240078039055602b40d181311f6e04dc41682a9058e0b447fa8155017a00f4256835d20e248341ac81bf139a433426686a485a3222c13383408557003c01c802500060c04189813121a23edc072828d1fea05543dc803d04ce0a7e83890cf015e19642ed87e4851b222c0adc275219d04de07287e923d202bc0169071051e1ee2098c30103de0e941d98079055a03944168f91248e04dc3dc402580060094098815b1e920fac797415b8996013404e8191060207bc039804902b349740a4c2c7029104de13383690bc904c6012819100060c040f78073009202b47a483a5037a0ab4416921d23d24b5c09f84ad1e4a042602780bc815b000c18081ef001e02b47bd83a5055a20b48f4813f223e3d82056c30103de4a9492e82c7055220b48f49247223e00b409f81591fc209ac2f2402d915e3fd2012c1910006003c189802d004a3d2478a83a5254a018479a82e906660ee4352826b15f9009604e8313060207bc0398049004a3dec7c483a5055a487496b84b708ba3e02012c09d0626064403992a524ba009416382e9066a0ccc22e82a907721a94231921d0ca64b5c05683a521a212dc86440ad9a0a2bf46778cf703a21a0c830409d837a06cc82640618322497479781931e3900b60078313060207bc039804903ca18640168f491eae3d4c1d281bd097211da016c00f0626079431086190f2a001c18080730092447c1ba80251ef63e247c28f61074a056405684b9051a0c82012c03909b6024a001d07d00c2000c7b990171e7a00940608027005a1f1c91382d300f900b60608027261100960cb8faa801318640f2400380c23cf4007800304ce0024188827d252a41a2004c61f005a000c133800f00c23cf474f907d202e3a747d580290012420c13880248013039400483b30fca07a40f6810520d20d4c0ad402d8006003c0308f3d03224a94012c27d20d1000e00780d100c23cf480b907d013a40fc06382fb0002420c1888003004a00ac0169069210e0b9c9304003818e06cc022807100b21f1491f91d5002e000c7f380e70ea604da001c04f017a12b490683050b264252000c0090f8a01640008003076500261d28303002e481409880090559027600780d100c23cf474f907d202e3a74084829f21060c441389069005602740508fab040e0b1c14b834084e30c4406892a50fde0b9c0d283470eee1e6c138409d80b21f1c1518fab01ca027214fcf3d1f56) (ReplayFast.packedGroup 6 0x1e68dc817d004a3e42016c04d062202f401c81e509a2024a003c00303de000404d80a1017e003c01682ab000e01e417d8fb701ca04c4838826b015d04c601c828f09a902be01c81ef009200cc10380af058e1f9404a87a7094a431c22e83f5219101e601880e507663dec061904c80633e7c0618f5c800f000c0f7800f000202fc050802d0556001c03c803102aa00f408c817b01ca0ecc1359070823301fc7db8f7b02de41c203fc1ef048100c6018828c80f307bc01c81311daa3edc0728137105a0aa4163925d034a068c0ad888b1fea1ee414f8118806307bc03c807e805b0644018802d09964a940bd81930ce505ee1358fa6805b00c4133819103de05ec01682fd1e2a3dec3dc826b0076027217ec267254a02b41358f34815b00e43dc402d83de0bf405681ef254a497416382a9105a47a4016813f0cb502b67bd80ad1ec10bf60f78f491e4a02b61d2813f19460ab2018c1910512016c0bd8031051e00ec95287b91169016e0f78241015900c6144819102f600c488f805a851307bc7a48241874a0da414482ac80b71d5c02d88b500664974107c2c7040d055e7ed81931f2102b67db81932099016e7a48f2506e22202018c0ad1e390006001800f000200c40ab805a84131ba43c741579f5e09cc80d802900b21f1c9138157041209047ba4209a03609cc01480590f8e0a8c0ab802520da1f148ea88af1fd648fc18880711d663ac402480d1254a0b9c1388109208612b40d9920d06120d1c25a86e92159055e139802900b21f1c3ed8191032e3dd40688329254a024483682c703d6499a02dc0310002406c001800f2156427c7d7830704e60da41048feb037a01c4024802900b21f143e391cb104a489c12484ad0cb242b4189805b08123dd202dc04f01a202f2018c0010006003c0ab82cd06223d0406b901b00b63dd40188341041e0bf4179803d0076406c7ba820f058e3ebc23f802f14a201f40d387d502aa47a44578fea85fb1dbc1e483c514920e4c8a88a54841f065c7d7403186220a3c83690ab1f5e00c40f580d706b2065c01287ed0fce1fac105820f058e19141a390a30e0e119422c90a7214a1d3c32e868c80b73d04207831101ae406c855805b036606ec82182fd1fd5016e7a0840f20da0c4406b805b02120c847d784ad03d60c44038804901ca00cc1ac80af0fca1fb400b88250fce05dc184820b074642b416383e30dd20d1a17ec10920da05540ef81e7034612d47d7835d05fa1e742fa83590f1e1bdc4e543218322447c82181931f5d016e7a090ab081e41b40f5831101ae01347f5836d115e1fdc8d48243048e0c2432e90ad00b642920abc0010006055c166c2752155055e000909f001e3d0406b901b00060da40ab832120da0a3c1a082cd070300f401d828f02aa0dd423f8aee86430da40de830701ae0134038804903d60c8412141578002427c001800f06d2406c18990ad02ae41b411d82cd87d6410a11dc03b051e1ee41ba86a515dd055e0de830700e201240f5824323520b3459e402581ca02ba000c003001e00940ab800082fb1d5c722827082af09cc18081570f8a07bc90282ad0746472c2f2836502e70c441ef415784e64cca0a4c26d04ce09dc94a9076800300940008003204a09cc1b485e523521f3402c80291f3102ae3ce85f30f25000600780df004a000c1398000813b3dc40be8fa680ff3d840be8f9080030094001830103de01cc024800f000206f404e8f7b004e01643e287c72396481491382a30bca485c1568747074e05ac0b9807f0f4e3edc314810709ee104c3e983fb0cba433a04ec1bd1daa02740df80ab000a0c040f78073009205247db80e5005201643e287c72396481441087a70546179490b82ad055218a43a383a702d6041c27b88c311c602bc83892a50fde1ad40d291650daa04660dc90d08003003c00180250002055c08c41b986260d1c38987768233013c18081ef00e601247db80e5005201643e291cb104a1e9c90b84ad07e610ec05e90c9062604648688551097243320abc30103de0e9430482ac80030c040f781b91fea0e9400082ad032220b491f931100b23f84013815683730c041044157a54a3d820a4c2c705ce055c83840258006003c01281491e5a0b4c06b804d06220c040f78381015606e41a08349058e1c1c154882d1066491c3fd85e506ca0f943bc86d5017a1ba481a41b984763f4c1c080ab01ae0c4418081ef051e40cc2ed900d037240c422985e5242e0d9432c83e50f1a40d22edd013009a055488f81e7032212d43ce85e91ece068c05e8f9906ba17d41ac89cd08e71bcc3c7423b85a6035c18081ef070202ac0e190310476114e188881f104e48743fd82ad05520e8c16383e3068e1de43c687070daa40d21c0c0d70c3d08ee1b685e48293037c0a48159029208ec79781b307023c9402785da847705240ac81491eaa052423981bf1ea60c0418883811e4a07bc0278073009208ec3838347058e0aa44208e850cb2114c7ab423b860218640f284b50ef21e347ab86590da208ec90b4473862205241c08f25009e11ca1c0c88b02b309d47aa414986220c040ac80770db20e042f486cf029206cc3a9414984ce0c0402681ef00e601240a483408d9f0c441a286cf20750d16026828f0076069c05e8a5108fe0d1436f86a48f9318bc89d475791163f823a9c27520c1))) (q (ReplayFast.packedGroup 6 0x40ba015c00f004a001c015800080ff079c30e807f02a6432a03fc27300fd01761e491130e2a1e3a015c0db060204b4015831103be079c25a85c5020a22640d7802707920d04133843f00b904160168311021212b42fa8105037e051c7e2410586220524195402d827a051c7c8402b860200ac0a38fb6804b0004016802501ad03862e4877681af3cbc0a28f1c804b001c000800f004a031e806846702a240ba056cf6d2076418482c82cf0f6501e603f90cb02a24132012c12d007a0c04012831100f2016e096803d01ae00e43dd826708ba119c091830103de0aa4420882d064e206402d407f860201fa03cc4cb00f217a47d38145207501e67ae81451ed9016e81d91b31f3d0096180812d004a1eec133807900b60bec0a2904c805b001c000800f01b604b401685408147052c7a8402d805a02767cc8467029640ba016c12d007a036c0168191013a0c440f3804d21f9027618081ef025a00943dd846704ce026e03c80e5076601860a590ca80930c041cc8288805b036c0ef4025860204640bd80171ef60d54838401783de09ac04e40078002001c79e81471f55001e00080071f56003c000812d01ae079c30e814b211d001e81f81510d9900161e3835c800701cc18183a508ed00060078003000202fc0508005000e3d0406380c120863dd47598eb11f5e00a400b906d254a0b9c13887ef034a427c03081b904ce42b4855865906d20d9c12440179f5e00a40f5826d002e0c4409d90a52156197402f82a50489005e13681eb1f5e00a484f836906ce090a003c0050002026c04f80a1017e000c00780072086030c7ba9043203601247d7813101ca064c83681eb006600943f2801723961e9c391817909fa09ac0f58243048a18a41a7836906de1b0c1d440078006000405f8005000e3dd4166804d2036027c050800f1f5e065c01683110146083483640a381ca07ac01287e5002e472c0bb872b048500b6002901b000e3dd47d78197005e000405080bf0006003c0168feb223e05540f3803d08c6171430e906d214606bc853852d06b20f1c429402da13e03941b8813f0fe21fdc15191a9020a090c1a981e903d641b4147803b070208c2003c00f0006000400282cd203602847d7802d0622103c83681eb00660d640038191034600943f291cb04860d94236400783d6447c92e8feb058e001c457402da13e0da47d7802d0322028c83681eb004a090c8e587e481470a3c182823a805b447c952925d1fd641b4163813f03d600cc1ac800784161f9c3fb400580020284001800f000e00147cc82730052028c188802c81474094014836906ce179202ac37101c6179448d8110800b000400380c10142000c007800500aa09dc7c340559eba00ac7bd8311005200b621f87c500bd00ae139807e800b00040038003001e00b41398311018e07bc04d80a1017e01240028f9f01ca00a438585930276418c82c865f242e210440f82c70f560fd482a804124c1001618880a1087e1f142db80051c5a09c47d3802b00bd00b60008007018e000c0f7809f0142003c016904d1f3e0e940728029055a0a9c4168191247e4a9481d826d00bd00b6003800304e600040038005014202fc001800f00f200a403f8ed5005a028c01f9071040e0b1c030805481473b5405080bf00c24a94048820f20e1015604b84db03c900b60148ed5000a015414b90cf254a0b9c3f7802d034a1ddc38b834680f307bc1208fb680c306940d187770c361c5c1a4834b0176023c277402d8626434432c83d4800f000404f80a10006003c0038f2d005a3d9c061900d05a63e640b7807920260db4147803b0f723f4a016c02d204a028405f8f99081e404c01980390622013405e826b00c2081a016c09f01423e640168f67018640341b482d300f305bc2f2901310460a3c01d91270f723f4c0718110805b02fc1d080e105a1001e0008003001e00b40034061858e055a016c31103de027c050802d00f23c743aa80e5054e0e8c1ef83e306ca1de4030924702b2179203cc311014202fc03c84cb006202141a280a3018604dc7b840a39eda05bc81d40858ea6030c3484079862207bc05180a1017e01e40aa911f007a079c25a85c50ef206bc1e483c322260d041ef870704ce0d942f2881f104e48743fd82a90daa02147c482cf20f10216374810880f30c440f7809b014202fc024807904ce0d0416382a9105a3a143f491e90fae1c8407280ad032e00bc1dc81070f5e021420984631ff502b64578f6080f3013418880a1017e22d434583b91f2205bc1068fe0805b0c4405180a1017e00b40ac888b1e4a164c09d8f571e9a197c90b8841104e1fec35a86d280c3028c05080bf105a22dc15482c7068e1c1c38a8896805b0c4405080bf005a018413387bb08ce058408484d70691018605f80a1005a0c440f78079021201842c9813b02b60b1c1548841105a20bc92382330bca0d941ef83a30e4602b20adc0390622055e04a84d3068d04de20a8024815b3f2432f8fbc80c30c447cf840f01ca40ec0198207058e01842224079813602fc098875700f207bc024846308ba222c7c88ffd1ff600940728033059101e64458156805b0c440168191077201e413380ad252a196a03cc02d03220ee40d18311096a013405e81ef087e1f9403c815508da079c1b285f50f3a02be2f2878f103e1ba490e81e1068d) (q (ReplayFast.packedGroup 6 0x1dda40fd13b10331cb4295481786e2210a401c5e30fe61fe23ffc053009e1cb42ae43018602485a3fdc62d0c9d1fbe39685588fdb009c8e947eb8e721dfa3f4c4870d4112d60dd84b48fcf02c409681e70c211f960e3815c8fc30f2c1b34611809e013430847df89e61462334c0b900a6013c30186690c0114d6029804f009a3d6479485351e9d00b6016916e8cd3141c2ac4611829a18440a281391e2d1846027814d009a3c840998f18829b05340a3813d1f1900b61a287df0f5a02e42c186030b1e157c027804d0fc21f5c016893312b6250c4a3866909e6071c30847e1817202dc02980510caa1c0c32cc6592132423432b909a8cb31f8486c865921b51f8632e865f21d11f7e2cd87de805b02e405b805300a2454433786710f3e00b23efc7d711e223e43d688fd0abe0f448b287d391d2204c3054749903a23aa1eac3c907a9184630887d30e911d4e02980510dc619c2395c72b0ea51f6e028804f07b20df23ebc051009e0dea3eac62d0cdd1f4e8a5889a8fa31cb410047cd87820eda00dc0150036008487985288f8f218443842098f3608223e0c987072625da3ddc6ef0c6a19aa251c4a3032f0ffc246417981ca065c0bc47b98786441a015c1c101c604cc01547b38a121ebe206872e84970c0412540498b7a120402447ab87320e4456d47898eae1cba3adc57d087e43f23abc4c70d321034247475582d20eaa3a9c8ed11e60404477472b8e5623fc07e89028e5703ec07c891e8e471b8c3c747218e761d4238bc4ff0e5d1c2e3c484688db3163c3de46d78e721d42168c62f065e0b4435046d5890e12aa369c62d22751b4631782b10d451b3e1e4808f05e11b3620e842d0045015e00880568d871634164469180820262346c06b05351a2e8a5853a8ce70fe48dd4669821e3f7c0a68f288aff15fc88b465b80d6058a322c5910a4d18860358585089e11a230fc06b02c915d62e085750489187640b887c8b5b074482945878b0e445a2ccc5990b59186e7dc81971ef916662cc8f9d032e3daa304c74f205516b62d690088bd317cc31145e58baa16922edc5070b6916de3e0851a8b5b3e5c0cc8f648b33064c0ca8f5a8a83065c7b744fd862a07ec12f44f783fe1cba271c88709ab227430644cb80e60be459e44b9859a0f2404944b781be13ba25ac0e708250b7606882dd012912b639f878088ff0c3416c847983ee0af2137c26f1e8e09cc840447781aa00ec8e4426f850609bc1408f3e88db237c4674453888e008a21fc04f087d067e283819e888b38842d2443f80a6156a21dc66904c901f6965807c882b0c5c05e4413808e2d62207c043004510263ce878e87f718dc39743f3896e195c220434b87620c5c1ef4343869602cc1a143d58b96023c0d843b987720f5456d868318cd0f56343868115a50ee663b8ad90d0a31921d9c5990eb50dae1b58fe8875f13cc2b0851a86cf13cc1b343a78bae0e861a883818c1a0dbe40988e886cf15841a8851b10f223921acc3d122c90d562e08524868b1e7c8a8432b8a0e16c2194c62f11550c9e1e58350864310942964309a276104428c43058a4a0bf6396913a85f714043de42df862e0f92169c5010a490b4618c82de859f1cc43cf8776859b034c04a42c98b76140429342ad890e003a155c5d706a20fac30642a9884a14aa153c18322550a8e280852a853f08ac1ae428f844a0d82146c429051313fc2944277885214b2138c7a30eed09b60358166848b13fc2934241885e194211dc11f06f108ce15b83ba841f18bc350420d879e0eb2105c5bd090e16ba103c5bf033d07ce318913a83c3047c2c2855683bb21dc0dcc5d7034b227430541a3823e15ec2ab419f830616c20cec42922750636319802282fb459c444417b8c6618c40114177913a184a0b7c56d0362071c309415b8a0216ba0acc7330eed055e19a930682a30f043bb41498dd602f209fc1dd017904ee080819e826f138c05e413188aa1492091d2351009046615b86a2820b18bc32740d7856e0ed2063c34d075d02be0e8819c815b13b405e40a389ea169a04ec31707620f9a04dc0cf017902160088230810316f42da407f810206ec03f408181023f440e19028810307040de81c51fad002606e800880ff06fc0de8ff880f3037404040618c6a1a8202ec0390125016e189871509821bfa024c5f70a0e16ba01ec0e9030d00c62d690f6805b18d4380402b86d60442012c07d08f2075a00bc72f2242008c3188238801f141c2dc85eb0b5d001e0c3818b01da16ba000c001000e07cc0c640078002003c0038025017e005c082802b028e3e62015c12d005a01fc02783110b2602940ef81e7096a18843c740178002005c01580c71e5900ae00b8025000e0004007812d01ae00f422e8467005600c40428145015900ae09687bb00b6099c1888078802f000400b809d1e59005e01280bf000e0004096800f024600ac00b831103be079c25a85c50c32188402481af015e028c78e40498622017200bc123060204b4024803d0136046400b806102f5026e015830103de04b43dd911f04ce064404d4123825a48ca057c1e70622077c25a879d060207bc3dd81a30212099c23685f506ca02ba015c02b1f8604cc7ff402b829605047c84025805600940828000820f18f436b4105828e05347cf402b804a0004096800f01b600ac0f3861d02a6) (ReplayFast.packedGroup 6 0x19aa2d4c5a90923137425d84909a7f175c3bf4d39872629fa0c6c6530c9e10cc0c645a989ba16a2240c3c30b7a12040c18cf3076e0c5c15f8d39003210520dac0e303691c9e3b183c303061c9a69cc089035d2986530835a9a5b047c2ab4d258d5e2f7268ecd0516e61ae46314d15867e0cdc05e4d1183a207344e34d098a0e154a682c6ab0d5e2dba681c37f196d34066708ce699e70f0c15345a9920616a46798ce68f5f102c3d74cff8eea0caa679c90319e533de35686af174d33ce2d48ce099df158c2b68d7499db0e2c5b04ce98d5e1ab45b247278b621c9c3bb4ce799ce1ae435b8ba299cf2f6435d8d2c99cb2fa435d8d3c99c31ab435586af173d337e5b986bb1845323601f809296b32d646468c3696b30e4c5ac4cb586fe32d266bc6770e4133561c98cca968309543374953872632fa40ec95307262d02406c33b04420bb2191c80d103a07441e083bb076a05a41e580af07e201dc19182f09997337c6e24cbf8d5a1aac6984ca98726230264cc37f192d2bf6110833b05362a7e02e82f4951b0e3c58749ed87362b222d4c5a909ba240e25d8afd091d2316366913a8f13143c0c285b08b5313741e089ed0f362a342d488c50f121aac481478999aa23122d4c79b0ec61cc4167878f0b521e22546c3d90f2527b65468507199613742028a9f13da338254fca8d0a0e332c26e840513da3352546c4dd151a2a7c35586b71a292a7e68886ad1ab92a3666584dd19320f043b18cd7059e16e4546855f22e12a3654f86ab19521adc5464ca98d561adc68e8d27197e34fa54fcca91b02371c6d68a9f197f13cc0e885d7197e1352654cca902021ab46928d1b1a660744671c5d722d1335e66584dd19ae3386355839319bf1adc69e4cd79996137466acbbf07261ab46984ccb89ba332a669c4170fbd2a165428c749997328c662cc630d6e308a462cca31189101620284c3091d32fe43b851b0a3204046548a9f082e2a32654c6ab0d5a2a2a651c6ad0d56307a64cc3c10b7e060c2d8912b0a1e102c159848f2246022c0d74c8d86fe327a5a0c38f1681321e1bf8cae990b2b6c1c38c0697cb06248954bdf871e29520a8c76302a12f563ae872e97970e4451a4bc98e361e0a5e1c60d227a1d425dfc3931b8925be2e38bbe855314042e382a89297252c2eb896e977f10c42954bbd910e06925dac38f16b52ebe1cd8aca96bf0e3c5af4b95871632e25c5c39114892e263558dca947f0e4451f4b818e621e843bb4b6b823e02a25b1c74307a21e025acc38b17ed2cf61c58bfa89a30954338413789a204da0b7c5cb11ae204c0b74b31873a272224ac4c70632125257ec40d15ef0ffc89d490b83fe242a24ac2c50042125256fc67b0e412af63968552956f109c3694aa5884e194a544c2210c9d2a1e0748188950b0f446014a8188221b4a530c71f0a3529461c58bfc9477088432949fd8e7e1b143bf49ed8b06154a4dcc0df069126b61c7837f15e125a608080fd1311259e36086cb18d9256e01189578a161cba4a9cad1073631724a8c50b024215724a7c37f194925261c7839316ad251e1cd8ad292870e6c524493d910a226a44ac89518e524ee1bf893492730f3c67d493383ee1942495c6d70ea21cf462443a18bae15841e781d10741247e1c98cfa9237158408081d102ee0eba489c10d0a75242e0fb864e91ab1aac46a490987260dfc65d490387260dfc66448f386a2310a476c433045a1942470c3931a1d237e1c98dc891bb0e4c6e648db87362b6246cc4270ca1197632e885091ab1aa46e448cd82c211940ae48cb8716298a464c1d512ed231e22d8670918b31cc460c38b180522fe602838b18ed22f62b389fc917707440cd48b987a649e445bd2b50f0122d64e8838b137522c61c988af9bb21ac46e248a98ada158462348998716247244bc38b181122561cd8ad6837b06f463186a918c906f635886ab18e100960618024800706f4001488f8a0e0782427c4bf0c0501560e080548f570e743d546d58b7a1b5238bc7350e2d213618889408bd31e742f443038606213a0a1c14310991f2e2df87ca880716ec201443b863a10ea25cc0d30971067e2df819e80db011c03645958f4216522bfc7a10afd1c8e3cd87228d371a6c8a2488b8f32454a440c315220521f6248848f0a020ffc29547cb830616ca292c4cd063202f2201c18310ad0a962cd9116849315dc29240a98b0a156a050c3bf0769027e00e8011046d01660fa826080530db409e827301c600a405081110152027c12482a500b1028601482730fee449c8d487cb049202842014871877e0eda125c4cd0f1a18020f7c1ef049521ae28385f90aa5219e2fc832a90cb1e743c94863873a0e4c4de461b975e1ad46b345418c36409a0ccc1990a82403a0a6c14d1e4e04cc78f45c18b82149a430c7450e7a1d046eb485f82963c5a173c0d105ce0d1a42dc62d0cd50c1e080836680fb009c03e424383d60c1c121405d819a017242cc1f70469215e28085b090a718e401148518e7243ec3bf484383f6450203ec0c100fa0162420c3c5053d20de31d84850d411bf60fa82648df71bec05d86fc90670adc176482f9e3e04f47c9482d8aca15a42b58d58904f171c29548258342024a209c4f50a3105de43b8176836b06d4065841289974b0c74284ca9047144439741998332064c7b448218f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f743578dc4996b32d462e4ced872633b259ec3931679390e3cd86e30e46029438c4c999932309a643cc8718a52e161c58b8497d3384c35c86ab17d1132e17c84ca9c8319dc3428b3a9c7f15c42b18a109c7306dc3f185e29c67113c33844458e8213e42ee84450f0538be1c489c687030e043c14e13802e384c6804e2b889e1342711c37f1979388651b839118d1384e2e580170ec60f0c167840388061aa435786ab17b51d263a483f0941f17542eb8a0e9bfb0e445114df587220dfc1c7898e9b6b1b2c88d4ce98b7e060c1038899913216d25cdc3911465276e1c8874786fe276a11fc6270e8e1afc11f866092db10946fc494b899e3b7a485c1831c2518062ab855909921802422c59b10e5006605a8602802f38bc00c8e370f5a005a3ffc5090a991f6e1cd8ae0824f03ac09342bf8a122f5200cc0190e96458400b40199c560afc00c8c5922c636d200cc2bf1c561f6c213890b0032005c4b68e388fb70afc3ed801712da38ca3edcb9b19ee38ac1e18ba30f3e15144a58e3318ea30cc62188450ac205a46fe81b8857f38ac15f87ff1216109c89d86330c621f6c71047ff857e1ffa47bc59d0e150afe7158ce9084e1ee44858e2300330f0c6fa913b0ca605fc31888f700320afc70d802c9c7b1ab46a04ce99c5638dc6744e33878638cc00c88452276193c0bf92d09c7714243974e39878621140bf8e33003244ec32784210a9938de1e190c48fb71f6c1e1912b02fe1ea415fc21b057e153271ac8850b490afe3eb8023057e02dc1f280a09c6708bc1ae4e2b86a638aa718c5d713f938ae00b87ad078638ac0c188449c5f060c1e188449c5b0dfc6564e2b9c562e8c1e1890b1c5a109c0f9913b0fb600641da80b707c938b6485842722761f5c00c4e2b868a005a714c37f1961389e55b8ba29297252c01642dfa2560b7c1db4e25885a194270cc1f50cdd38363cf85449c0b13142474017802e337c00b839319c921763d3885d083137f644385e49b3f113c3354cdf99d2337a693c4f50b492f160d581af019e025243ec11f06f9211643e88450c9d2ef6399862d0e5d2e6e5e286ad0d5e2e6a2f2c4f50bc91ffe3ff86ad0d5e2e723ffcd270d762f3a15cc2270ca5006631986311c19005e00c8017057217e40cf42b9884e07cc3dc80170032242c15c913b078618cc1da8e0d0f161ffa30dc61b0d521abc5d8493387160e6c562490b8b96005404684331bfd23de0bf81830c6618c48918e191c19005e00c87b90f4a109c00b487d8c6621f245acd8f09ea35622d4c38f1341120670488b4802f0f0c6fa8cf70306442c0bf85cb0e661d8c2d484ab011a44ec329872d0ffe005a00cc7b9078600640c184811bfa0064427848189021f2a44cc4c50c05006621380188fb7242c15fc2bf1c1918460278089809a058a00cccf7003207cc7128933124e1f6c44c40198b9633dc1e18e2503e637fc49980890fb6367c00c8e0503ce05a430888f511f623dc2b38bbc8033172c027804d003207cc6ff83c302ba068443e4e258f72388e26e87a49b3f25741c2892e9267172c6ff8e23011a367c70642b9926602dc15c8e0c9c470f0c39685110ca205fc4224e21924238325ded2c50ba22ef270fc9d10712301a70ec39d1385386e70d8c550ba2312270dc5d70baa30ea70cc6010ffd0afe05b82be9c2f0e744e34e159c2a271c2b58c3c9c2b15cc2b389c29c270f0c7024e118d0e19fc6364e0f89fe2f52706c3c3004605fc43e4e0b8ba2362a032c06502b938261c9837f0722279a703c5c90a5538160d581af019e079a701c3931c030dfc1c78af29bff4e8c2554dfd8f160eda6fdc3d906f1208639988209bef0ffc2474d9f8e661d8c319872e97df10bc6fb4beb97d61abc3548bee849313fc1244ba397461ab435786a9174933de2148df697b32f646cf86af178d2f663548bd8998b331435786a917d9339667b8ce48fd7175c2b387d30fd537e62e48d218b2214b25e2cbc50d7634826fbc5c9103d37d642286529be70e4c65a4df188521b4a3dcc7330f7137be0b485a69bdb0dfc1c889dc9bd70f641db4de987b20ed269dc59b22dd339e2af916e99c71cb43364cd58ac2338a5f5cddb0d6a2faa5f3c5010b7614aa43fc5d710fd124e1ff849297472f9c35986b517452f9e69d86bb17cd33166ec86b517d12f6635a8bc489231e643c7440388061ad43588bd88807370c35c8be682a305442484327a1f20c9a0a8c5a90e6a16ec662879f02a23354201890319cd335666286d90b51331626e840319aa240c6624cd5880613744818cd4880716a4201879f0b1e445a36cc5010db1379e2eb8d7e9bcb18e43974de38bba17546bd4403880612426f0c39d1395254e1cd8acc90fb44ac89983b68f1302ec1f244038b5214042dd878912a6100c6f0887d19ed37862d48953054716ec21782a2959318cc10a864e880713741c985a908062b244a9487d8a5621f421a83ff22462bf631982190c9d2b263568ce907820e6c57e8ac89ba70dfc5c34dc78b761404021852a9b5b1cc43b1872e926724cc15f4da7a27e1b5a4a4c33b05e924ce3198932912b252444a4da38726318a3dcc7630f7136761ce89d29b371b2c39f877e994709541bb495392a6328a6ccc38f1669328e26e8ca292a713744a94d818d5631a26bac39b15b935ce35c8b729adf03ec4e94d678e4a) (ReplayFast.packedGroup 6 0x24d2029c05301720144027835f86f624ea05cc59b0051014e29a80b0805302e430180b1009e01340b1802900a60d7c29ac8fb0a6600b21afc569105d014e027804d02c61f9c47a4029809e01340b1802911ea15cc4174029809e01340b1805300a2159c41788fd0a6614d486b9097200a3e5432e8028804f0304013835e925b200445d4921879a32723aac34f0ea913ee07184fb0a75242e2df890a922b060c1e183b6920f172429348f982e24b12322c5c90c890e161c2839711e1197e2c882c88cbb197c32e453391fa175c47a4531925a175c49b410f8b223c22058c10f12ba3c3448380b7016201440268299052e14cc1a3821d0a6114ce0288f0d120e013414b82990676245429986b912b114ce0878f0d120e089429947b7869a1eda29bc5bb0b5d14ce4ae853187262482087c10f00a2013c4af802d0b9e3cb44a280531fca14c47f4859b1e5223e2087c7d7125e00b42e78f2d128a257c02980510a6e14cc0878f112115257e785836d12bd3cb62c1843e92bf00b42e780b700a6013c79488f90fae1eb4497895f1e5a166c054894507ca14c41e88ff69e5b1f5c49787ad016e014c027836907ca3fca794c7d7071224ba2dbc5b70ea13c963cd91529e431b741074f1d81260bd278cc8d11e2f21dc3ef40d78782035a78ac2b701413c462cd88f89e1b0e1c785c7d7125d3c2621482d29e0b08dc121c23503d70f14862414f83d6053c12143db8f360f6a744c08f1d1139fe2df8e7e90431d7441044958d3a1252419c3c110653b562dc8ed4990b16fc6424f01877e4312169c5bb05a512d603884b49dff182c1b787829dfb0cec10e829a9df70f1410e835c9df31be48a94ef78b0217a277ace430f213bce89d8ac90d993bc61e287768b830374935458d8b1a17020a4c6e902913bbe27a80fb0a3645548ba4eed8626250271ec1d10c1934f671e8dd90d6634f271ec6a91c7911b623686d69dd717548b24ee9816602d43804ee582421fba74ac11b06f510ce145837a819b10cc15c4095819a02526f9ce9521660fbc8274a519be62942704c4811c113b8e12883e29cf71ce473d4ee18b9e188a0c7c5010a0a063a76fc4f31a09378e36d86e7058935c66f18d711b1d3b76319864e9db7008c0bf83b69d2704740774af782fe09ea430c86115ed16a62d483931d252a365468c269db308c476bc1f522f93b562f5832a84e31d8c1e182708847108c281852a9da71b6c3514ed18e3a1e0a767c387170d3b361e3817f035d3b2e3b787189d8b1d847624ec9879e0eaa642c18119093b16283872e9d870c3418986a29d3318bc3278e991d83010c89d4341a3220c441a04ebd83ee0b0a417c82f028e04cc7934085803a021275dc3ff00453ae696d800c9d6f102c2464eb5824a0dea3ffc7330e5e1ccc4ab87fe9cf7218473d4eb3823e45f4758c3791d5f0c6c12f4705863e1c1274dc62f041e1a9c0fb8e9a9d5b0e6c1c58af49c0316fc28781811c0238142da4e018b7e38042d8848f0302448a0dac075096606d2755c10906f53aa657a83cd16053a9e1e893129d4b311c751c38f16512ebe1c98bae9d430dec74fc0eb0e5d3a761c98aae9d371a9c37082bc9d3318bc35392d90c9d150e2a1872e9d2f046c0af4d75863a097a4a9c39312a535c62eb8d70958f0e4c1cd8ac683430684074815c96bf35d41c98b5e8b8b1724879852684e317141384d9d831e06ba26cc4d916c70e4c6ce48b7879e22dc1d6428396c60a0c3c04e9587d20fac8244add879e0ea250dc39115b9283e5078a1b0bba284273bca230ba228623d5c7ab07d20fbc82847aba16a0fac82545a99cee1eac2d44e938f560e6c4c64af395e60e1c1c489a095e7279c1cc8af29d230e741c5839b131d3a3e58e838f186d3a361e88283879e322a137c26f050e0a0c13a8f3a958b37d4562838913193a2e0ec80bc9aeb35d463d4e898b9612aa700c5bf0b5d079e0f381a69b130f8c1ba41ad810e06b2642c50f0b612bde39d8d888f7324cc3dc471387920adc153862f056e1a8c35384c70e262bdc24647b99c023212196cc77065a2b6a389c62f056e1a9c35183c9011e172c3dc88ed0d9e121417983130e26088410c83490162036c011817f035924ce1c989329d0f14342474e8587262da25d5c56b141126ae5d585630ae226aa5d5cbab0ad626a2741cbb3177615944db4e818cee1a0463644818e960e742404e7f830616d273dc73f1b0d39de3d589d0971702cc1f244d9971631ea056c4d9015939d61c98b649ce70e744d34e71889e15f42344e6f8d5632a2736c38b16f539ae1c98c789cd30e4c61a4e139caa0d7249dc93b124d34163a088830efd0f6e1ed86eb22a52fa635c8b76802f005c7098be91a0a37141e190c51b4534961c98c689a0b349400b839322c23412733c39d146d39962b38d489a4b2fa470980171a49398e39788538c6e214a730c639049e19ba72fcde5004539762b889969cb715ac5164d73883e14aa441c8830a752fa65f48d729c6f45746194d739c6e1aac6b94e59873a269270fc06b052d2fa61c98be88d171a2c4674e099c12387a72bc5770489395610982230045394e12a8637089219ba728c38b15cd225e1c9889698730e4c61c4be9802e384c5f48e449c9f31ec1bf8cd09c9b0e4c62b4e4b873a2892724c38b16fd391e1c5839317fd30c61c98c309c8b)) (q (ReplayFast.packedGroup 6 0x14a0bac6e102e938fe1e2835c9c4b3b940bd4d7b8c5a38926a7c03b02c5351e22787d4952b46440844a9184521ea2513c0fb01fa29b250bca1701f603f45394a17952a03e461a4a0194022a4407c8c2c940303ec07e8a6a905b20b450085710ae6351a502ca27140928064168d7b105a15bc6a748bd917a28ac5058561142d22f645e8e3f140122f62b688bc9f6731ac33d8c709f2b01447ca42458af609127d7c7610b7a3bc639b8ef09d0710947414fab88520bf617e85289f4f1a1458f4f9f856e1a9a7ccc4870d4d107e01190f3083e381a42fc76d105f0c2c255408d8b92023421884aa82a708843fd4141905e05040a9885e9f2f1bec38184c70d4d3e560fa840e9f2307f412f4f8d8c5e19427c4c3112299185630a85fc9f0f03b47c2c6670e5d03a6074837307793e0e332872e877b1f3442183bc9f0304340b0469d8c6a1a743364f7f80a21cbc20080eb21e614427aad15715c9103e200840e9e7f1de42f34ba9893e2ea2043c3c9010e06c253bca7701793cce19f80d90535336e1ce8a2e96cf31841c88a2e93f727ec1c8839d184d237646e8c6894b315c42b98d5294af0cec7aa461f8b0a187a506c3cf19b526a665e83cd19f91bf61e883cf1905098e13186fd0535168e2d18a0c92eb25d44d48a5901fa295a4d4c0f901f62d9a4bac9a912ea04044d249fb93f60e4c4df43f387ea0fca6c3c5611d1d35be2fa820896471fc490e830294ef12fc104496987262b4a473c39315a90a1e6c38685164509fe36d88e684fb09f483582871e6509f613e827f1e7d168e4b48d6f14ed05f627a817d0b453dee27c85389eef3b0c7bac6e10e313d9e31686e31ece19aa7b9c45522753dc6214865292231cb44884e7389e6158c28d4199833239ca7b6c42904913dae3a585a89ed304941bc4f6788aa1b4a339c255053105b6257867282d705ac0b691ba83af06540eb4eed8c6a3bb2190c58f06413d8610e8004903304742bd81628483171c217881904813d7e3ae8de48103007c286818701013d760118185076d3d6e317801f056e046419783bb098e06142464833856e0f044198f5785e603440494f55878a08741764f538bf21e3a7a8c58504d93d3e1ce839313913d363928b41889e2d027a4c7330e6e3a04630867b18c93a8e35c8b68822b0e4c75140e381c604527a3c6b118ed3d0e35889ce9e83034c25292748bf717ec1044a059aaa15cc5024a278ada15c45134a97952e03f453a4f3d8d6e325a79ac6eb0e313cbe19b825105313cb62b88a129cef13ac08447718ee21dcc74580bd01a206c2516c38f18cd283e5078e7714593ca631a86a289231e6424887189e2318d4786c6ed0d45038639a83c901c13c2e1ec8ca29e130acc1dd4eed8dda19aa75cc22b0ff5222e2668eec8f97121c3e548838dda19b20dbc5071d6d032602280c905f206da3e3c4ff023e1562248c491014a222a23dc74111061e0a0e9c4f30e820d442eb8561110502561fb847b0f8e106201cc0390129000e1d284b30d2e000c0e989f087533ae41ff800c834713fc0d1434f87a60d3c1d44ed38c6a3b4a76bc6db00c13aee37d86ff099a1e4a741c5c70a5939d606e86229ce73d7c7cd81951f411a0e5a7868316922d6c33a8b50969f39cc5a78b470cf62d0a5a7c6770d022d3a739c67f0d0a1a1c6de46838d06372433e8dbe8d0719e43418dd49cdb0c7c380411381ce044a702c4f7057937de1d8800698df13dc8a14ba9897637da5d0c34f07552e664e389c30bae274a0fdc1fb062a09725bdc0e902492c2e6d58d5b0ada36fa54dc1d503a225f24d5c9ab1536073451649ab83aa07444c4477f890e0202364c5b90bde16c22ecc6c90bb21dfa4d3c38b07262fd24aec11f02c92446371866a8f431e845d389111ce924ee02182388f4345443d08b9d0f3e1eb45d49157173224ec5cb858f22dd24ee2eb8ba50ac2069443b87df17461ac420887c9173d24464888b7b12762e9c3d68ba912ba1e845ce83d122de166c2c1855f134e2e640ea83a692bb24ec8a88ba6927739b4488c95d122226ac5d0867b127526ae488895f173e1a0449dcba5127639ca4afc2250ff52446559895f174a0d145d389111ce5257e343895d974e25668a886378ede4312228c63708a219ba488c67f0d0e2e844888ba4928b3b5c759491192221a145cf86d30ff610742a6811b06f60de4780825b1c860f8a49dc345174e24441478b9f0cee2e8412a8e5300d60dec14b811b1ca9103639685b10b6a10347024937898a1232497c9ab1d050fee39b83fa91cf18d433647fd895a1ff44734929891616ba493c50b0ab123f63be829291eb010c75d48efa29e169242bc6b31615211635486ad16191f9e661837f18dd0aee15d82af002d19761188f0122850b0618a80bc83ff0b0415e81ff0d41128606984bb0942024c00a848c8a6b18bc544438d8c5e1a8a1c2c6dd0e310e0e36e86a2817316ec42b402980520e0c028804f07260dfc1bd8934805302e4422802887071f5c48e80b900520e2c4228926817300a405c83830fae24721c1c029017223bc1c687ad124d02e63eb838501720e0c3d688fa81731eb449a402980520144027839307160dec48e40538c6a0462014c053129a00a43f3859b11e9014e0588053124e24a42eb802c80a7014c1c18053017202c401687d70a6102e649387d70706) (q (ReplayFast.packedGroup 6 0x159c0cf8bc30b9e1e4c1698c731182067c7fe8c5905a631cc0d18c430ace1cf45e185cf0eaa31c449183dd04120fd20d1c2d318e621743aa8c71034631d42fd89230716300c1ee83f587ea02f242ec1a318ea1d5463889231e4a2086275814887eb1d542758c7083473ff462c82d318e61de40d1802b061217540f0cc4f0716300c283839d03c227320d1c2d318e600ac7fe8c590ada15cc61989cd03462302184c2d318e6067c7fe8c590dae235c409860c833f1d54638819f18c61adc26e8c22833f3ff462c81d114e207544e6819f186609de2e481ab8b2209da0cfc19f18861d546388ffd18b2074453882d318e6144c0f885d70ba231d462785bf10420f240d5419f8eaa31c40cf891314ee31ac42e88d710263ff462c81d5139a0744538915d186623cc43b830922d616142fd879b0f1e155c3758e76833f244c53b8c6b10ba233c87c8ffd18b207544e681d114e2457461988f310ee211c1698c7318ea00ac2c283091a5a300c5428eeb189e16fc0cf83f50b610c26278872d061129de7fe8c5903aa27340e88a7122ba30cc479887712261d5463882d318e6248c77a86d30056104422785850a3213c42a948f392263ff462c81d5139a1d5463882d318e6248c46888e3071621746018c6b1dea31d444a83eb196a23ca489cffd18b2074453881d5139a0b4c63985670ada38dc621485d90ba0b4c639838b18063ff462c81d5139a071c491867f15ae01ac15c811b02b921763aa8c7105a631cc49186d70e4231d477a8c6a8eab0b4c3838b73112919f62fc85bb10d610140ad45d99bba0b4e8a8879918ea1e7c6388ce705a62dcc63586fb15ae1b1433e90e70b361762315d01b139917661cc89cc89931cb470344418c4a18ac42e43f58eaa304a169cc71037a1acc55b8c2283e330cc62184f30e7a3ff462c856d0e96248c1ce88950716273460182d30c1a227c469882b0ea214ec29c810d087201ac0ae80dd07ea3cbc0f843f598e23ecc34082550faa318a169c74b112a2dcc7fe8c5907d6310c619892305a602ec05a8fe114ee31d2169c9230e960e7444a838b139a300c0358f2f22d906ae26e8cde8057173c63a87391ffa3164264852f0bfe00ac0d5855f0ace45c463941ab89923ff429785ff005606ac601838b071231cc4e682a58f3e0a920d5cffd18b2132463a852f0bfe00ac1fa878311ca20ac47488130356457c2208e3d14e217647fe84c90a5e17fc63a802b07ea1e0c47488130356304c8af88e51056238c423816907561c7c169490b821a0de22eccffd0bfe16fc44c444189e20b4e489837883573ff462c8e3d14e216fc16983c30306071c0d543f598ea0f2c1f583cf150a304c169889f11a60d141dec92318e622541ce8ca3139a31ac66b8c630572046c0c283bd06e90b4e7fe860d18b100ae63a8ffd18b231c41fa802b18e62254727838b1846300c80088cf21f20d4471883cb1bad00ae63a802b0b36163c4858c3280570fd46388ffd18b231d4169802b18650fd67fe8c590abe15841698c32805713cc3058eff113a227c44d8877105643e41d787df0a7614e471885d907ea00ac4348440a0032b7c3a8900118d5242e7fe8c59139a07541d38cd5079e03ec609890b14e10b4e16984290379214628086448993404c4e68c4310a2403463988c1202627346218851201a31cc80f855f1ffa31642b68c3312461f1c264823b22fa0c6c8b65029885614a280fd013139a310c80f901b1509407e7fe8c591dfe31d280dc3cb0475404e428839d068a31ca806c79f0b0d2146621900d18c6455c6398c7118ea3ff462c901318d63ecc36288510abe15b41468c32a02f05ec89d5013889e18b43ea866b063a4022806c6b118e12dce63886b50d6606f48068b728d171a2c3a8500da006308a804c4cd0e01400e1108aa49ffb3ff426d8c22a0031a0455b8c629ffb139c727c6b318e121be055886f05a937761ce8c729baf328c6354dc78ec214046e388a29ba33fa43be83b4917f04040cd4897917e0dfc1c98ccc8fdb1fb46ea86cb1bb11fb636086c51ba11afe44b8e4e8cc3375c6ef86bf1bb901be037804501821fb2313c6270d9619827fdc4870eda1a9c352872d0f0e16ba7fcc6ed00c13fd631a863905893fce17a82ef07824dda381c6a70d420c643814fef816a02cc38187010ebe3e0a11fc67d047d3fae1a6835a9f230de41bd831b1f213fa618d82649db30e3c5604d4f823e353c76c4fe78bf23f96283820a9fc315847efc7410bae3bfa1d3c561074d3f6e7cc872d0efd334e2b08cd29faf310c6098fd3879e0d42139c5c90362069c1e1818e84d709cc1354fad86761c62229c5570aa604842294917922e3c7e4718847110e45fa40bcfb91f6a3e4c78f8fa1102e3eb27e8c0b303bd20ee41d879282db0c6c1ef403f807e06ba03ac07502d93f260f28fc781660f7a7e2c64f0d051c1623887050769397e1fd8e5e8c9b111c27f873508561164326881922fa07f40114f378eea0d72668c50f0a1a153265ac25522f911f62c2847c94a31b74792483794a232d2271ce8d19a1128e2ea84e30b4909f635382f3098e128a13acd711b7509ce13a827c84d709f4139826b1e6d0b0e01082bd05860c6441b4fbd803a004411a4fb7856e0f041794949843e2522779c75f0eed1b6e3cd83371e690ae67798ac902f61b3415c40538db6) (ReplayFast.packedGroup 6 0x228480748b1878217cc458886a9107003c1e085f3079221ac433857d03be036c44188b1872227d2441c5f31fa20f8c0c58883204e22860b88dfc910737f40b883e9204121ae433857d001e0f241e283c10cd217cc0c58c5513a630640e681710c32403a334c57d0cd1219e2be83c9078a1dbc88b87848bd306a42f447c1838e3b8237fc39d18a519a61e487750ede176e73a81df0c45168e2d18a9701f603e461b45a39416261c08089d08a8f03e42d14545982e0e444f9451f879e10367688ec886571dcc3b48668855b0f345d0400f8ede151400741238d623092007c00f02460f2428382ad0b0a1564004845d02bd0ab6156840d078a27ea007c2ad001e10341e2811f13f50ab63b7877307820f141e4800f01fa048c26e86ff0eea141c3b4851f0bb61dfc24f82ad0ca608b4195804f0a8e15443e046ff956e1bfc15648618726251a412cbb518ed147e01e851e855b0ab40de88830d5622c23e0ce251d891e163e08785073a29d23c2c3910f811d5e5168b488dff18d476246998cc61ac448f46638cc6267c1c88ad88cc70e3c1cc89ce8bef0e4c4f6432b977a147a091c1230eea003c1e483c1065600f41bc458398ae0744537455d8726307a156c6b10d52244a091c00f07920f043ba832b007a1ed407ec5070eea1dcc3b785f91ea6219c3c989a907ba16bc263803d0eae1a642ae866309ba1bfa007c3c501fa003c2c18e0881fb1614007404980922a0c07e89788093040407c89ea801f1dbc1e2840d001e012488b90030f71003e09183c90eea0f043b78773078a10342fb84dd001d066e1bf838b182d048e3b783c5081a012688b85ea801f048c35886a90092003c648837f183d003e00784871a0606f2007c5070b5e16d400785cf02d2066c5ff8c9b14fa320c4508cb283370d64471884724f20dfc60840498092141c0cd8d32809301247118c68809301242fc8f531fce0ab2091c785104a048c65c8ccf0d563f9c66348258a0e350c0cdc5f91ea62a144d441238092048c0cd85f91ea60ab63c989a910d60c7c33186fe83372e246ed41238a0e3f9c156877f1ada36e45568d0d18f205a40e881011242048c0cd47858a0e1e142e788608f0b1e144718847104a273424381bd06fe28c665c86ab198d273664a837f1849209628385b502d2209460a837f1911209641089cc8f0b0d6464a8cb919121aac1e78cc70f061e14243873f0d7a018466046699f0a0dea30ec61d14661aac51e45f7814e17da30ec6b10d5228c22fbc40d078a1dd43b7917b048a27ea2f5c9a71931147e1bd851f06f1155693a82ee8a3f0f8c1288f90881b1dd44128f6d0ede151441286b30d5a125c28f85f70abe0f241e283c1005610342af850718ee30d42b68c5b1daa17ac01e85550f9117de28f88250d661ab424b83930bee34f429a8bb48bef157c206cad70bee1dd42fc85eb0cd2055c1e483c10ede13ac38c81750c3a00f42ed840d175244ea30ecad70bee17e42f5866902ae1dbc38c84eb017a0c740ba83c903ca2dcc30e87ef1476117458c4b73951244ec2318b1982c20504137899c95af141c1e483c10eea0cac01e8fc10aaa44ea542c7570b5d29de8c881e494e30e3c580461d88c211543f7451f8a3e0e4c538451f904a1acc35684970ede2bf428f82210a6a194c6ec842d067612e47f987188a3f0f041e486ad104a29c453b8b57163a295458081050f9204041a682030822147c1adc61d06b529de1c78a71904a1ab41e28773005618bc76249cda4f230124d4c50717a921761ce89ce904b21741e2892d0b0a209246fc8df18c924b63b7854492472e6c632491f923e2b4c1c88998923f0e641c789c88a8f151c01e832a8dfb1bf44d4485d8ede0f1435b86b310ba220e6328393072237242c38a3290bb220c2fb83c50bd617e433481570d6e1ab470689130ede217438c4913977e00aa479c8bb1183048c41048a190420404496884a9107141c3ba83c907822186195803d0aad21762758174904b1adc3e3cf4f0f8d20861e78c9c8f8f28d41c88c668eab247c608475387a64592313cd711b51075e0d981d6835303740d444838e7e189a064c7411a7d0206241808080e701cc0644537803a14da1fac3f50f211c9e2c8902882db0dcc0b646db8b8e35ca190c5c70641195e31a88828c5715ec3e342c180a20b02146c577051917ee3bc8e7a864f1d2c193415b8b76056a2ecc3c31db514de0088e0087eb1d4c72143bd80222282193c73910c10c267488af285a716fc3934209967a321a0f8c4ff22ba14dc0c441e1819e20920ebc0c303ad068e1878940822706ec089419f96321a146ae402b8eaa31c4015819f0bf6068c1698c7312463bd4635867f15ae1b6c8b6419f85a631cc0cf85cf03e217644e6802b03461d5463882d318e6248c77a8c6b0cee16447d58c62833f1d54638802b0f36248c410878e80570b4c6398ffd18b231d4015819f0bae17540f08c42833f0b4c63981a30e9e31d40cf8ffd18b20824621860d05a631cc39c889b21f20e2c3c18c03073a18aa104cc75033e3ff462c860d04120c9c44d42098a5e0b4c6398c750e72068c0cf8ffd18b2183444f889b112a0e2c469882b21f2300c7eb8d3f19460ef46358c4f0cae3dea0d1c2d318e63ff462c81a31886159c1048c750bae0c22104c75518e21e6c1698c730346310c39e8ffd18b2)))) (q (q (ReplayFast.packedGroup 6 0x3642d186690b9e1e1402a891701cb05c402a40d981120f141e4800f000215fc2ba855f0eea1dbc06c85cf0bb503661e780e701e203942b880d914d103c66298a7513a2073406540e787260e445058987144205c427a88ef104103964bb805b138903660e686ff01970f3c0b89175100a43e491a840c81870ac435240c18e5a048407740898002157c1e283c10ede445c03f811f011200042af83c1078a1dbc88b807f016f1dd4041409b823e0582041c23b22fa0c6c1f185e905a901fe431854480fb1bc4030407582f608b4329407395fa2312038c17109ea23bc5d0405b82e2245a025c051016e0f8c43e404583460bba019cbf314f2040463f402f9a72298a001cbf30726322a000c3c1001e0f24001818b078a1dd43b78001005e160488b8045001200cc43680ab204e1afc74683cf07a20e4c5f940458b023bdc80791b707d6409a019c11f001210fc2ad823b097a2132017c0010782003c1e480030316160409686070a5e40840178365023e3f541f483ef204e403c00490370ab6070c8be8045022e0c6c81787f907c612c43f98f3e805f000c2c080010782003c1e4818b20421dbc1f483ef204e403c004886c804b0f041e4818b07be40841f490268003000c2c0812d001e0f241e287750ede009473a8623087e000402d80ab005e047c0aa911700e200cc86190b321763d140e284a123d61ee410486bf1ef20bdc133804a80e31dbc0018581004a00bc88b811f0002003c1e2803300e2430a019c76f00061604012802f222e047c3ad83c5006500be02d800100061dbc2c08775004a39d40968607001e14bc163855b008a01cc16d82e905ca01d417b807d08ba00ba03ec0cb219500be0b4807f01b203940f6807d022640147b18f27018200ba03ec7f10ff248743f983030106434a03ac5810ab612f421f80bc80b70004001876f0b021dd4012843f1cea04b4303800f0a5e0f0403a886d0ab63f0425e8045082a1a9c03991b706220b5402d871521fe26e2039d0c32176030c7f8400180061dbc2c08775004a10fc3118e7502d204b4303800f0a5e0f0403e80750ab601cc25e804521ba3ffc20a81bf0226429c3fb87f923521fcc436836501360f8c18d831f211e000445990e103de1b2c2f3409b897a21ba03ac11f0b260b541f04073887e003c29783c50ede156c25e8073200a06fc2d080831122471c88b8f9300ea05e48be8f630636026a039c52f025a10fc2ad84bd082a03640dd81130ff2449c3f9808301ce01cc22e8f5881cf12cc0d490e481b342bc7f680c3837e036203ec0030b021dd43b780250c4604b4303800f0a5e0f2403e84a105c60fa406140e5a0f63f8c06cc5a10962200c08940cba14e41cc7ff81ed1646044a061d0d3219642840df85a10962178c44987e323d201cc0898f4b223e3fda03ec0030ede16043ba80250c4605a40968607001e14bc16383e921a606fc03e8ff70ab6044c02287f921961fcc041c5a10962178a03ecf7d025a05542a08f4b050201f203ad00500e31684104406f8422087c011404b8bbe01ba022c4db222100be03885a1096238e425a80451e4d009600185810be61864012802f009601d41f78f7880eb0f048db83eb1ef9012e00185810c320f240b384db00b900be00783c9058e3dbc25082e305d60ba47a0905d208a40f4824905703da09e401b83f700e205847d0855101ca46cc82d881500961e9a012c6190be217cc2e7857500061604303876f222e00940b2804d01b202f402483c107c20f1401787b880930d8c1bc4025878a1dbc88b8077001e0f040b4812d058e047c1f08b590f720824012819904ce013c163807d1e62036405e802f866637ca012c1950366030c0eb8025102200bc913817d093a020a019c3330f71000e2ba835510ce15f400783c907820b1c33485f10316000c027855100663e6c7df8071009618640cc8fa109420b8c17582e91e8206cc7e18fb11f523ed47dd84af07f20be40f68037019605ac265403387820f240c583c50ef2011c02a8171205a00cc7e8809b00920f8c2a0403380960f041e283c9008e01540b8818b0332128417182eb05d2034c05e82f7201e40bc810901d202a032c01981ed01ce0724078807481cf012c07389c1039603d403a40e7809603cc0e5807480ab28044ff81011389000e1e0800f0792062c1e283550ef2219c2be852f00060f848c883e3238a0c441b281df05ee0c7c0cc84a10d4a0154023812f02e2064c5008a1f208a419c34b905c80ab3e847cd8f931f6a3f347e180710366039c06584b32471000e33485f106aa1de4433857d000501261e7804781f201244de40038782003c1e4818b078a14bc886819909420b8c17582e91e82034c2a380bd05ee015418e86a5029e3e847cd8fb91f263f347d48fc31f62011c0f68002829f04bc0c9904f20ba411483383a50d2e03e44f8412fa01e3f548179021207204bc0da405587da053c8078fd5204e407480a9021203204bc1348054829f01c40c980e51fba413c82e903d2092415c820804707ee00cc1b88269029d0fb67d08fb907da3ed22a3c04d00a21cac40b40f981f203ec60543558afa0f243ba876f0bb621ac433857d001e0f241e283c10be6062c44188b111420734511817112260d542a38f9a86ab13fc1aa49139e820662450c8b10afa220c1e0800f0792062c2f9886b10ce) (q (ReplayFast.packedGroup 6 0xde1e4892d004a000404d803715460114023c22117bd011649680250792000401b8aa309ba2a3c3568105155100de49683c9004a000435b84dd151d003e35886a915463e34554400180020094007892d01360f043ba876f006e33c46c78171072228ac1228d59116a04040228849109621e4400880f0a3a04ec0518411093601dc23584ab1a5101160b88c9d10420f2c1f58dbb0f2645d42e78e35100900de012800f125a026c01b8d99001e24b40128037008a365c29a90031b421ab46914045804a003c49680370d6e348c26e86b11b4900de01b8171008a24b401283c50782011c66c86b70d5a1d5429a8d06808f24b401283c109ba400c68586b119f5011601b81710136009449683c114e100de04d804702020744012800f125a0f141e0876f117e2024402883f10f2221491a837f00fe0f2c1c880451b32349c2f285cf006e1e4c47040379fd600dc06340458ede0f041e2800f004a026c49681d1008e040445f8805110a48d41bf807f0796011427180cf0bca08ec52240cf99d623cc6d440458ede0f041e2800f004a026c49681d1008e040445f8809100a221491a883f06fe01fc1e591530f26173c2668d2712aa33ac5108caf1fd6031c43e8203053a094401980bd019e011203fcc9d00fe24fc6758c8b1a4e17942e78d0f04761e3c0d48032808f0094496809b078a038c0238391141645e45ac40e58e7e17543c140e3925a0f143ba80e3048a16a2071c025125a0f1474740d98676088408280d90e3103560e780d4813724b404d40d58ade3bba04dc00f078a0f2401283c10eea29d46298c1702e203540718025078a00041e48a7518ba074406a809a81c7221c6938e57186d03561e280010b9e1dbc012800f18a631742ea8c7b0f1e035436e802b0d5a137461340d98792088451d8afd01e503561e280010b9e1dbc012800f18a631742ea8c7b0f260f2c1e48a7503a2035442a83f118ee0cb435886a918ce14d401540d5878a0f0460b83c914ea05c4423888707560eb438f829d0b4e11ac34a802b0d8e0cbc7a38c6681372274307405f8d62225a01bc4f51a4e028c28e85d30d2a12643238037012900961c980248067161404d4025873a00cc000800f078a00941e0805f137a27144e381711176202443c80d5008e270205bd11902b9017e0198001001e0f1401283c10eea02dc6078c0d03a20914605856d00bd02de0198001001e0f143a580250eea0e2c05b8bfd17f607448ba880910f203545ac80a71eda2fd435b8bfe81ab15b48ac40b780020f2408f858501aa0582025c6b1186900ce00083c507921d2c3ba8a6d11fe00cc2b9856d12ee29a4124838b005e1d3c326862a80670f141e4894307920f1446583c507921d2c3c28033001e0f241e28a6b000229b40128775009629a402fc17722b1012e3158455049100ce1e283c9000229b40e381d512ee047c30f40258e9600041e483c50726011c012804b00661e141cd91791491012e3a5814b00be15b402589c08067009400083c507261d2c019814503a2017e05b89c680670094023800f078a0f241c980330736017c072817101b1017e1cd839d004a003c1e2839300be271406cd179159d017e1cd839d004a011c1c983c500be27048bc8aca816f45e440e405f804a036407f84f501ea0e6c1ce8025008e0f1400083930716003c1e483c10ede078c05b80f90946173c2e98b630f26062c80780e30f8a017c2338f2a81c714bc8de91d501c63f3c2a483732016110c80340f58002003c1e483c101ea078c0c5901081f3349c49e8e3c81eb009406cc001001e0f241e0811f0316035406c40f1879e016a06ac1e501aa45da06cc585201d02de6178a27138d00960238001001e0f141e483930e9600cc1c58bfd17ee2fec531891d0ada074407d84f502e226ec2518c090b0a000400783c9078a0f043b787b91ea23f248a9879303ca222c0598024809745e45d740478eea395a019c775006609141e083c510c500ce1e283c107260f245328047071600cc8bc8ac68017109c7c640038baa016a000c00f07920f141e082c70002012c2bf8003016e03641c5800a818b131c246400b8aea0f343b787750abe03c41f0818b06fe31ec6298a75124a30dc3a180ff02e201c428b92790b9e17842ef90231036211c31191091e8223ac42a81c7204a3d9414183f1093a031417f800a81b3000c05b876f0eea0f04000855f009603c42bf800f07920f1407a837f18f6314c53a817124f2212c40d880111d603643e0835881eb0e2c00140f39e823fca05bc003078215fc1e2819a80070f1402583c10792003c000857f00061dbc07886bf079e03cc2e780f5072629fc6578171016e208207acbfb14c6016c60340f3879e1dbc3ba855f01e20f8431181c701e615d407a802f02022d6207acbfb14c6301c0b8818b0c1103ce1e780f317f6298c603817122ea1ce440290f9110a48d43c083ab041a1af4349871f053a3ff42d3846b0d4903ce104802f02e223048ba40f18be620ea073c88d101e206c474840c816f212c40d880f11d62f242d24083889e18aa03ac0752275015635486ad1849012e1e080550002157c04185f3009602da041c3c100aa00042af8775087e020a06ccc5322ea29d2044c6a900550156000855f07920f143ba876f0afe01542ed85f309b101561e283c9001e02242bf8575079e) (ReplayFast.packedGroup 6 0x198439b86090c0a184413c864c8cc319ec3a6874f0bb22d041c98583182231a461f83cf0bae0e02326c67b1b8235fc314c7090fd5188e33d83830c3f0e4c6308efb0c331ad45eb435b89e604041ad851a8883178c3a78393073a0e6c6328a33168e01ac30886090e6e2a8467c875f0882041c08d914902b918461268213052d1106397849904f2080c6af8d831b2a05c4220460984460d82302c7370ebe18d412a8e531d4217c625782968bc736bc2f186870cf62ce46d582550c6a19b437786f10bd30dec54a83768bcf195c4408f108bc736bc343867b16720e0c6d545e18d0e1aa45a245df95421a1c52645d987263182284c5090a81174e0c183c305bd0f4e1e98eeb0baa05c478f44c389161a820c9c19324f110362e5840c86bf1bbc37880bc80c31bbc3dd84c300c107fe3cd86dd14a207fc1af45c59d76454a2e0c2b7064516ae86283610446084c3ba84990a4d168e1e2852b06ba14142818229042e008a2d0c333067202f22c0c0b303c915fe37687968adf172416485270a0a3672134c3dd04d1107e4b7841e8aa304ac0b1454d8792023c6ce440b8792102a140c2ed05e603441a4402980520a02292c0290a49080e0148202839300a40e441ef805207ba13cc02904f101be014806e80eb00a403a4073805201ca2a4c0291a29151e0148cd08a8b00a442945418052398a229c02908a514ce0148e5e82eb00a40ba4531805247aa207c029081d147601488f4883f00a420f451780523d720bdc02902f5143e014895a8a1b00a43b8449180521242271c0290b8105260148148857300a415c44cb80521762262c0291d1512d601487fe896700a42e24137805204da258c029129512be0148e54831b00a40c644a980521b32251c029265912860148940882b00a420a41578052055a09fc029027d01e60148078893b00a42a640bd805202f224dc02921f9008e0148022893300a48794475805243d2056c02907b602b215fc63b057d11ce5bd837888df17bc3648e870b65119e36e879b0f1d110e39b83c71de5001e00385b28883174407c443f88d63b5a20cc2c526ee0c5c8a9440d8792023c74481af08d637ba04ac5d30129102e04782f28707095432b41ff862e1d740ff83fb18dd0d7e363835f070502960149153014a1e3a204ceed22223fe21fdceb705ca11ca1fcc0290efe082c24383b10d4a139423a43f787e20ec43bf43f1890e3e64352863508dd0fbe10587cb0e5a16f42438f991bee16ca1f6c02903de24a401143e9872600aa083c029020d066e01485ef03360e921d5c57b05910e962f78408840f2a4410343978052384a1c2c5bd0eed0dc601482131caa18ec101435f8c7624da19ec5f90aad081e0148cf3040e0acc0f7430d8052013419a833d09a602f2139c0db061a0d22092c2590cd902de5a4839715a502c674f812480a30894082404f8b2209cc483404d8792023c17a402d87a20e9a014c02907160e6c1c987d7123a24140168901000a3d84112890f0d7224c2016c0b1009e01340c883710b2e02da014c02d00a2013c1af8029005a0e12014c02d005225c477d86b512310dc630880b0805300b41b8802912990dc605885850c2100a62978029005a0dc41c2c90d070e1f5c49a437180a2013477e8371052d00a6273802886e3246411286b912c502c601687d701620e2c1ce88f0816324d41c488fa805b1f5c3d6859522ae02c4016853106e20e242994371809e01342cd816286c71fa4396820a86ab18a4220432d89fa0dda182c42f0b8e207a181c4290b1e445c3b6830485ff18cc0fa864e85ef35c41c9814a85d74a8c176414b9c36052c62542e9a2763c12172c5ab098a3ada16dc6b105b50b8e0b8844485b71adc6a042c7898239b2145c38b15610a0e3f887dd08310a06879852a84f338ec4ad41cd905a22f20e2c1c507160e1c59441c595ca0e6c652405988c60a2c01d81cd04f2071414581f50076013402c811b202e3c1213cc28b04f201640fa8eb084f30a2c231803b0389070e0e185fc84071d8410142698f3a3be2101c72f03df143c286802283db07b465d839b15d507b61c583871691077e2b68b1a83af33341e68d0a839f073c1c3839b14fd073e525838b14a9073601d828b24b1072e20583fa839311247c38022838b1b4c0da41c38c0a1e748a941bf8ac615b458f41bb999a0e1c5ad41b583ea162c0f5823683670e6c4b941a987820ed20d1c07d0e05066e3ce88650352188a0cac4a924e904667cf84c7023105f61c9885c82f329041c88c7682ef355c6db8d8b0ac235aa0b5c63d056a1a8a09ec13d02663c6a0a3cf8f028e3c8a0b2c563175505563b7871901be4afa0a7c50f01dd052e62f85dd187904ee09d8a550cee293a09dc6790d0a2a9a097c5070aad045e5ee86b117d9044e50b89850202273a07fc2df07c103d63f6866081e71e6c1c2407580ea2bf436640e3811e37fa06cc0d91a621aec5ee40d98d721adc5d340cf8d721adc3d0409b8ede3eb2022c3c901362a3c26e83c915560f2402283c5079229d404d8a8f20062f7a04dc3c901360f241e28a750d6e2a8c5ef80c78ede036204dc6b3155501fe2638196808f17bc43240458d622a8a01bc5911d05003e2c882fa800324b41e48025000200dc55586b10d662a8c5478045084e003a022c92d000200941e4803715561ac455180470135))) (q (ReplayFast.packedGroup 6 0x22b48e58cef04aa260405b8a251426074439b82e71cf241041bb837b072e28dc18083dd01623fd482240f99ca609540358e950be202da06fd161016f3d3c019825500d63cbc339833f00c60e4c6348c5705ce30fa031c623017900ce3a58033016d013e2bb84ff00d618ac8ae88190e4e2574225844700461604250824d053100ce027803301be03c4342868100c60d1a06fc0330d0a1a040318347009e02ae227811f0b0a11f45b587ef0a0e19ac125823a80c7013c01980630b0a0b4c12a8451058e0dec07c80aa80c72d04394872d04aa113c7158f4d06263b9431186f90a8202f4031846901be0b5a05bc68300661a0433b80b6809f00cc33b868107721434019804f0d021a1435b84db161914361ce850d072600cc34089cf1df61ae44da450d8dee013a136c24d0046106c136404f806619dc340804f07731d2c34180b787263a0477d805b8d722f8a027c0330d0a1a041dc8347009e00cc34083b9016e06441c9885d1df60e5c02d845e8773013c01986850d02143459f8b2707722c6c01b86b716190ee601986850d021d2c0e88393077214fc5ae83a7079e3c0457f453f8e960e4c1dc8f010e960e4c1dc81eb0bce100a286c2551ca601ac74a8297095e01bc019868107260ef635c8b74809f00cc3428681009e0ef45294347873a267a173c37706f60f2c08681d2809f013c01982e70d020e744c242e7a2c200cc169c68102f902de05b8d790ad628a205bc5730ace2852055c255016e0a5a027ce5304aa00cc340806b1d2a0a5c257804f072629ca027c2551d2a394c035829700de12bc33986ef00661a041739113009e02ac734825500d619cc3778e951ca60a5c0378347016a1de4301874b0f4a0b9c889804f0a7e1d8c00b863505a61444286872e8a7f1de40358255052e3a5472984af0a7e0dd4086839318b6305462283cf03a502ae019868104aa3a54729806b052e01bc2578e6b00b70e0c20140338e9600cc02d855b01561a0c364849b04a245f2308c3dd093502ae2ad805b006615f407880ab14660c4c363455b8cf6187c019805b01e21a1c2be86110157113c2be80ab0be62af49c1855a8c231a54189c44f04aa394c5a08e2b1cc218d47728abd00464024031831308d20b5e021829481e3047c23e844f0e5a1bc4337405b80b61b243a586cd0d06016c019859700d603c43ae839311be3d24220840104db0b5c23440f184da016c5508d831b9618446ca85dd01e219a467c461180b600cc366874b0d0601ac2cb839311be3d243048efb0c22080c5ed86af1b8618ec220c4410cb51b3602d86c900b600cc37b85e28c3f1d2c30f868280b7016c3a586830cf6187a2f0c39d130101a6034867280b7016c3668032833716e40cd453d8ad6158c501405b8d0e00cc02d8b210dee14ce1ce8a1280b71a1c136853d0d2a14cc3a786871696016c58a8b2d0e960e4c1dc86ff0d861ec42efc25b07c5016e3438b2d0bba177c3a5856307260ee437f83cb088a016c35a85e102d22be41198aba8dff2cb42ee84f906f20434543847b10e20f3c57c46c38bba13e41bb837b0796043423d453380661a1c3a585b90d862c541c983b90a661bc612d849a8a6713cc2b187610d0e2d2c1bb8e9506f60f2c086847b0b9e1bc43d485330d6a2aea378c03d07c616c418f8ce28a7b00cc37b86f11e9d10e621c810d0a791bc612a83970de20dda37bce5304aa01ac74a8673052e01bc37784e9068d1bc68db83e30ce60c7c268c45d09a11bbe188837684db09b41dec74b22c20ef2366c269093509b68b08f4f0066076c2cb826c86730f6448a40338672458401946c9873a28ca363c39f168d14de39a87610a023794703842b084a106c011872f0c6a14da19cc33900f11a5e43b81a48d2b0e744cc45338e6e08a410b8532867300cc8b08338858f09545a08e2b0c6a0b1c1bb43398e960ce41de453f80d646dc33943398a7e19ec2ec8f4f04aa01ac33986950706188c1bb83dd017a0ce420146959e9e01ac3398255236e0dda349c5d71dbd14fe3a583bd0cf600cc3a5874f0e9a17647a782551946394c785806b22fa0dec1e583d70f4a34943398297021a046c0378347002e02d431a86030cde19b416984390d7a0bdc3c088e5105614fc084c393187d00ce01981091b5e1a1c59c867b1b560e5c726467983ee07ba084c109006619a61c98f0118c918161c98a6e821300cc0848f010c0914ce0f785328c0b1d2c1dec393077104260848efb072e19ec30c43978f52088c77d83bf0e6e1d8c12a83bd072e151416b866e821319ec35a87090bb209546518e5306f60f647a78d2500d632d408d87eb052e01bc5db40f9824212ba05bc62304aa01a41bb837b07ba0422019c03301f2178401980b70c09188e22686f709a1110603586090881181601983930379117e12a8efb06ee0dec8c8803d03ca0f8c8db831f0ce6134492e845f033103e601980f90bc70e6c5a344418c22046c01140f98726319405bcefb080501e61c98c6480671d3c3af874b0bc611043438605169e177c57c86350c462d2c3148b21089e19bc12d80330e6e3b1438b8b2d162a05c42ea80f88067113c05b899916d601e40194623969e1d2c1c983b903d6179a302c5e30882188c33d875f0c0a3d3c39b8cdb0c6a09545a0864d9d423ad2302c6050c6a1934330c11f0f6a08ea302c06b0ebe) (q (ReplayFast.packedGroup 6 0x14a400185270a7e14cc2e085e78bc245847a745c183a20e741d3856b879e27ba23dc5d709e611ec1c0810d0fc915161368e4a8007149c00185418a5214fe7808f4e82230e7450140038a520124019800314b20444512856d1405000e29480490066000c0888e4a800714ec294853f1cce1cec024839300060e748b089c880070e741c989ef139226041e781d100060e0450e85cf0a820de4771837a8a8300f467f90c48a7f0124019811180d63cbc088453b8a52015c29d8cf507263c04630453b8a52015c6e087391b560e741e78a2f0a761d3c2ec9161153a43140e88775070209146f3453b8a52015c6e08dab073a28bc1e787390e96356c585839318c2458454e81d100060e041d38d910b9e223c6bf453787263782294c5270cee012402b83931bc23bec1ce86b91361149e019826d009111062e0802a850f0e4c620426d80d6070679780b8827709b4361401b8b22110420d801a82230f8c11d404980ae0124780853e809300cc27380570222015c09d852903820e6c02480330dba2d1402b82870d5a14ea143c4dd00650706024803300ae04ec29486dd0cee1a143558b4c82770e6c02b813b00921af457c8b43079e12b44748813079e015c293874f0a7e45845268e3d0006173c29b888f165904ee39c80490d7a015c33b868515f60f3c3c088e9102619dc02b8685079e39043a5874f0a7e458409d8e3d0006173c143888f165d012601984e700ae044401980490602070229fc53f0bb219fc4b4453f8cee1a1447341c18092015c2948739006613741e5874f0a7e149c77f8537023e1ed2024c0570092044608886770d0a0e744cd4111873a1512024c0331e4a012411d9161025a00cc02b84d706ca07040884537850e149c2eb8540850f39042eb8286838316446fc864508c610ac1bb849902ce095c26241118a521d2c40e89530bae1d3c39c8baf0a6e182c77f84f3113a227c43b882b03820442067c56d162d012602b80331e4a14a427584dd09ae07940248603019e055c29f85e6819f00cc792805709ae0124301852909d6079426e856b019e179e29385410bae1eaa2b5c03309ae2ee41bb455b8042005411a4049806602e408f80488a9f1ab444a453f8cee1a1435b8b088a5314a429f45278a4e2ce22a2c9990cfe28ba2a0cb210cfe35fa29fcb4b0cfe370229dcd2b0cfe2c1a294c6770d0a2d4a143c74b0cee0a1a293c67f1b55144e29384610a55114639a87610a021cba02bc03300d2015a173c4510a55015e01982e700ad11463ba90c485cf14b433686710e5a0b9a1f9c06701790b9e46384550a5103e639a84990e5d01a637380b880af01a4019805706260fcc173845101f20c061ee80b881f303e4372851281f314ec18080f88a77139c30144518f220ddc12d84510dca0c02173c0330a5a0b9a29bc74b09ce2d7c4a987eb1039144e37384518936180a173c03301f20fcc02b831309ce13ac228879105cd0fce02b83f300661c8c27384d709d614dc289845f0bbd14de1bb852d84b602e2289d16106f6164c0f288c70ce211740b3450d8d56225227dcf1711c507060e0853a87e7143412d80330173135c05c41119ce613cc3ef84fb0a7214ec088886907e50b9e0198057062601a43a5881d175e0b9c5af450d80d200cc27387230e962d7c034803300ae0c4c3a5881d175e0b9e173895287730ee42238685094339946a944479622159c58943b999de158c2b68fa68627113c08f80f116d611f428383131222498a02bc03309ae015c12d80b90065015e02b83b90066111c1fa860288a3180c1ee80bc888f114401940578066135c02b42298452151202bc03309d6015c12d80bc85af3ef4288405780ae00cc275866d0dce3aaa169c14d141d015e169803309d613741dc874b088e1674391806909421344333866500ae151411482d689a30ddc1bd8593236e3b2c86240578022015c8e4846884530f14114835c8943117c05082c10861117e1eb80bc888f00cc26b844708a3113c33886e70171111e12d80b888630df45bd88708773139c01943978b8e1264218852c868f1cb429343138e5a152c335430183d60b5e0aa90c485a701a47b542c78eda1c6205bc72d0a9e19ba034c033016e095471580f90dce02f42a48068852f0a5c4e0856b18550a5e2b18571138502de019806309ce02da07cc6e5089a19c205cc4eb017902de14b82c7016e0e7450840b78e9e0e4c07c8297058e0b4c05b82551c2e0e5c361837b06ee457c22f8a9916f602e454942d3a2c2385a163c74f07260a5c16382d31c3a0e5c22f839d12f90b4e8b08e1c858f0a5c07c8393016e00cc12a827f0ace0e7436182c705a60e5c1bb837b22be117c5bd897b017225fa169c02b0d562722163d161138214dc4e242979ca60e4c019825504fe3a540358673052e0cec2578d1c81f30e4c16982c705a60e745b1916113a603e44c442d39ca600cc12a827f1d2a01ac14b84af1b0200aa163c2c71afa15cc50c42c78ace396a05bc033016e018e3c883dd09d6018a07cc39708bd02de0198ca3016e0e5c06fd1b707c619cc37384d0816f00cc05b80df04aa0e4c1ce8b6313860b9c4e340df9ca609540358e951e5e19cc14b833f095e018c1c9833b04aa037c07c86b916d903e61738ea281bf0cec35c8b78816f0e7406f80f903c61d2c289859d0caa00cc38382670d12) (ReplayFast.packedGroup 6 0xa1412f863303ea00cc013874b1f890b360018027085a02fc327800280cf009c01980030e960b340fa913b0c62044403383d7024223da1ebc0030c6212747b543658d0e19fc1c98c6c80cf000c013913b0222043431880330f9202fc7598067045a0b4a17bcdcf0d5e2f8a169c74b175e2d7c17b88950d5e36d2166caa50ca218cc12f8285816602ec27741bf837e111a0ccce95093905363fd800282871b4c00140d38c5a10d407c4027800618b4019873306ca1d2c0cc814315fa193c89d822d08c62adc0398df11ee6118425b84ef10b61f5410180d301ba3ba47f792630a9e03ac0768e97039a0b4c0a690c3004e0a147ac4143800600cc3a58142833312f4260885a82872adc31687330ff644ec6f88f73048e10b420e846110b61f54260825904b61c04277853b040608c43af854f01ba00647f78f7f06a6019c0e682d301da40dc8328fcb02863d62033c49d22c2431408d83bf06f229dc0ae403389ce000c0198ac90572004403384290932381c0cc4067800600cc03381e794760cec110809988c60a6a033c199000600cc15c801109ba02642a0806716f613ac16681e682ab0f5c05c40678a82000c01982b9003e1d2c03380990b3a055423181c08a83066400180330572007c0088ac90a8a15022a7c7330ebe18bc4ab45458e661d8c00b862f0a1d150615c853f82424ac20ccc03300060664219ca3b0676031c1108f4105e906660018033051e026426e819885fb164c76541998e9627ec1c986bb1cb1055632984330e15009e7c58f59200a009c81b409984da00ca033c003006618b412a8f730fa900ce001803301320674319842900ce194c1158154827713f46ba86a28133019c8b0806700061504115822f0e96137404c80330a7e078c09d859d05fa15140888b7b033115161ce89730cfe260a09dc00300ce1504117821b0a7600cc09d454180ce38fc001803300ce3b740aa453fa2c20d84117821b017e44ec254853da18a046c1df824a8a7712a4299c17b227514a60bf807489a31b7c0cb43138f921044189874b16be2ebc40e89530753175c34b87de86eb0e4c66f41b78e661d7c31787c912ae01cc397842d1d324b640db84c70d45019e3a580670b510cc60908f9085fb281433f82fd06ea15cc4c942fd8ada3972033c00300ce02d6214859105f9019e0198067016a0c4e18983310ace0dd2189c56d0ac635dc33f8b1e816b00cc05a800280cf135c03342cb8c66097c1bb424b919a13442c08d8880cf000c0338075023600cc0884067800600cc05a8327059610b405f864f04624b6417f824b071a1af41898067175d0dd66aa867f16250cc66a5867f1621019e17b810d06ea0f2c22f80670e962d7c40e847b12a50c4e0018033016a0b2c21680bf0c9e092c96c838d0dc21af411882ff1b12043417b8bae85f3306c35d8b6885ef1d2c5af881d0d26254a125c4dd04950b2e00184dd0f92092e3a581b38a9e17da05fc111023605ea019c2cb22c21d2c00184dd0e6618b4369842d0ff60b2c10d8203083a127475c80bf048e135c6f88691006616740e681e30eb22ef407580ed029a06640d94033889e00cc42d895104960ea2165cf6b017f000c31682f90da610743fd80bf093a3c0408d83e306f102fe001862d05f21b4c3fd824709ae0bdc05f84c51d2e01cc16542f98dce096c33642cb80061b4c21684d70c5a1fec11892d905fe049476986e7002e17a2123c45900b21f5205fc0030c5a02fc03982f70ff607a608d837b00b2058a05fc00305ee1fec369842d09ae18b426e87070c821a4411892d903d20bfc09287d50dce116405e80bf025a19541b2837702ce3e241378689115a20a43fa91cb10721f3c12393331e723c4c79d82f905960cc217bc00306261b4c216862d0e66157c22b87d504b212a4101811b0e960de446683cb038e0bdc5af45278d5a00aa17bc74b0e72207417b838089cb323417844d184be01642c0815c82ab3c04862815506ee464426841559aea0552220c49d0c6212d20c6c6530842063209dc12102230dec1bc82ff1d5d02de2eb8e3c816b3acc17f917c812f139426980bc80af02d40f240338c5a1ccc01940499032008a019cbbd12ae3e5405b837a803714f47968d48800700cc27380330006006c0248393009e015c0158efb00f71374680405789ba1ab46708efb183d006e001805700660e4c33b804900363bec02786b90d562f82027c30114a1006e35b84dd1841000e294804f1c9614a402780030092006c726404f8a52013c7338529009e000c024801b1a49013e03d804f0a8101ee027853b0e7614a403d85330bce159c2eb81d107020e742b5407b800601ec2e48e5680f7000c02785290092078c3a785e103a20e4c5988efb0aee029c1ce89ef135e27e41e7807b209e3dbc8c88096809f1d3c0018441009204443b1804f0f621cd42948109072616440358df90c8a2144215850502763132220c0490222000c02787b10a5200cc2208567021111063d881090bae0e4c53784dd1c7a307c45286bb0d5a11045b74111800614ec39d8529022214fc3a791610092149c2eb83931822164403583cf02ce071c1c0453f8e9e044402480030a761cec29485270bae0e4c00d858318220f3c1c0452780920e4c00d8c3e8223000c0278048800714a400180490a8a00ca001c5290a4e399c29385290222))))) (q (q (q (ReplayFast.packedGroup 6 0x54c110829585261df4176421d867602f43738253055e12f41498449077605fc037408b8792022c4a4402589d6009210bc8410705009626b802482870cec1e2821d14ad009603d80250866009410b814284530bac149421d8efa087414a414380f63bec0a141c58006071210bc02500d601ec0018efd038b39bc723419f86760bd417882111bc5024e00982111e39009603d802510820182012c02507ea0e0a012c00300f600944208932804b139c012807b00c2067c0ab8a91078a137404982f1055e02f20cfc39f033e000c3a581ed0d0a0e2c574419f879a0ee4001874b03da07141a888e30c861aac43b87df033d05263cd815702910096272806100f6009414f807b000600940308383089e085c23e80bd023a1b9c114866a842f11d410b835c84c7098c14c414982921c62250ccef09410e0e001874b070514761c5839318010e0e0f680030cee1a141c1407b89ba147403d828f06e91476001838b07362bbc3578ab089031204035915d0b221914282855089cb000c74844bd8ce2094c05c444d871610d621a8b7f0d562e0a21ac6af0d7232da218c18b0b310f3600186fd086a1a1421883cd15e910d60018ea70d0a1bf21cfc00307160e7a218cb030d0a33f2210ce1908e9103e22685fc88130e4c5b0439f95ea1a1465e438387162bb2187c5b9061d0dce27282ec84bf031c19d822111fa20320a6c5050939050e001848080c3000c499405583ea097a013d0c50eea06aa001c02700060154030862f0706013c08287c915122b24112839f044e18bc399875d029a080c00f811b06f237ec8a1838d065e1bcc0a1414d8e66103a030c02700aa01840018225029a3bec5528ba2861f1cb42f78a85074901861878061097a0e7a14aca9f05290d96063880c861f009c1b980551d2a0944001830f044e08541b2822109622e8a1b9c003057201521b2c53b02360c041bc430f80062a940138055029a0b4e1c983648597108489d414d814a1ba405f8f33017901860a6802700aa000c12a862d0eba1ccc7508e5300cd01561658061004e0154001830f05a60e741cd843485a7086c3ae873305a6192c2078e9f02210c3e1b0805483970e3419781c98de612320a7c4fd061d033e1ec83bf1bd213f4218406180aa009c3ae8003177a033c7fc81050f9201840e585470287109c24640cf80aa000c75c82cb17462adc00140558596033c0018593004e050c16585450ad6053c1c9802b156e01520a7c62d22762bf43ae87331ff23bb432b851d03920dcc55b814f0811164e16580cf0ad6151411881f50006009c16586571c4d151616580cf0ad6000c02186d28287050c16580ce8287009c00187330c5a1d7439781430a8201ca0a1c0270ad6050c00187330eba02142a24573898a06c22b5c2cb029a033e1c980ce8a8303ac1bc42cb804e000c2a082cb06021ccc3ae864b0e5e3d9c08880eb0a8b3e541bb42cb804e000c05f8f6706020b2c89d40a58f36029438c4541804e02fc0018f670c9e0c04165453d8056149e35490f086cb015401542f786ca0bda067ce11019d0b362e282cd22a512f60138313817e02e2166c31d06f907ce1898dcf0d5a34da05fc3dd0dd63c92019c42900d616440f94027859a02fc019867b00060b340138105044a18bc54483930d6a2dc2019c003059a1f240138105044a18bc544803307262dd421384b78d763092166c003004e0a3c1c98089096e00cc00180270726109c14782cc896f000c0138a3b051e0e4c01580330d5e2dd205fc003004e18bc3e4875f0e6609543ea83fd1d4202fa1cfc39310ba19ec6f043658d521ad45f04343947a1abc4da43138d521acc69a42cd8a4e3092125c7330ebe04143e4854f1592103a0efc62d168102fe3fd80679592089c0114027804e00cc166806700660b341258027859a077c0018361045e086c01385970a7602fc08d846302c50b36019800303be2adc75c8ba30ff6086c399862d045e080c89d8061218a065c78082d083bf0e6c01981df1ed605340138597000618b416681e900e50b36369804304620bfc22a87d480cf1a1c33f839f1471009e16680670076496400182cd0686086c033803b004e02fc189853a868700cc0138365004e00cc0efc393019f2b5433d8ad880cf00cc013800300ce157c0678429051a07ca00ac0210029033e1a181df0cf6033c59d41df83be2cfa1a1c6870cfe36cc2b68d64836f43143ba802880cf06dc0018067006610a4329822b0f920c161828ba284970e7421a41b7836e000c01380671ed610a42c884471a9e463438541b780063dc4033c03300ce0b340db824b000608ac1a1826e886b266c33d899e8497000c16681b70496019c317822f043614ec399875f1d410c4e8b0821b0a79092e1258033004e10d41668003036e019c3a58313084e2112189c3130b3a07ce0f9870a862708bc10d837b024214ea125c1b71e0206dc8b08003059a086c01383130952046c1254313804e0b340db800305a708bc05f41b780060b4c3e48427059a06dc013831300050b4e7b58033004e0d94019802700060b4c2138845086b10d45aa42d3804e0b3400182d3088f08b405fc0bf22750b4e019802700060444086811f05a50b361b082cc886b19ec5a643d7803e14ea00ac01f002a14ea187c25f061e0bb2166cf6b00060b3432940678066009c0018067084e) (q (ReplayFast.packedGroup 6 0x25693f800c810334040028369000a43143b783370e31016e08384c30045001602d80050abe16aa03dc0810c7e3b1200dc3dd171d00162018f010e6e109402d801b015e01ec3af80050426088c13c853f020d00160578005012a113406a4095884a001404a83cc80f71d2c03d892e815f0d84212860900b6157c0f48107095e0b0c1e6401b8ebe1cdc05780fd00360afc8b0874b084a016c1098223028a157c39b8279095e1cb409085570be6035200dc74b00b602bc00d41458abe066c0e685f90a0e114a07ec0af00b6157c212874b06ba00143b7877501fa051406a85f30bb505163a5801b80361ae449740fd8abe066c07e81cc815f109402d860906c2084c2af873703d21d7c08380230f5e1a8435386f50579016e02d83cd0b8e052202dd16100b5025639b848706c2084c237872d0efe082c01e83f106f1016e02d839d073d016e780805a80ef13043814063899a1c0a02dc42500ee016c12a837700c6464431a835f0cd901de212805b04aa195c031405b884a1824001837100ee0f341c285c3012a234402d4095879a21dc44380af028a1ad46af8d95059602520a2cbad1782296c20981710822028c235882e815f221c43b86b10d72051c5d88bc7012b028c209846b082220ba03bc42500060e1403b805b8e42016c30c8dbc80b71ac402d4077879a125c201868f11a2235c4038877110e204c0a2849f012a357c6ca82cb1542104c05780a3082201dc23590c50eea12aa04ac6b5175a2f0452d84f5082645640b88e3d0b4e00d404a414591ae204c0a283ff0c250dc61e68403084a0dc41b04147828e1ac435c8171178d0dc610986090e6e0dc40f7811b06f2082c1f8c20507e1121607e90c4884b12642128484870b128c35886b917210ab6156838521dd128e5c686b519f1127e6d786b5179910963588498829310940a441ff8f361b740ff878e8933392435a8b94890b1ae45c243ff828e07440a24385853a05a47ed43638b9e1af41b1433f87ca0ed219bc33f09ae0cdc25187150a621a921b4c6e10171051635c86b117a104e61ff849f086d04ce099814502723e3a099cf9d02663f6206ac38501aa0da222ec45d0fdd05260a4852a89030f441e78c7c828f1ac435c8a5c827b04f40a341879ad2061c66e442f88920b6c6e442c3858610ba23acdb70d6a2f4a176cf5705d911be353834b0d410e7e1cf89b50d6226ba03dc6b500f5113626d83cc87770cdc05c41178776045a224c6b30d6234c206ac6b50d6226bc5c68bad17822f3406a8a5a870b0e141cf4369936a29745c88bb117a203545e34285850a0da221ac2bd06d101c66b58ccd155636940388d0a885f12143534421913216c21e6c3cd0d6a1acc3588b9e879b0f345ed86bb1a5d0f3635b86b917490eee35a86b91b9109d66b882750c4e17446c643b997da1abc6ec439f8d6a1ae451943858d6a1ae45508daf19f2357c06a8d948707255c284802286db17fc871436b90b20cf21b4cf970d450d2e18c82bc867b041c35142e185c244aa17fc2ff06da0da47fb42ff86d64212150ca3d0d6a26ca134c72d0841061e1508bb281bb037427741598ec216fc0ac40078b7209a42f783a5000e131c247846f003e061a134c3d9008d04de134813685972a840b88d9484bf0e2c12f82ff06960cf41cd82cb15dd0d2e1c584350716097c19e839b1df62bba17fc38b04be0bfc19e839b051e2bba17fc25f07160bfa19ec25f19510bfe65b86b719250bde18e915284bf097c17b884107160e6c357828f15610bde1c5843504be1d2c3558efb03d9097e1c5874b05ee1abc354889704be102217bc6ab1c8d0766283833c810f0764043425f8f72054e0a9825e815b1e8c2f980ad1075093e316820284830d2c3ca406980d230ac2b38c2e829b10bc120824f029a209a139c62d0e2d0136026827308150bce8a38bd48227044c50b8a0885d71d743cd8ef08597089455241f39a2207ca14ac49905661f4213ec7610709049631c812484bb18c4165424f8a061b6a114c27d0d45087e3b1850e843b07dc32e42178e6a371a102c20518dd084628e87e6833f28c4358819e83e7232453640639df6018a06fc2f505e60ccc162406392be1134201825506ee018c78080de8293141428184af06c101861df83e2804b00940a4867b0d0e01841c5814900061a040cfc6a9196d059636080c880c31aa40b28ab70ff601841108ba282cb07cc17b9003169905260128003071628c401280030e96225c0018025051e43aa0a1c31d05fe0972018c0310e5d04c615982008137089c6bd407b82ca35342b88a1480d315b42b18c3c80c31aa442b4025804a4584001807b00d2009410b84dd028500960128060812715dc1444025804a000c24084dd00f60cec03480250006024c04d821f0422126409887750a2504c603d80690676137404984eb09ae0dcc0a4847081370a54149877d063a0bbc13280130971024e03d84dd00d213ac19d802500060b1c76582950126087c24c851280d301ec0f5806109ba01ec77d80250006120410e807b09d60094114821f191a084424c813100d2026a098c4eb0676067c1b982c7254619c4463813084530cec11482930136093c7f9805d0535087603d84d709d6087403d83c109d60cec1b9829f855e02e20e2d2a3052500960e2916100490716030807b004a0f2400181c50676) (ReplayFast.packedGroup 6 0x12141e680d50f3a17cc2e185da819f01ec1b08071000e03043ae80cf03b101ee1b0803d000e1cdc08581370afa03547628fe703f201ea09bc3cd02170d84038810b000d03063ae8441018212d2085c75d06f6033e0908440807b07ac01e40c18316030201ec0070eba1c5c002836103f200f411a80b18086024a01ec28d000d00c600287371145001e0388031000e0efc6f4400783d6057c26e803d0e5a00c40038f0d0806001c55b815e800f001c0af803d0e5a00c40dd80b101aa3e6420140b182be00f439688d90a8e00f4396815f11b208bc0dd80cf0162007c075830b00e2109c6ff876d021502c639688d9045e01c43ae87370a2203f43d7885f0162042e16683dd0961033e01e80050e5a057c46c821b00e21d7439b813b0c99001e0af8071026e001c0cd815f007a00140dd810b00e21d7439b872d0162033c46c41bb800e3a0c0afc1eb037600c40af8f111a0106ee0af8f670062057c7888ba282bf07ac01e872d00e21d74002873702be0f3405f836100aa1932085c3610053156c16b400783d600f43968029000e167428081bb021600c478685230a42140c0eb836083771e6c37181ba82170f34003859d1be200a2003c1eb09b60d84002810b1f7a156c014803d006201c42c485111e22001a085c029156e00a427380311746011e376838c805300f4023859d0a42148c2d1803d008e167429185210a02140c1b08029021634040ebcdff09be25aa085c071006200f43968361008e167428280050d461bd4085404783d6057c1b08071000a3ef40eb804723263ad20ebc36102be00147de855b007a1624288415f807a0d84038875d0e6e1cb405880cf84361cb400287371d62193201ec1eb00e200f406781d70e6e3d7c1b08005046a010c0af41d7819e00f439b875d000a0d8489081eb0ab608d401d80430e15057e39b8f5f000a08d401d8fbd218a3ad40af816d1ed1057e19584688217015475a40cf8e6e1d74397810b0b3a1e740eb830f02be07f4067878f0bea18520ebc10b09b616720afc361007a07ac03880051f7a3ad2067c0050e6e033a085c2e70eba1cdc1b09121007a00142158242819f3e0c6ba403d8e6e1d74397803d0c622ef41b0864b045e1c2c0029258807b1cdc3ae872f0c662ef4002803d1aea3abc8a9876d0ede1e741ae80290b3900f601e859d08520b9a01ec0710c220dda018c1eb00e21d740028737007a0efc06783d91bd62dec1be88430c6a00c42bf403d80e21d7439b8881021600f4396864c8217042c75e876f06b900f6440875d040a381439784f706fa1bd40eb869f007a454c3b685b480bb01740f0815e8513139c2e6427f80ae17f2038cf0100e100fe01f8bc484271bd437980bc83771e3c6cf840f0cd505360a68d170d762ec20a6c6b50d662e5a083c39b028d01c68b08070815b32fc665407180e205343cd80ad0bf220ea056c14d07ea053426e814d00e202b40dd825f020e17341758ce4820f01c413f857b051209143ba84ff03761cdc083872708360d74109802303f22f52083cf370c96041a13fc14d0f3601c413f8f530dd617e41ef879284ff001417b81bb829a13740dd41ff8eba13dc20c41bb8e6e07fc13f8a51078a0dc4175414d800a0e140dd838506d221040a6805087730e1c661414d86d20ee41c28005043a1ac40a643b9870a0ee42244385800a43ac1cd8384877321041b44385800a0da4420838b0d622baa1b4c005070a06ec1c2800506d10e1600290eb0736001435a828a86e302cc19a831706e6129c178435f86be2d5a0fdc38d041e07ec34e435f8d5a2c3a19ec3711a5101c60f5807085e7121c2de877f0b661cb43c387e885a31ac4875421d8456002a0a6cb49070e32ea0a3c38b0d6e2b82095c21d157e1aec5864071800a0bcc1b08071028e04ac12f83f11c8a0e1c35c8b86825700147de86dd08ce0d7c01d812b001205720a3c425022d01c603884dd00e20e1412f8ce480e3051c1b090c5000a0b440a683d7039601c419e83b9070e1ad45c3407186d201c21ebc32904bd0b46002814507360b440a2436b88221f22168c21d21d5051e0a384e70899051e27382d1028d0da635a836a85a30e6c112c4db0289051e002814704be072e1b48b5a828f43141b082d1039617bc2a38489028e1bd411241cb89b60d8486282d1000a1dbc117821b07ae072a1c2c79b0dba18bc1c68f7707090fc612f8b570d5e2b021c2c4791dba0af21b8c5611a3d0dae7678ac080e336940388e0b1b6d0da635a8ac086bf3ef41b5433d890e0b420a3c147071905160a28ba70d662fb210ec6b50d662aca0e5c1cb126e087424a87948053086c117842900510cde211855a85ef097c57942f3800a2bcc0028e90851f450c8a940e38b96038a002c9590009014646a88ae800b001426e8050800b3bec002828f022d0b2e1e6834501b1089627480bc80a3014477d8361044a3402028cefb00a20014862876f22a20362161c9391b990afe1268251086909fe1ef8a50848336146b083af1b61088e35386a10dea11e20e4c33d03921a9a109c50b05e507a61328fe905ed042e882810b22a5075e15e91430d3602ec0e1879680e3075c03841498d461a9431d848c828f1dd43b782410b61051635d86b51a81001677d828f0009041e39b8e0e81fb100441140af84aa09fa040d19106ed001600284dd0101))) (q (ReplayFast.packedGroup 6 0x48a018c04d051a1374018804d128a000409b917c809b45e4018c0310382137414640318e9607040018641051a06fc1e485cb011e05bc39a83d5035e013404f87bf0d56042c44a803100b606c20dfc00303b207043a5881d12a6159c3a888d7102606fc0e080370519070613681e10792070403481d900061d44091808f0d62090a0f0c1e10d560fa20f0c2a10676070400180f309ba01a412688d710261adc1c98c1b03c230a2150c1c100d20764001875111ae204c0df40e192da03820e0c06b038200dc09142958e721cf41cd8b2a82df017c3a58953103a2ebc39e816f0ea10a460e4874b0006254c40e8baf0e7a1d4446b8813037e0f24047816e851b1d2c143c6b7029d021e2e48086849b0e4c495415987820adc0ac8be482fb1ac40be42438726316c0b78c34840321dc41e88a70c9229841ab8515118506fe03486b10726316c1468a7280d30e4c03440e1879201ac6fc85910c8a10ac20d872d0a0a12cc037824d04020a4414a82dd01c1056e1c98e1482470e4c0914147802206045e240e18b2215ba046c2b10d9d018e03186a080b7121c3af80e1011a056c3d282f31ff61e1c0c082b500b502c62df8c8507d9017e0df839500d100be0a3802f0d02017c00284dd21d5017e0178681028e1d2c26e8896805f1d2c01780b1000e017c26e814681631d2c75680050d7d00be1c5802f000a1ae40f580b0805f0e2c0a382430e960a1c41b802f167a17546d38567014e08a214bcbc307d611b2017c74b050e20dc0178b58850f1d2c35884e7112d09ce0b885e4848709cc121800505a1090e1218273828e097c14382731266030c7d7427387161d2c0a3800509c220dc0178b5904be13843bc8272805f1d2c2b686d711ae204c017828d83a2184a143c38b050e001435c80b0850f0e2c35c84088503463c1b1846c84ff0bec2c482728187121c38880c3012d095e12b8b3280fb121c03e84b084fb09f439287e90dc2025a13dc6b1077905662438f9f01ae1cb40ac4273890e029c427815a84af0f4c57f421787161f6a0ddc72d037501561ce805481fb1b7416a40838b52020c07e41478736085c0a342438e96017a114c39307162fe210bc74b000a1adc2f5420584aa387a08fc6b9023d076e002894483af1d0423d41b38c5a04420d8c5cb0a990686347852682b30fe41fb83ee829f17dc5464131867233a2091c6b70245047e35b8b6482333e7c08c848c81fb1cd427f811f1f21037e4fc8a8b019e346a05fc0fd017d02661e48158804b1fec01281b30132132432840d58726385a04cc429004b194c06a83610e96075c012855f013216a415c864f03b63b9422584590b420a6a04cc0250366075c1e480d506c204140a780df026e45f40d8402583ae0d84012810505a60d843a585a906760262012c1b303ae0f2420880d506c20094082814f01be2ebc09b917d03b2254c78c875081bf04141e4806b0c9e2bf4396813101be0ae40d0827a82631cb41e48af70261053e1e4864f1dba1cb4254827b1d2a05fc9518365029d04de09b814e82630ae421684a902f604dc09841fd8726057a0fcc62f0d4e13441c64031878200c20d9c361020a0b4c1b0810503ae1d2c21981b283c3307405b8a6683b70e4c14b41d98e7a1cec14341d7820a0d841ba41c9873606fa0ddc3fb0d4106c65d7856312a506ae39687291f21066e27f857b023e18020c5c4c108e1057e0af84b716e905b635986b51739057e35986b516c905761e082b7045104ee41980411f6d01de24380770fd1015e02b8160826f13f412b828082171ddc0d881db0f4903f635b86b915650096082802481ab041412f40cf8ad221fa05fcabb0d762c1a058c39b156101ee1c6820f057a02ec0cb407186861aa4150405587362662018c3d9065a37a2003d1611e02001c1fa8071000e00141b080bf00aa033a014c4e302cd009e39e868a800f01c403d8007004e047c11d847d089e1cb45b5878d0cd5009e0f5802700f600c4014402786c200a4038807b04b2009c39b822f049d00a603d8657080601ec1b080270eba151c5de402783d60d84013805900f6001c3ae80050e6e03547c180fd0052009c39b875d00f601c4003836100b2035407e825b0162046c271815c81fb43143ba8005035600f40da40d5a18a1dbc8a9878f02da058c0ae861704fd009e038873700f6001c74a802706c21d7409b80b18c5a02c489d407b800a01c4003807b128a0d8203dc005021601c40f5807b06ee0f7425883cc80f701c400383611d2a1cdc10d822f00f605ec101407b8e6e1d7403880071d2a0d8403d80b106c208bc10d800502f60ba2058c64b01f901ee0f5802786c200140138451042e192c5f34027800e43143ba8361004e00f60218d20804f009c0f58403000e01c41b08027000a3c140fc81eb218a1dd419b837707ba11e474a80370391009e01380079e0200f41fa8006806322047888402800f07ac0038071090a02c403d803101a902c61b080b1000a01ec2c5804300b200f47388006806300f4003836103d600c2058c1eb000e00f409d80b1026e00f2058c0071a8e00f2018c75d04e613fc058803082771b8c71941378cae100a01ec005007a042e1b081f5232635d431b9152819f0c041bb40c18a860dea01ec1eb00e20c4c01e407b86c2001c038848500e20304003403d80e200f4003807b019e) (q (ReplayFast.packedGroup 6 0x3e941c8811e816f17fc05b8fa2819725d435a8112804f009c3178304816f283c1c8814a804f45bc8ca80272275027e0098060810f315c1c88a24810711cc1db4061873e0e445b786b518c9009e39885230e5d004e0bb80270246004a01ec31f0935004e00981eb0079012e1a082fc807b05dc00980070106021c01e823b22fa076c86283bf0bbd00f60bb801301064584013804b010e00f40038f010d72297c5e98bf117762ecc1d08b92807b458400386410f6243143ba809f007a018204fc6410d72297c5e98bf117762e4c1e781d10bf6175c1c0855f1d060362043c3610025020e0bb804b004e020c35c8ac081071ae41cc89b680c306d41bb823507c60c7c092401382ee012c009829109c20a1a02dc6bb029d004e148831302ee016c14a804b05220a34013801301060184286823b22fa014c15b82331d66464c0c180b680c3143411980d702d2060c1e5806081070a34330802702ee016c0258b5f00260a5440e8291051a190407888e910261adc6138083010e1432041cc470bae05f43054013809605dc5af802700b60a4414a828d14ea020c04f850d047645f40298012813f2074623850d056e035c19183cb11d60d42041c04b02ee143401381770096207402d8b5f013e305c53a82950522020c61b80cb059a314a065c3cf0baa09cc0b880e681071d7c01381770096207402d8b5f0106027e60b83cf14ea074462380f10e82175c1d388e3070230dc443855f11f20b24629405b85220c4c02d804b02ee143202dc05b02ee012c5af829505220a34013809f00a60adc11980d702d2060c1e58d99088a04548be8eb3232602de010863d0816046204fc28d0cc2012c0bb8b5f103a0a4401381150e820e3c58082a1069a0f3c4718847193a2b740b4829d1da62d4431288c309e613e458e80b71669021e2e5808f0792021c18681af013e063c0ba816b083d016e025817705220a5440e805b0a1a009c025817717be2d7c146805301ae032c8be80139d66464c009801d02b220ca065c0d707960adc08a8351064623aa02dc04b02ee1434013804b02ee2f7c5af8295103a0a440cd86b7029e0b4408a805b071e2c0458e8b3503a204042ea80ca85a30e3c5808b1d079e0c1a0cdc04b02ee0a34148829516be207435b814f05a2016c0cd42d1804e012c0bb8bdf022a0e3c2eb874116020a840e883cf11c60e04443855f11f20b2459a42cd80b60a1a14ac177004e0a545f442a19fa62c0214ac04b02ee009c35c8ed88523009c0bb8f4702ee012c01386b117690a360bb804b0b5109ee4c58391155d096613d838f04b109ee13d8aca84fb0d9c1f58cd484f70e444c9425987322702128c399139508161028acc84870e644e1420587222652100c201071e0e644e942019436268a0f0c99b07222b520bbcd3b02ed076631b858682ef0d144ac817683833ad48c98f6882ef012c0bb41bf87320e3c4d241bd837a0e641c789c6837b265c1c88ad082ef190434c405182e2314a025c177068a012c00280510c820e440de405182ee0d1402580510c821872025c1770f5a05dc8ab81770b2a012c0bb834500a200140df916f0abe076435881c103920e440ea8c45074e0f2c1e7827b01ae30520ecc1d90c4a1ac452189cf1452285439f84f3037221dc4618357075d07663588a3883930e4462d404b82ee0d14028800522de163c0e48391009507263588a0883830e4463c41bf8ebe1cc412a86350c9906c60bc86ad13f505de002805102ee1adc26e89fa82f328fc015417780a2001401386b102f104de4db839116ed014602883b3004e048e27384db05b501461368050818713ec064405b8002030c13e40519a7645e402d81b1038206fc03580050d621044013864118ee36dc6b58dd51b1605dc31284f30e8a048c0e48ddf00a2191c09b8d0b069a0d6c41a8aab1112023c36a840d1b4907262eb81d70c86191c1f5820109a9048e0138122837f34ec0df41c19a761ac402d8005004e06fc6ea91790c4a009c6b58db718ee19040bb8d8b09e61d143ef887510161edc685811700a21f6409b80d706ae1f846ef41bf804e190402681168363009c69d82da82fb31744548c368247190408b40b78b7602da02dc12300d605f402d80b882fb00dc013859122de0b6a0b7c4f705d904de1ec80d68037006c2584123806e009c32082ca81e331ec62e8c471fa6305a05bc5010841018663d8c47088a314a018cb990c16271a013c03102460014013839d07361ae44c5403180621d2c0918007047645f418d8061218900c609180f1004e04dc01886b10d7200141cd84e1157d00c601891610e96001c0028027000607243a888d710261ae41cd8ac3156a2ae405b8a46826f00dc078412381e21374013839304f5047e4b3802a81e3009c07880050c820e6c05f410ba292059a078c0270726047a018c74b000e001414a402783d6009c01884dd0e961adc4fd403182fa009e018802701e2009c0558030804f048c085874b026e00c41fa8b5f12a6000c40e85670bae11b41e5802702de2eba013c00309e6242c013416f8cbe16441b64137826e048e26d8122826f042c00189530e7a1d2c40e85670ea2233c8a5803102460a442e385910f7a0d1c278839704b20dec21c866e82470a34085c031009b095474a8e5300de0812018c03109ce013202dc25106660a62026c03109b6) (ReplayFast.packedGroup 6 0x175c0e88567079e02da02ac01b03d6006c0198013000a01541cd811680b72aec1cd8bdc80ab2aec35a8b468067256400d402780aa2d241cc8a348037017c0198597004e004c1d9801b00d2016c36987fb0c5a091c039811b02c5016e02d84e70065016e00d803300be0ecc030801b0066017c1d9801300d2009c213805a80d321843ab405f8066006c03c405b888e194a019c01b00b60d142d4803301560212019c01b0066016c1a285a9103a009c03480b500ea017c041811b036644ec32780851ece091c1bc808716bd021600d803300b60d142d4802700ea007c0088afd009901a64a98ea480b7009c0198afd00b50186034806081072ebc747405f903a017c6c38ea480b700cc02d801b1a76018404187c90109021e1e581d6810b018435488948107006c69d842700d31acc0a7406181b2209202dc033003616a40de805b0da610443d6915122de08043b2855f01a609648ab84570106216c35e80c280b7006c0de86630b5200cc399805b22ae0c0c04182590f5a13cc2b082010bae1b1468280c3021a10440d5913a80831ccc39687290c620102027cafd004608b40c6404d8046046c7588e9480830cc401140338036004c4308032806f159c6d340338066006c00987568067006c0098d3b123d006e01380330676006c020808b006e08845448a3b02f60a6c23284591dc901060138033086600da019c027008200cc00d91790082004c7a74041803600dc0209157049634f2020c027200600de0098037003645e43e34037a2ae006e00d84e7006e009c0208033844200ca020c0370006006c1a28013012a0214026855d0082004c00d834511ba00dc356804f1b45010639e80f8806f006c27380370036009c544863314760cec063822105ea01043188023020a0a4c1b292a301d21cb41bc83b101dd00de00d8345009a02b4009801b068a00dc02788dc809b137400d403780360d1400980270f8e01343bc801b068a004c0138db11b0a1f1c6df806b010e01a401b81d703720f2c1618061092e035c056408780d603842c8810a80672a94012401b804e006c1108033010d006e009803311be00cc00d8013085e1acc2ae40699862358201bc4a10ac23582019cd3b0065006e26d8033006e25b40098d3b004e125c026809b00d2006c46e4069802602543a2808511be38c447188e511a6018400180690ea1018643b874518ce25944b08d61048215842798060806f009c019804d1a76004c01b8095013602143a2809f000618140348c310ea213cc46b85b7102604042c18612813f319c551891b1ac1026e2ec8dbe812b04246c240859c9a36c2019c027006616540428221010f400c29a80251a790216019859500261f1a01fc5410e5d00ce0138033044200fc04280250a6a06c2042c027200600ca01fc027006628ec230916e8067004c3e391510f32004c3a58087010a00cc4918e210bae3f7c01f83cb19462d9a019c55f0ad245bc51a4027804e139c01981fd09b6009a03cc5950b51016e0f0838f04a100ce01984e7004d00ce01385950449009e013803300f2033402d803300f2033435a80d880f300cc013809f01ce016e26e805a806701e401980f704da0352019c033062601e607b811501ee004c03c86b522e500ce07b8003004e040c01981df04960ae4090837906f60f2c8bc823d09b214dc1f484830d961ff2019c103023203dc0018027022600cc62484d90ace01ac04d824d1e5e30e446884f310ee146420887c90962337a019c0f70206046408982b9012a000c0198069049a233c46b90f910260aac17c8329018100ce1ce8327006610a40ce815b173213240f98bc2812b007c39984d7156e02bc12a862d091e0254750411981ee040c08ac11304ce057c2138aa50f9206841f44113872603da081c0f700263d3c8bc80131a4a1ce40018393187e03e62b385d7052d03de013801301ee36c407c8bd3022a1f2421386bb1a5103e607b802708e903de07b802701f2092c8bc8103026d03e607b80270026319c8bc8bca81ef039c18980e7004e03dc07c809b0226045626e8ce482271f2420884270226045435d8d44822b1f24208842702261aec68c8d1f067a0ea2089cbf117762ecc2b083a881f304dc07c87c902071abc0bc40f9884e1aec4fd40f781ce137416540f196ee1ad463b40e7804e331407380270f92109c0a2409b8b2200cc7b887c3013618b410a80f881cf009c08b40d98726236a066c39b1d39032e56480cd04ba008a060c3e90d5e3a1205bc73f0701027e76c8b7680e318bc3f440279a76009a030c0f702060d5c3ef8355118500fe305836f13f9009e3d68027068a02da013c345004e01848a8876f0eda465413382b9007e2e8c0388aa5072214f201fc7310c5e0414194872f01da00fa030c013068a0182042cc3f0722284a013c731013e009c316916f22a21d943fd86d3019602147ca80c10c99032e8a886d30ff61d94316873104aa1f5475083fd00cd009e01380cb013e1ad4354816d06522f3a065c1c91451009e01380b78cc61ad40df827a810708141c78242804f455c06c809f22a22b243b781e30e62020c1e5802701960ae400880b713562a6c073836706520532073c1d500e103668ab809f159246540f18731004e0ae400880cb016e26ac54d80d90c5e0afc32640d984fa186a05bc0b7040618bc37d807117d6)))) (q (q (ReplayFast.packedGroup 6 0x1654018409f821a163c08540319382271c4e1809f09e600c408889c90226077428c4113882e13744df4111938606e443b87df08221b4c3e489cb00561b2c025410d81c22742018c9cf00623d0c4e484270f920222018c9c11386027c3bc89c7137e00c444e804b10ee1b0466987df00560dac4e4410b81c245c44e8410981c238344e8410386061ac44e441019d82193a07dc37f0006332207cc0030bd503de1c3804081d71e7c04040e989220202071d1510101032e3988737010101060018c07019632ec4208b8701c6000c4208b870d76010464b40e38d5e3322065c003019601043558cc88197000c79e40af815e000c6f680cb016a02bc71740cb816a02bc00280cb070e265a065c389016b02bc00180e3016a37b45fe8399000a2ba205ac0e3019602d4075800307220e6407486b916c103a600180050d722ac205ac0e9000a0e6405a40eb80c2038c00180fb01d6038c35b84dd020103ae07585d70e82038c2b480cb000607541c8838107960f3c358819f180a3c5464440eb80c2038c3d681028197000c07580e300c21eb408180f704ba45845f781d507220e645fb8ac501962b240088109074e03e2084c3cb079e132c5f9410380060e441cc8c09000a2bd207bc0e301ee0406001839107322fd40028ae081ef038c0ea806101c6000c07b80fb87220e648ab8bf9000a2b9207bc0eb01c615a43a085d70702000c1c88399079e1aec35680f7000a210455840f797e62d84389802a81d701843d680e3000603ac1c880f717ee298c60480fb04fa03e68ab8bf881ef038c1cc87ad000600145718a4b15ea03ec13e8f5481d70c0c03040e980060e445ff40e380c2038c2c7800301c645c44f286b10606277a073c57922dd038e00180af13ba275c07089e70f5a455c4f489d901c6277c35b86b113aa13744f240e38bae13cc2b0860b113a226c43b90f90a32104436987c913c2366c4f140e18e960182057c59500c100ee001803a80c302bc03040db8016009206cc74b01ab000c44b408787c601b202cc74b00c100ee6fa80868013194c32787fb085a0024088812102f5002601d864f0c661fec004826104d500ee8ab8aa5004a04141af40098012455c1b08080801300ec20e8009093a455c040403b801200ec2994009a2ae016406a845922ae0474054808122c2002446640d581aa161408e845d227503568ab805880ff0ec4900407b80fe01ea069c3c7054d033620a85250385013e194825d0b96023c1e4804f035e060421380e281930ca40fc87c8818f0f0c0bf8ecd05c238fa05fc003042202fc0028b508187000c3c440c1855e0bc205fc003077102de00181ec816b2664001838915d502c647488130bae074430740af800a0162056c00316b102ae0018e468097175c02540a1800608a44a78c46813f15942b089c6809b0134327406380c616ba04dc20f2222216a04ac1c71f01022e3178713056e3e340ae8f990275021e4dd83871319021611682190045020e00189328103000c3dc406d89ce000c48187c908c2115425d819700da342448187c901021184231862f0ebe1ccc39780eb0aa2049a040c9030f9211848b8810500da12ec0cb862f033a118c021873304060414097821503ea07dc1c6871502c6073417f826f0282263a03cc0431cfa323410c80b080db18bc3af82e50e661cba003c003000e1ee202cc00306110156001802e809b1374273806d00b2013401d80550ede11fc4408299218a04d202cc73300b21e8c138805480b30164036c2bb017101660fb80590f9212a402a8e9b0eda1dbc0a3910880d3000c16f40618006382202fc00304bd016e001821080b3005c75e405583ee0af423f8f751d7901360fb8239000a2162020c04109ba3332020c3290081012e3e980c880831ac465d403589e61cfc2eb85610192030c68288e311ca23a443b882b10260ebc29c860d006a01b421e8282801b0f84006403f8a964482019cf01226e08da00dcea71d51005619f83110141004e06d83488007006c59280130006006c00a862d096a193a00ac0030036004c00a823b22fa43140ec83bf000e177a009c01b0006004c002873706c2431410d822f0ed2010413c40138006006c00a81db06c1000e00d80050006004c1a280071e0243140f5852d06f60ddc8c8804a804f1eb40034013803643143b79151000e006c862876900260d8410d8f01000618b439b80270da6107425481990bbe00fa013c01b218a1da4009836104363c04001862d0e6e193412d86d309520f8c01f4013803600540098d3b000d004e00d81eb22c2009c2268013000a07ac02d8f0100661ad42f1403380c22d22013cd3b002b004c00d800512b2009a001c01b22c2006c01980031082005426d84e7028a0e6c002812a802b006c001805506c208bc10d8005002a013202ac01b000600cc003805f0b3a0d841178f01000a070402a801f0c961c2c8e48059010101560028361038243143b4873700a9017e1b0822f043610a40db40558c9a464c01f4003803607ac009801b000a00cc02d806900aa001c780805f00060e6c35d84e11a61000e5908b4b16922be458a8003079e158c23686af0bba2d1405f8281165901a602a801b0066001c00287b103d6139c02fc01300b6017c1cd8061954637346c282c31b620c941a881d10e91017e5908b39149a2d2c5a48af91686) (q (ReplayFast.packedGroup 6 0x30c0018b8b24ea03041f240c387821d8c39983b700ea03b43974069803218b403481a9018610cc06380af81d602ba063c069018610cc3e68075030a3dc455280c70101030e03485290f9901a600c80c3078218b4396815100321d8c57e84e70e661c1420380cf0eda1e7c2d7815504be374403440cf8c5a00641e087050e320cec0714019803202e2039c62f1eb601ca063c3c10ec60a2416740c5818a3c8407984bb0a91031601386dd01d102f611688ed004902c679480be80830e1c1c780b107360102058cd3b016902a635a8b7c814f0a94656409d80062b9a049c00317f5022e62880031c590226001874680331e6c00c407d80fe01f203dc2150c5e1f2411188ab00f501fe01387ad023501f603f807d18a901fe0018005166e0e1c658407d800638a201dc0230b3600ea037c0270f320202035c7431171005e27383c30306005c317804d225501a613a8659017d0176110808a80af139c04340518b722e02024c18500d100de2df87610e6e060c0698a91018e0acc0f7807f1cfe1ecc09840338046027a017c02f0e961adc09286b109ba0352017c005005e1ac408a402f8006001426e810680470e2409680b4802702ac0908c668023014460b400181ce01840008092801b00bc055400189fe1c9c053841b0002395c2dd800d0022008c01b881880230474011400d8c7a0ad403e4001a2ba029c008803309fe1c9c00680010e6a05ba008c4ff0b1a09140198011083613fc393915d0aee029c00082ed0112047402480570025012695d82c501660652009c11d000213fc393915d014e0bb42bb83b7055e017417a81610b42055c0094033801a106c27f87270aee1cd48908023023a00dc0b140118066009c008842909fe1c9c39a800d224208dc035841b103201ba008d15d014e15dc019867d083610a427f872700061cd4024844b089e00447e39275017a0c4418b82ee802300440c4807e809345740538577006619f420d84ff0e4e156408e8a87009201fe7848022809300cc27f85770aa61e2c8ae80a700061cd40ff8fc702e61552019c41b006613fc393915d014e000c00082ed013a0c5c1f382b31d26008a01fcb8b06e500ce01f841b085213fc393915d014e000c00083ab009202a408e8a8700de431411b803303ee4664971837280930eac2ba910a807f01fc22c80a7080a106c006800300021cd4024801d007e07c407f404989fe1c9c024407f8006029c8ae844b0162106c27f872700020314011811d01de01fc17640c5814e13fc393800122ba0acc17640b1a3324b8c93a841505dd003605380030ec61d7c3ae87610ece0924249800c8113024c215802280fb1a8c06286a6806f11642328926806b022406c4011803a00448a3821e80330cd479a400f8d661aa4007801901be1ac40878d92801f1ac400c80df001e1aa41d08d5c801f006406f80b1006e00d46e2816511d2204c067800f146900d636c80b0803300642eb8741079e07446738380803302c400c8037017e037c2eb807d006a238c3a986b1000632ea01ac037110e1ac447c8d968033037c05880370e0e14bc32a86c51c621ac447188e9108e21dc443881311f200d40a380191ac20aa46cb4019874600641908d50803306443bc860704fe01dc396820b0c0600640f284cd22be28342d641479c62238c43b88470d621b144748813006a221c47c80df016200dc3548d5d1b261b646e240df8162190406f83290606051c3628e3111c623a442388771026033c01a86a91a76281a0a3cab706520c0c35483a11ac5043e0b883cf0889037e0588ab7084e190401b87070ef202fc3628e3111c623a44238877102600d406f87c90df5037e55b8037017e38c44748813019e238c44388f911ca20c442384270746000c06f834f053a0e3408782a31ad2061c11f8a3b1639043e3548da081bf32bc4f3810f193d02c6058814703220e8c297800309020d4447486b1102634ec06f40b1828e02c4181814b0742344a0a5c14702960c0c1e7835111d2204c0678d3b13ed051e01b8147016202fc0a58df11a31052e2eb8561034a21dc54087de828f112401bc5d70c5200da058c0b11c6100d62eb856109e600d428d81930c1905161bf80b48283027c00280e1827601560a380e1028a1e7c02a81411332172c22186ab133905160a08145133101560a3834500a9051e08b81410d62266202ac9a1028201544cc40e181c226820a0c147028201820a3c6b30d522644194899c828b1adc4c84141868a045e04a811715b102560018af10282000c578811516b6044c59f859b10e62d748ab8b27005a2c6c8b087b10cbe095c529402d87a200b404a81d282830e244cf413b80062b1209bc003042d04d60018228825f000c0e7412780061afa092c003134d048e0018b3c8243000c484411f8006380a06cc0d918ed046e001820882331ccc1274117800626b2089c117133e0e24089411787662d6c08ac00321d5044e0018af082231d8c316873315fa04041c1410d8442013c01240af85b2062c38c4087815e042a029ced305623b5c0298f67010d02be69d80ae8217000c41b40c187820cd406040f781aa0d4c00280f716b500f62f7803d10c904260358060807b00f41d2410380d6020204fc03101c21eb44e84031821a00c404f8103139d00c608689d30062455c086409f813e274c08681090063) (ReplayFast.packedGroup 6 0x374a010c3c7004e16fc0c180d3122a174c10382af006e17b409f81ad08bd004e05b8005002500763a580f9000a04da006c00f0062008400682b900dd0036006862f0202007410140218f921074010876f0c5e040408280330d4607dc01d851708fe01443688315218a010c11840518c5e1a8c0828479009314d44208080807718bc01986a3062e0f8c3e481050c5e00cc35181f709521dbc02440338066000c43d4033801a00cc3178101020a00ec036832f03ee080a01dc7c9083a00843b7862f020200ec5648a890a2e10d4761831d0087042414c403b80421dbc8628080806718bc0808105090e01c47cc831903ee07bc10584cd0f0e025c3814031801e18bc0808031159207bc3b08032806318bc0078f73006100ce006872e8063000c08282690ec22ef2010c7c9004200c48b7800308ae07ec0a187d480631eb41a2876d0c5e04040828031065e19e40314031804204140188547007645ba018c48900421d843b78051006600c4082862f06521eb41a2876f02024314021403186520d14018859b01ba059a021d2d9050900ce0108329068a00cc57e803d808204aa019c4890f92455c19480210f5a1d843b780510c5e04040828dad006602cc30190c500f200f411840338c5e12243d68345086a0fcc018c841010900b6020801a8053051404f4021801a18bc0808761159207bc397400f8052010c8ab800f0066003c61d800317f601f40108c4d00860c0c616859b006200b404340318766010a010c02100b200840078092804300c40078021000a1ac4628404d856e06a419f8789063e0522010c6b1004200c6007803100820e240a04031854a010a007c37f0006010c007804d0d62029a007c37f0086000c6538031001e1ad45be804f0d66323a026c0230111012e317804c808f1af436280b0801f003c0148595023500c61a28cac801f008c02380290086003c03f82a50061011e00189db00860a94007c0290116016c02380290006046c02a837f14f6320403e800f0095015601480550235016e0148086808f010c014804700ab008c69d809e808f0dfc001804719561aa4656404ba2ae3282023ccad00822b9c3588ca700ba02a2021c11b005300a402182a500a9010e02386b1008500a6002804b0051010e02d8005008501560028041016a0e2402a405b9082016c02f832917b1017e02d8047000a1acc0208b04808f0014023405b809600141a2802880b30014020809c8097000c00280411ca1011e020809480870104596402980822cd2006c047001a1cc439b8102801b003402c876b0e621cdc040871905320c7405c40218082045a006c00d00b21cc439b80470d1a0202006c00d00421cdc02c8ebf0e623b9c38780d48043010c02580cb0006016439987250ed61cc439b806700420a64014826303d202ec0d180d50026016c02f867500c900a606580590532118422a804704a600a46b3406780861cdc02c87330ee61cd421b84a509be133c14c81f512760b04178404b8e661cd409c400d8196104439987310e6e003403d801309b6042c01787310e6e1cd40568733002603540238059053207d40258f0f0cea02fc3108d670142116c2b08f0680971cc439b8735015a0354023800300b2012c3108d670142116c2b08ec70e1a3c0a025c7250ed61cc43be81e90d4603d2006c05905320c740fa80670d7a104439987310e6a1cdc001804704ca004c23485970c42157c08580a10d56012c0938eed001901ee39987310e6a1cdc00980ad082e03e2033c059053207d4001843a80cb1cc437d80f51e1d016639880590e661cdc00986b101a90166398873707760202023c73100c100f61588ec305e100e619a808c804b210400f400d804e00ac00587ad01f5002e02f800b001a1d2c01e80c5004e009408580ad01aa016c2b68adf06d6234443b856d018a009c3a580d508261acc3ef812301f23f9c09a40258182017c02386ed0ff62adc36981f7013610b408c400d804e000c006400b8006097c005802f004e0ca4055400b807a000c12f800b005e01640128065078644dc06087330c5e020c113820300ce1d2c3ae872f178a1db41fd81bb1ff21bcc109807b00720344131407b834e13140304025805e009c01280aa80cf02ec37a82bb02910196005817f01060ae4060405984be009c38980aa8017009c01780ab00f6000c12f862f017a0164243822300150166001807b017a097c31787330b7e0094111848b0912020c0338215044e06040578bc50ede01641a5828e80b3009c12f838d0dea084c02c84c500c9020e0138082817b097c3178733009e02f40128219040501ee013807b01820434041407b805e009c055800304be009c3a5808100f60412060c02f018100f600180c304be00f424d84db01761bd415881488187032406180c68193000c35a802719d9031e3a5802701a9030e0018d6f0f3a00f412f80fd0dba13743c7814909da0332060c027015502be3ae8e9e809b01340644085808204ea034c3e100da3a6a00cc365067608840e2400980120f0403480190ec6044425f81570e0a0b1c167801e80d3139c00c884f0011007e0f380808013000c0a98069001202bc05982af0182021400f8074810b00641e08085076a03fc0bf84dd191902be0348019022202bc00c83c1067d01a61e0806900ea05fc14f912a80d301a489d88ab0032))) (q (ReplayFast.packedGroup 5 0x5635880130d52006c29a811e80230014020805e801f005c07c400d800a0062004c0230051001e1a280248003000406c86b100261acc02c805d20060052000c00f000200ec35c86bb0022004a000c00100b21adc00f400189c2001c021800f001a021c010800300a20d6447188470012015415680008013002406b400f803600ac01a400d805e003c00e800d00350076015800f81b2017435986b100b2013c009400d805e003400986b90d6e00ec02c8039008a023c2e584d30ae60182006c007008600bc67b84e70c5e0ca489d804b010e016420886bb00761c4c029807500aa018c1e7801d001a003a00ec0e511c621dc209854f1151004619480588003003c00880550002223440d92790039000601880d90002006c015c6af0d5600ec00fc01f0025000602a83cf05c6016c015829d00660e34352801308d61ae4051803b0002012a015c055079e00c406c83ad103623ac01e802b0f06175402b402b8e361dec015403d879e22dc256871b00c610fc2d3403180aa167c38386b30d6200d402e80590026013c0178011079e0b8c02d8001009600c4051846b041e00ce35e806b003900c61e7888d101e206c474820d1d920a7438e80470f0100ae2d2888d101e206c474851e8043173c2ea85d7001e3f9402d401d8006014200bc0050079001e00383db0171001e3d68007002e006a003c007004e1abc00cc00b0075001e003868f003200aa00ac0410039002600a84dd001201cc0104009802a0022010c0330025005626e83c1004e1ea41158013002a0084001804d0d56006a00ac03109ba000c01383c1002a00fa024c041007900c601882b7003621040154031856e002600d800900571aac009401b80060124020837f00360014015400b801600c2023c00b008d0046005801080cb002c07b4063801602fa02fc00b0395017600580f0808b002c022405b8016311a02cc00b184d01560058c1680a3002c603404b801630da024c00b1991010e0058c7a807b002c587403b80162dda01bc00b158100be0058a74803b002c56d401b80162d5a00bc6dd0149002e001825f005e1d2c0098329003a1aec005803b006d002e02080050016139c08986b500760104001828a8017009c01d800304be00bc3a5801301b618bc780800b115601a2005c005004e01040018f0100360f84005874b025e097c017801301b6086c117803b0c5e005c55b8077086a02cc2c080910861005e01d80050079002e8b0874b00c2000c017801304ee002c01d825f0652007400b86b301a900ee001825f005e1d2c0248012806f000c67640338d6e03e2006c59f001a026200bc10500d2005c02540318006) (q (ReplayFast.packedGroup 2 0x142cd8637222d0016020800d000a03840058360801b000c01380051e0200b2005c129027a11dc0994007a2de0006000800b00820034032800700261adc007400d8082003435d800e801b010400680368017137403280018d6a005400587070022000200ac6b100261aa400d86b3002a0004002821d0091) (ReplayFast.packedGroup 0 0x380030012166c0004003800600048ab8027000a3c041f040058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40124 : (runProg 6 (evenMask 217) (s40124,get4 s40124 0) p40124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h74 h79 h89 h96 h100 h104 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s40124 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z7281 u116 116),(R u1 Z5 1)⟩,⟨(R Z859 u89 89),Z4861,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1694 65),Z5322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),(R Z6032 u74 74),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨Z270,Z3719,(R Z7586 u116 116),Z270⟩,⟨(R u28 Z987 28),Z4968,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1899,Z5423,Z1899,Z1899⟩,⟨Z2677,Z6352,Z2677,Z2677⟩⟩,⟨⟨Z459,Z4062,Z459,Z459⟩,⟨(R u7 Z1141 7),Z5113,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z5578,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2875,Z6692,Z2875,Z2875⟩⟩,⟨⟨Z632,Z4745,Z632,Z632⟩,⟨(R u28 Z1396 28),Z5217,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2275,Z5803,Z2275,Z2275⟩,⟨(R (R Z3233 u61 61) u64 64),Z7016,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,Z7349,(R u65 Z33 65)⟩,⟨Z903,Z4881,Z903,Z903⟩,⟨Z1744,Z5368,Z1744,Z1744⟩,⟨(R u104 Z2500 104),(R Z6112 u74 74),(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u7 Z305 7),Z3762,Z7656,(R u7 Z305 7)⟩,⟨Z1032,Z5044,Z1032,Z1032⟩,⟨(R u104 Z1954 104),Z5473,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2766 u118 118),Z6436,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z535,Z4286,Z535,Z535⟩,⟨Z1177,Z5159,Z1177,Z1177⟩,⟨Z2163,Z5728,Z2163,Z2163⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z680,Z4766,Z680,Z680⟩,⟨(R u28 Z1418 28),Z5263,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2310,Z5833,Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z7078 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3570,Z7419,(R u65 Z68 65)⟩,⟨Z932,Z4901,Z932,Z932⟩,⟨(R Z1788 u36 36),Z5385,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z6200,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z3833,Z7722,(R u7 Z335 7)⟩,⟨(R Z1073 u69 69),Z5071,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5500,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2827,Z6508,Z2827,Z2827⟩⟩,⟨⟨(R u28 Z556 28),Z4418,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1229 u96 96),Z5176,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2216,Z5750,Z2216,Z2216⟩,⟨(R u57 Z3030 57),Z6823,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4789,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),Z5286,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z5856,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z7155 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3635,(R Z7477 u116 116),(R Z166 u36 36)⟩,⟨Z967,Z4936,Z967,Z967⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5403,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2635,Z6272,Z2635,Z2635⟩⟩,⟨⟨Z387,Z3881,Z7839,Z387⟩,⟨Z1108,Z5091,Z1108,Z1108⟩,⟨(R u104 Z2070 104),Z5558,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2855,Z6608,Z2855,Z2855⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4685,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R (R (R Z1338 u74 74) u89 89) u92 92),Z5193,(R (R (R Z1338 u74 74) u89 89) u92 92),(R (R (R Z1338 u74 74) u89 89) u92 92)⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6911,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z806 u79 79),Z4808,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5303,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2417,Z5956,Z2417,Z2417⟩,⟨Z3388,Z7209,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,Z7298,(R u1 Z15 1)⟩,⟨Z882,Z4865,Z882,Z882⟩,⟨(R u65 Z1701 65),Z5326,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6048,Z2461,Z2461⟩⟩,⟨⟨Z288,Z3737,Z7612,Z288⟩,⟨Z997,Z4978,Z997,Z997⟩,⟨Z1911,Z5428,Z1911,Z1911⟩,⟨(R Z2689 u36 36),Z6376,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z464,Z4171,Z464,Z464⟩,⟨(R u7 Z1148 7),Z5143,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5583,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u54 Z2879 54),Z6700,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4750,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5221,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u100 Z2279 100),Z5810,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3246,Z7026,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7367,(R u1 Z37 1)⟩,⟨Z907,Z4886,Z907,Z907⟩,⟨(R u100 Z1752 100),Z5372,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2521 57),(R Z6136 u74 74),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3787,Z7675,(R u7 Z314 7)⟩,⟨Z1046,Z5052,Z1046,Z1046⟩,⟨Z1968,Z5483,Z1968,Z1968⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6452,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z544 u79 79),Z4310,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1197 32),Z5163,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2186 u74 74),Z5736,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z2958 121),Z6761,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z700 u74 74),Z4774,(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5267,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2326,Z5837,Z2326,Z2326⟩,⟨Z3318,(R Z7091 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,Z7440,(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4905,Z942,Z942⟩,⟨(R u100 Z1794 100),Z5389,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2584 u58 58),Z6220,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z3840,Z7776,(R u7 Z340 7)⟩,⟨Z1077,Z5077,Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5504,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2833,Z6520,Z2833,Z2833⟩⟩,⟨⟨Z561,Z4603,Z561,Z561⟩,⟨(R Z1233 u96 96),Z5181,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,Z5755,Z2224,Z2224⟩,⟨(R u57 Z3034 57),Z6850,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z759,Z4793,Z759,Z759⟩,⟨(R u126 Z1546 126),Z5290,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),Z5860,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R Z7162 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3647,Z7495,(R u100 Z186 100)⟩,⟨Z971,Z4942,Z971,Z971⟩,⟨(R (R u100 Z1868 100) u116 116),Z5407,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2658,Z6292,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R Z7852 u116 116),(R u65 Z424 65)⟩,⟨Z1116,Z5095,Z1116,Z1116⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5562,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2859,(R Z6624 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z599,Z4707,Z599,Z599⟩,⟨(R u28 Z1346 28),Z5199,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2249,Z5784,Z2249,Z2249⟩,⟨(R u126 Z3199 126),Z6928,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z811,Z4812,Z811,Z811⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5308,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2427,Z5972,Z2427,Z2427⟩,⟨Z3415,Z7223,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R Z7305 u116 116),(R u65 Z21 65)⟩,⟨Z891,Z4869,Z891,Z891⟩,⟨Z1712,Z5334,Z1712,Z1712⟩,⟨(R (R Z2479 u40 40) u64 64),Z6068,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3752,Z7620,(R Z294 u69 69)⟩,⟨(R Z1017 u92 92),Z5013,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1921 u69 69),Z5458,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u54 Z2722 54),Z6400,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z514,Z4210,Z514,Z514⟩,⟨(R u71 Z1163 71),Z5148,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z5711,Z2131,Z2131⟩,⟨(R u104 Z2912 104),(R Z6712 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z652,Z4757,Z652,Z652⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5232,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2283 100),Z5823,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3259 u123 123),(R Z7047 u74 74),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7385,(R u1 Z41 1)⟩,⟨Z911,Z4890,Z911,Z911⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨(R u121 Z2541 121),(R Z6160 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3799,Z7699,(R u71 Z319 71)⟩,⟨Z1053,Z5058,Z1053,Z1053⟩,⟨(R u7 Z1992 7),Z5487,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6470,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z548,Z4346,Z548,Z548⟩,⟨Z1205,Z5168,Z1205,Z1205⟩,⟨Z2194,Z5741,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6789,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z704 u74 74),Z4779,(R Z704 u74 74),(R Z704 u74 74)⟩,⟨Z1487,Z5274,Z1487,Z1487⟩,⟨Z2344,Z5841,Z2344,Z2344⟩,⟨Z3322,(R Z7114 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,Z7458,(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,Z4917,Z948,Z948⟩,⟨Z1805,Z5394,Z1805,Z1805⟩,⟨(R Z2611 u118 118),Z6240,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z363 71),Z3859,Z7786,(R u71 Z363 71)⟩,⟨(R u54 Z1083 54),Z5081,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u104 Z2058 104),Z5508,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2847,Z6572,Z2847,Z2847⟩⟩,⟨⟨(R u28 Z565 28),Z4633,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 Z1254 57),Z5185,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z5762,Z2233,Z2233⟩,⟨(R (R Z3092 u58 58) u64 64),Z6870,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u32 Z774 32),Z4797,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1560 32),Z5295,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2402,Z5864,Z2402,Z2402⟩,⟨Z3372,Z7179,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3665,Z7533,(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4948,Z976,Z976⟩,⟨Z1876,Z5412,Z1876,Z1876⟩,⟨(R (R Z2664 u116 116) u123 123),Z6316,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z441,Z3990,Z441,Z441⟩,⟨(R Z1126 u118 118),Z5099,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨Z2864,Z6644,Z2864,Z2864⟩⟩,⟨⟨Z609,Z4722,Z609,Z609⟩,⟨Z1358,Z5203,Z1358,Z1358⟩,⟨Z2258,Z5794,Z2258,Z2258⟩,⟨(R u126 Z3205 126),Z6953,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4822,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5312,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2432,Z5996,Z2432,Z2432⟩,⟨Z3424,Z7244,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,Z7328,(R u65 Z26 65)⟩,⟨Z897,Z4875,Z897,Z897⟩,⟨(R Z1735 u36 36),Z5339,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u104 Z2489 104),(R Z6096 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R Z298 u69 69),Z3757,(R Z7630 u116 116),(R Z298 u69 69)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5029,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u54 Z1930 54),Z5463,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2757,Z6420,Z2757,Z2757⟩⟩,⟨⟨Z519,Z4246,Z519,Z519⟩,⟨(R u71 Z1171 71),Z5153,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5715,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2926 u116 116) u118 118),(R Z6733 u74 74),(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z663,Z4762,Z663,Z663⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5259,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2287,Z5828,Z2287,Z2287⟩,⟨(R u126 Z3291 126),(R Z7062 u74 74),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,Z7394,(R u65 Z62 65)⟩,⟨Z915,Z4895,Z915,Z915⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3823,Z7712,(R u71 Z329 71)⟩,⟨Z1060,Z5066,Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z5496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6488 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4390,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,Z5172,Z1220,Z1220⟩,⟨Z2210,Z5745,Z2210,Z2210⟩,⟨(R u57 Z3019 57),Z6806,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4783,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1497,Z5281,Z1497,Z1497⟩,⟨(R u126 Z2377 126),Z5851,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3326,(R Z7141 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z162,Z3620,Z7468,Z162⟩,⟨Z958,Z4927,Z958,Z958⟩,⟨(R u100 Z1848 100),Z5399,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2620,Z6260,Z2620,Z2620⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3866,(R Z7830 u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1103,Z5085,Z1103,Z1103⟩,⟨(R u104 Z2064 104),Z5540,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2851,Z6588,Z2851,Z2851⟩⟩,⟨⟨Z581,Z4650,Z581,Z581⟩,⟨(R u28 Z1302 28),Z5189,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2239 u123 123),Z5772,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3121 u92 92) u116 116) u123 123),Z6878,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R (R Z3121 u92 92) u116 116) u123 123)⟩⟩,⟨⟨Z795,Z4804,Z795,Z795⟩,⟨Z1592,Z5299,Z1592,Z1592⟩,⟨Z2409,Z5869,Z2409,Z2409⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z259,Z3710,Z7556,Z259⟩,⟨(R u28 Z981 28),Z4952,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1893,Z5416,Z1893,Z1893⟩,⟨Z2670,Z6336,Z2670,Z2670⟩⟩,⟨⟨Z452,Z4022,Z452,Z452⟩,⟨(R u7 Z1132 7),Z5109,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5574,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2869,Z6664,Z2869,Z2869⟩⟩,⟨⟨Z621,Z4737,Z621,Z621⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5207,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2271,Z5799,Z2271,Z2271⟩,⟨Z3211,Z6988,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z847 65),Z4853,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,Z6016,Z2439,Z2439⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3447,Z7282,(R u1 Z6 1)⟩,⟨Z864,Z4862,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5323,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u79 79),Z6036,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨Z271,Z3722,Z7599,Z271⟩,⟨(R u28 Z988 28),Z4969,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1902,Z5425,Z1902,Z1902⟩,⟨Z2679,Z6356,Z2679,Z2679⟩⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,⟨(R u7 Z1143 7),Z5114,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5580,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2876,(R Z6694 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z635,Z4746,Z635,Z635⟩,⟨(R u28 Z1397 28),Z5218,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2276 100),Z5804,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7023,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3503,Z7362,(R (R u65 Z34 65) u69 69)⟩,⟨Z904,Z4882,Z904,Z904⟩,⟨Z1746,Z5369,Z1746,Z1746⟩,⟨Z2503,(R Z6120 u74 74),Z2503,Z2503⟩⟩,⟨⟨(R u7 Z306 7),Z3763,Z7661,(R u7 Z306 7)⟩,⟨Z1038,Z5045,Z1038,Z1038⟩,⟨Z1957,Z5477,Z1957,Z1957⟩,⟨(R Z2767 u118 118),Z6440,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R Z540 u79 79),Z4298,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1182,Z5160,Z1182,Z1182⟩,⟨Z2164,Z5730,Z2164,Z2164⟩,⟨(R u121 Z2950 121),Z6755,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z692,Z4767,Z692,Z692⟩,⟨Z1447,Z5264,Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z5834,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3304 126),(R Z7079 u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7428,(R u65 Z71 65)⟩,⟨Z938,Z4902,Z938,Z938⟩,⟨(R Z1790 u36 36),Z5386,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u54 Z2572 54),Z6208,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z336 7),Z3835,Z7727,(R u7 Z336 7)⟩,⟨(R Z1074 u69 69),Z5072,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2016 71),Z5501,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,Z6510,Z2828,Z2828⟩⟩,⟨⟨Z557,Z4570,Z557,Z557⟩,⟨(R Z1230 u96 96),Z5178,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2219,Z5751,Z2219,Z2219⟩,⟨(R u57 Z3031 57),Z6833,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4790,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1536 126),Z5287,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z5857,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3341,(R Z7159 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3642,Z7478,(R u100 Z183 100)⟩,⟨Z968,Z4937,Z968,Z968⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5404,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2651,Z6280,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R Z7849 u116 116),(R u1 Z389 1)⟩,⟨Z1110,Z5092,Z1110,Z1110⟩,⟨(R u104 Z2071 104),Z5559,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2856,Z6616,Z2856,Z2856⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4686,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R (R Z1339 u74 74) u89 89),Z5194,(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2245,Z5779,Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6913,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4809,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5304,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2423,(R Z5960 u74 74),Z2423,Z2423⟩,⟨Z3390,Z7211,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,Z7300,(R u1 Z16 1)⟩,⟨Z885,Z4866,Z885,Z885⟩,⟨(R u65 Z1703 65),Z5330,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6052,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3739,Z7614,Z290⟩,⟨Z999,Z5006,Z999,Z999⟩,⟨Z1914,Z5429,Z1914,Z1914⟩,⟨(R Z2690 u36 36),Z6380,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z465,Z4174,Z465,Z465⟩,⟨(R u7 Z1149 7),Z5144,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5584,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u54 Z2882 54),(R Z6704 u116 116),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4751,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5227,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2280,Z5814,Z2280,Z2280⟩,⟨Z3247,Z7031,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7368 u116 116),(R u1 Z38 1)⟩,⟨Z908,Z4887,Z908,Z908⟩,⟨(R u100 Z1753 100),Z5373,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2522 57),(R Z6144 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R Z7676 u116 116),(R u7 Z315 7)⟩,⟨Z1047,Z5054,Z1047,Z1047⟩,⟨(R Z1975 u118 118),Z5484,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6460,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z545 u79 79),Z4313,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1198,Z5164,Z1198,Z1198⟩,⟨(R Z2187 u74 74),Z5738,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u121 Z2959 121),Z6764,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z701 u74 74),Z4775,(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5268,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z5838,Z2332,Z2332⟩,⟨Z3319,(R Z7101 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3595,Z7441,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4906,Z943,Z943⟩,⟨(R u100 Z1796 100),Z5390,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2596,Z6224,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z3841,Z7783,(R u7 Z342 7)⟩,⟨Z1079,Z5078,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5505,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,Z6524,Z2836,Z2836⟩⟩,⟨⟨(R u28 Z562 28),Z4606,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1234 u96 96),Z5182,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2226,Z5756,Z2226,Z2226⟩,⟨Z3071,Z6852,Z3071,Z3071⟩⟩,⟨⟨(R u32 Z761 32),Z4794,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1553,Z5291,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z5861,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,(R Z7167 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3649,(R Z7499 u116 116),(R u100 Z187 100)⟩,⟨(R u28 Z972 28),Z4944,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5408,Z1871,Z1871⟩,⟨(R (R Z2660 u116 116) u123 123),Z6300,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5564,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2860,Z6628,Z2860,Z2860⟩⟩,⟨⟨Z602,Z4709,Z602,Z602⟩,⟨(R u28 Z1347 28),Z5200,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2252,Z5786,Z2252,Z2252⟩,⟨(R u126 Z3200 126),Z6937,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4816,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5309,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2428,Z5980,Z2428,Z2428⟩,⟨Z3417,Z7232,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z7314,(R u65 Z22 65)⟩,⟨Z892,Z4870,Z892,Z892⟩,⟨Z1717,Z5336,Z1717,Z1717⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6076,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),Z3753,(R Z7621 u116 116),(R Z295 u69 69)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5014,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1922 u69 69),Z5460,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u54 Z2723 54),Z6404,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z515,Z4221,Z515,Z515⟩,⟨(R u71 Z1165 71),Z5150,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5712,Z2136,Z2136⟩,⟨Z2913,Z6718,Z2913,Z2913⟩⟩,⟨⟨Z653,Z4758,Z653,Z653⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5233,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2284,Z5824,Z2284,Z2284⟩,⟨(R Z3260 u123 123),(R Z7049 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7386 u116 116),(R u1 Z43 1)⟩,⟨Z912,Z4891,Z912,Z912⟩,⟨Z1757,Z5378,Z1757,Z1757⟩,⟨(R u121 Z2542 121),(R Z6168 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3800,Z7701,(R u71 Z321 71)⟩,⟨Z1054,Z5062,Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z5488,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6472,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u28 Z549 28),Z4350,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1209,Z5169,Z1209,Z1209⟩,⟨Z2196,Z5742,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6793,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4780,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1494 u89 89),Z5275,(R Z1494 u89 89),(R Z1494 u89 89)⟩,⟨Z2345,Z5844,Z2345,Z2345⟩,⟨Z3323,(R Z7122 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,Z7460,(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z4918,Z950,Z950⟩,⟨Z1817,Z5395,Z1817,Z1817⟩,⟨(R (R Z2612 u116 116) u118 118),Z6244,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3860,Z7791,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u54 Z1086 54),Z5082,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u104 Z2059 104),Z5534,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2848,Z6576,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z566 28),Z4634,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨(R Z2236 u123 123),Z5768,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3118 u116 116) u123 123),Z6871,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨(R u32 Z775 32),Z4798,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1566,Z5296,Z1566,Z1566⟩,⟨Z2403,Z5865,Z2403,Z2403⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3666,Z7553,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z4949,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1879,Z5413,Z1879,Z1879⟩,⟨(R Z2665 u123 123),Z6324,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z446,Z4010,Z446,Z446⟩,⟨(R Z1127 u118 118),Z5100,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2086 57),Z5571,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2865,(R Z6648 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z611,Z4733,Z611,Z611⟩,⟨Z1384,Z5204,Z1384,Z1384⟩,⟨Z2261,Z5795,Z2261,Z2261⟩,⟨(R u126 Z3206 126),Z6965,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4824,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z5313,Z1659,Z1659⟩,⟨Z2433,Z6004,Z2433,Z2433⟩,⟨Z3425,Z7258,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7337,(R u65 Z27 65)⟩,⟨Z899,Z4876,Z899,Z899⟩,⟨(R u100 Z1740 100),Z5364,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u104 Z2495 104),Z6100,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u7 Z302 7),Z3758,Z7631,(R u7 Z302 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5041,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1931,Z5467,Z1931,Z1931⟩,⟨Z2758,Z6424,Z2758,Z2758⟩⟩,⟨⟨Z522,Z4250,Z522,Z522⟩,⟨(R u71 Z1172 71),Z5154,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5719,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),(R Z6739 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4763,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5260,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u100 Z2288 100),Z5829,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3292 126),(R Z7064 u74 74),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,Z7405,(R u65 Z64 65)⟩,⟨Z916,Z4896,Z916,Z916⟩,⟨Z1777,Z5382,Z1777,Z1777⟩,⟨(R u121 Z2550 121),Z6184,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3824,Z7719,(R u71 Z332 71)⟩,⟨Z1064,Z5067,Z1064,Z1064⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5497,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6492,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z553,Z4402,Z553,Z553⟩,⟨Z1221,Z5173,Z1221,Z1221⟩,⟨Z2212,Z5747,Z2212,Z2212⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4784,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u89 89),Z5283,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u126 Z2380 126),Z5852,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R Z7148 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3627,Z7470,(R Z163 u36 36)⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5400,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2622,Z6264,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z368 71),Z3868,Z7831,(R u71 Z368 71)⟩,⟨Z1104,Z5086,Z1104,Z1104⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5545,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2852,Z6592,Z2852,Z2852⟩⟩,⟨⟨Z590,Z4654,Z590,Z590⟩,⟨(R (R Z1313 u30 30) u58 58),Z5190,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2240 u123 123),Z5774,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6892 u74 74),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z797,Z4805,Z797,Z797⟩,⟨Z1594,Z5300,Z1594,Z1594⟩,⟨Z2412,Z5870,Z2412,Z2412⟩,⟨Z3384,Z7196,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z267,Z3713,Z7561,Z267⟩,⟨Z982,Z4958,Z982,Z982⟩,⟨Z1894,Z5417,Z1894,Z1894⟩,⟨Z2671,Z6340,Z2671,Z2671⟩⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,⟨(R u7 Z1135 7),Z5110,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z5575,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2872,(R Z6666 u116 116),Z2872,Z2872⟩⟩,⟨⟨Z623,Z4741,Z623,Z623⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5211,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2272,Z5800,Z2272,Z2272⟩,⟨Z3228,Z7003,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z849 65),Z4857,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1680,Z5319,Z1680,Z1680⟩,⟨Z2444,Z6020,Z2444,Z2444⟩,⟨Z3441,Z7266,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z7287,(R u1 Z7 1)⟩,⟨Z868,Z4863,Z868,Z868⟩,⟨(R u65 Z1698 65),Z5324,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2453 u79 79),Z6040,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨Z272,Z3733,Z7601,Z272⟩,⟨Z989,Z4971,Z989,Z989⟩,⟨Z1903,Z5426,Z1903,Z1903⟩,⟨Z2681,Z6360,Z2681,Z2681⟩⟩,⟨⟨Z461,Z4130,Z461,Z461⟩,⟨(R u7 Z1145 7),Z5140,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z5581,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2877,(R Z6696 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z644,Z4748,Z644,Z644⟩,⟨(R u28 Z1398 28),Z5219,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2277 100),Z5805,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7024,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7364,Z35⟩,⟨Z905,Z4883,Z905,Z905⟩,⟨(R u100 Z1749 100),Z5370,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),(R Z6124 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3764,Z7667,(R u7 Z308 7)⟩,⟨Z1041,Z5047,Z1041,Z1041⟩,⟨(R u104 Z1963 104),Z5479,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2769 u118 118),(R Z6444 u116 116),(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R Z541 u79 79),Z4305,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1193 32),Z5161,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2183,Z5732,Z2183,Z2183⟩,⟨(R u121 Z2951 121),Z6758,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z693,Z4768,Z693,Z693⟩,⟨Z1461,Z5265,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5835,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3315 u96 96),(R Z7081 u74 74),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,Z7430,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4903,Z940,Z940⟩,⟨Z1791,Z5387,Z1791,Z1791⟩,⟨Z2576,Z6210,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z337 7),Z3837,Z7729,(R u7 Z337 7)⟩,⟨(R Z1075 u69 69),Z5073,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2018 71),Z5502,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z6512,Z2830,Z2830⟩⟩,⟨⟨(R u28 Z558 28),Z4594,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1231,Z5179,Z1231,Z1231⟩,⟨Z2220,Z5752,Z2220,Z2220⟩,⟨(R u57 Z3032 57),Z6835,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4791,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),Z5288,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),Z5858,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,(R Z7160 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z184,Z3644,Z7483,Z184⟩,⟨Z969,Z4938,Z969,Z969⟩,⟨(R u100 Z1859 100),Z5405,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z6284,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z392 1),Z3883,Z7850,(R u1 Z392 1)⟩,⟨Z1113,Z5093,Z1113,Z1113⟩,⟨(R u104 Z2072 104),Z5560,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2857,Z6620,Z2857,Z2857⟩⟩,⟨⟨(R Z597 u92 92),Z4687,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1341,Z5197,Z1341,Z1341⟩,⟨Z2246,Z5780,Z2246,Z2246⟩,⟨(R u126 Z3195 126),Z6923,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4810,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5306,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2425,Z5964,Z2425,Z2425⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3458,Z7301,(R u1 Z17 1)⟩,⟨Z887,Z4867,Z887,Z887⟩,⟨(R u65 Z1704 65),Z5332,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6056,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z291,Z3741,Z7615,Z291⟩,⟨Z1002,Z5008,Z1002,Z1002⟩,⟨(R Z1919 u69 69),Z5430,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2691 u36 36),Z6388,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z493,Z4182,Z493,Z493⟩,⟨(R u71 Z1158 71),Z5145,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5585,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z6708,Z2885,Z2885⟩⟩,⟨⟨(R Z650 u69 69),Z4752,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u28 Z1404 28),Z5229,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2281,Z5816,Z2281,Z2281⟩,⟨Z3257,(R Z7038 u74 74),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z7379,(R u1 Z39 1)⟩,⟨Z909,Z4888,Z909,Z909⟩,⟨(R u100 Z1754 100),Z5374,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),(R Z6146 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3793,Z7677,(R u7 Z316 7)⟩,⟨Z1049,Z5055,Z1049,Z1049⟩,⟨Z1977,Z5485,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6464,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨(R u32 Z1200 32),Z5166,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2188 u74 74),Z5739,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u121 Z2961 121),Z6773,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z702,Z4776,Z702,Z702⟩,⟨(R (R Z1471 u30 30) u61 61),Z5271,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,Z5839,Z2334,Z2334⟩,⟨Z3320,(R Z7103 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,Z7455,(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z4915,Z945,Z945⟩,⟨(R u100 Z1797 100),Z5391,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6232,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z3854,Z7784,(R u71 Z361 71)⟩,⟨(R u54 Z1080 54),Z5079,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2023 71),Z5506,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2837,(R Z6528 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u28 Z563 28),Z4614,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u57 Z1242 57),Z5183,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z5758,Z2228,Z2228⟩,⟨(R u28 Z3080 28),Z6863,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u32 Z770 32),Z4795,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1554 32),Z5292,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2396,Z5862,Z2396,Z2396⟩,⟨Z3357,(R Z7169 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z188,Z3651,Z7506,Z188⟩,⟨Z973,Z4945,Z973,Z973⟩,⟨Z1873,Z5409,Z1873,Z1873⟩,⟨(R (R Z2661 u116 116) u123 123),Z6304,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z3974,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1124 u118 118),Z5097,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 Z2076 104),Z5565,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2862,Z6632,Z2862,Z2862⟩⟩,⟨⟨Z605,Z4714,Z605,Z605⟩,⟨(R u28 Z1349 28),Z5201,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,Z5787,Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z6940,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4818,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1614 32),Z5310,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2429,Z5984,Z2429,Z2429⟩,⟨Z3418,Z7234,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7316,(R u65 Z23 65)⟩,⟨Z894,Z4873,Z894,Z894⟩,⟨Z1720,Z5337,Z1720,Z1720⟩,⟨(R u104 Z2485 104),Z6080,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R Z296 u69 69),Z3754,Z7622,(R Z296 u69 69)⟩,⟨(R Z1019 u116 116),Z5018,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1923 u69 69),Z5461,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u54 Z2729 54),Z6408,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z517,Z4226,Z517,Z517⟩,⟨(R u71 Z1167 71),Z5151,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z5713,Z2145,Z2145⟩,⟨(R u104 Z2914 104),Z6725,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z654,Z4759,Z654,Z654⟩,⟨(R u28 Z1409 28),Z5234,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2285 100),Z5825,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3261,(R Z7050 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,Z7387,(R u1 Z44 1)⟩,⟨Z913,Z4892,Z913,Z913⟩,⟨Z1758,Z5379,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6172,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3818,Z7702,(R u71 Z322 71)⟩,⟨Z1056,Z5064,Z1056,Z1056⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6480,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z550,Z4362,Z550,Z550⟩,⟨Z1212,Z5170,Z1212,Z1212⟩,⟨Z2198,Z5743,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6800,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4781,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u89 89),Z5277,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2346,Z5848,Z2346,Z2346⟩,⟨Z3324,(R Z7124 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7462,Z141⟩,⟨Z952,Z4919,Z952,Z952⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5396,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2613,Z6248,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),Z3861,Z7819,(R u71 Z365 71)⟩,⟨Z1088,Z5083,Z1088,Z1088⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5537,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2849,Z6578,Z2849,Z2849⟩⟩,⟨⟨Z577,Z4642,Z577,Z577⟩,⟨(R u28 Z1290 28),Z5187,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2237,Z5769,Z2237,Z2237⟩,⟨(R (R (R Z3119 u92 92) u116 116) u123 123),(R Z6872 u116 116),(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R (R Z3119 u92 92) u116 116) u123 123)⟩⟩,⟨⟨(R u32 Z777 32),Z4802,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1579,Z5297,Z1579,Z1579⟩,⟨Z2404,Z5866,Z2404,Z2404⟩,⟨Z3375,Z7184,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,Z7554,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z979 28),Z4950,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1885,Z5414,Z1885,Z1885⟩,⟨Z2667,Z6326,Z2667,Z2667⟩⟩,⟨⟨Z447,Z4014,Z447,Z447⟩,⟨(R Z1128 u118 118),Z5101,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2089 57),Z5572,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2866,Z6652,Z2866,Z2866⟩⟩,⟨⟨Z615,Z4734,Z615,Z615⟩,⟨(R (R Z1388 u89 89) u92 92),Z5205,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2269,Z5796,Z2269,Z2269⟩,⟨(R u126 Z3209 126),Z6976,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4825,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6006,Z2435,Z2435⟩,⟨Z3427,Z7259,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3498,Z7339,(R u65 Z31 65)⟩,⟨Z901,Z4877,Z901,Z901⟩,⟨(R u100 Z1741 100),Z5366,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u104 Z2498 104),(R Z6104 u74 74),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u7 Z303 7),Z3759,Z7637,(R u7 Z303 7)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R u54 Z1934 54),Z5469,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2761,Z6426,Z2761,Z2761⟩⟩,⟨⟨Z523,Z4254,Z523,Z523⟩,⟨(R u71 Z1174 71),Z5155,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5721,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),(R Z6742 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4764,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5261,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2291,Z5831,Z2291,Z2291⟩,⟨(R u126 Z3293 126),(R Z7073 u74 74),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,Z7407,(R u65 Z65 65)⟩,⟨Z917,Z4898,Z917,Z917⟩,⟨Z1779,Z5383,Z1779,Z1779⟩,⟨(R u121 Z2551 121),Z6188,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3825,Z7720,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R Z1070 u69 69),Z5069,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5498,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2825,Z6500,Z2825,Z2825⟩⟩,⟨⟨(R u28 Z554 28),Z4406,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1224,Z5174,Z1224,Z1224⟩,⟨Z2213,Z5748,Z2213,Z2213⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4785,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u89 89),Z5284,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u126 Z2382 126),Z5854,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3331,(R Z7152 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3632,Z7475,(R Z164 u36 36)⟩,⟨Z964,Z4934,Z964,Z964⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5401,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2623,Z6268,Z2623,Z2623⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3875,Z7837,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1105,Z5087,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5549,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2853,(R Z6596 u116 116),Z2853,Z2853⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4666,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R (R Z1336 u89 89) u92 92),Z5191,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨(R Z2241 u123 123),Z5775,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6895 u74 74),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z799,Z4806,Z799,Z799⟩,⟨Z1597,Z5301,Z1597,Z1597⟩,⟨Z2413,Z5871,Z2413,Z2413⟩,⟨Z3385,Z7198,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z268,Z3715,Z7572,Z268⟩,⟨(R u28 Z984 28),Z4960,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1895,Z5420,Z1895,Z1895⟩,⟨Z2673,(R Z6344 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z456,Z4046,Z456,Z456⟩,⟨(R u7 Z1137 7),Z5111,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z5576,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2873,(R Z6668 u116 116),Z2873,Z2873⟩⟩,⟨⟨Z625,Z4742,Z625,Z625⟩,⟨(R (R Z1393 u89 89) u123 123),Z5214,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u100 Z2273 100),Z5801,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3231,Z7005,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z853 65),Z4859,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z5320,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u79 79),(R Z6024 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3443,Z7272,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3452,Z7294,(R u1 Z13 1)⟩,⟨Z879,Z4864,Z879,Z879⟩,⟨(R u65 Z1700 65),Z5325,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z6044,Z2454,Z2454⟩⟩,⟨⟨Z287,Z3735,Z7606,Z287⟩,⟨(R u28 Z990 28),Z4975,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1905,Z5427,Z1905,Z1905⟩,⟨Z2684,Z6368,Z2684,Z2684⟩⟩,⟨⟨Z462,Z4162,Z462,Z462⟩,⟨(R u7 Z1146 7),Z5142,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6698,Z2878,Z2878⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4749,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5220,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2278,Z5809,Z2278,Z2278⟩,⟨Z3245,(R Z7025 u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,Z7366,(R u1 Z36 1)⟩,⟨Z906,Z4884,Z906,Z906⟩,⟨(R u100 Z1750 100),Z5371,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2518 57),(R Z6128 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z311 7),Z3776,Z7674,(R u7 Z311 7)⟩,⟨Z1044,Z5049,Z1044,Z1044⟩,⟨(R u104 Z1965 104),Z5482,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2770 u118 118),Z6448,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨Z543,Z4306,Z543,Z543⟩,⟨(R u32 Z1196 32),Z5162,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2185 u74 74),Z5734,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z699 u74 74),Z4773,(R Z699 u74 74),(R Z699 u74 74)⟩,⟨Z1464,Z5266,Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),Z5836,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3317,(R Z7089 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,Z7438,(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,Z4904,Z941,Z941⟩,⟨(R u100 Z1793 100),Z5388,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u54 Z2579 54),Z6212,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z339 7),Z3839,Z7770,(R u7 Z339 7)⟩,⟨Z1076,Z5074,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5503,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z6518,Z2831,Z2831⟩⟩,⟨⟨(R u28 Z560 28),Z4602,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1232 u96 96),Z5180,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2222,Z5754,Z2222,Z2222⟩,⟨(R u57 Z3033 57),(R Z6837 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z758,Z4792,Z758,Z758⟩,⟨(R u126 Z1545 126),Z5289,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),Z5859,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,(R (R Z7161 u74 74) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3645,Z7485,(R u100 Z185 100)⟩,⟨Z970,Z4941,Z970,Z970⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5406,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2655,(R Z6288 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7851 u116 116),(R u1 Z398 1)⟩,⟨Z1114,Z5094,Z1114,Z1114⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5561,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2858,(R Z6622 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4706,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R u28 Z1343 28),Z5198,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2248,Z5783,Z2248,Z2248⟩,⟨(R u126 Z3198 126),Z6926,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4811,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1605 u79 79),Z5307,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2426,Z5968,Z2426,Z2426⟩,⟨Z3413,Z7221,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,Z7303,(R u1 Z18 1)⟩,⟨Z888,Z4868,Z888,Z888⟩,⟨Z1706,Z5333,Z1706,Z1706⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6060,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z293,Z3750,Z7619,Z293⟩,⟨Z1008,Z5010,Z1008,Z1008⟩,⟨(R Z1920 u69 69),Z5456,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2719,Z6392,Z2719,Z2719⟩⟩,⟨⟨Z503,Z4194,Z503,Z503⟩,⟨(R u71 Z1161 71),Z5146,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u54 Z2891 54),(R Z6710 u116 116),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4753,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5231,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2282 100),Z5821,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3258 u123 123),(R Z7044 u74 74),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7384,(R u1 Z40 1)⟩,⟨Z910,Z4889,Z910,Z910⟩,⟨Z1755,Z5375,Z1755,Z1755⟩,⟨(R u121 Z2538 121),(R Z6148 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3795,Z7682,(R u7 Z317 7)⟩,⟨Z1051,Z5057,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5486,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6468,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨(R u32 Z1202 32),Z5167,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u123 123),Z6787,(R (R u121 (R Z2964 u89 89) 121) u123 123),(R (R u121 (R Z2964 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z703 u74 74),Z4778,(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5273,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2342,Z5840,Z2342,Z2342⟩,⟨Z3321,(R Z7112 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,Z7457,(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4916,Z947,Z947⟩,⟨(R u100 Z1799 100),Z5393,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6236,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R Z7785 u116 116),(R u71 Z362 71)⟩,⟨Z1082,Z5080,Z1082,Z1082⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5507,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2839,Z6532,Z2839,Z2839⟩⟩,⟨⟨Z564,Z4630,Z564,Z564⟩,⟨(R u57 Z1248 57),Z5184,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨(R u28 Z3091 28),Z6866,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z771,Z4796,Z771,Z771⟩,⟨(R u32 Z1557 32),Z5294,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2401,Z5863,Z2401,Z2401⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,Z7516,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z4946,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1874,Z5410,Z1874,Z1874⟩,⟨(R (R Z2663 u116 116) u123 123),Z6308,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3986,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R Z1125 u118 118),Z5098,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z2080 104),Z5568,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2863,Z6640,Z2863,Z2863⟩⟩,⟨⟨Z606,Z4718,Z606,Z606⟩,⟨(R u28 Z1350 28),Z5202,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2255,Z5792,Z2255,Z2255⟩,⟨(R u126 Z3203 126),Z6942,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4820,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5311,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2430,Z5988,Z2430,Z2430⟩,⟨Z3422,Z7242,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7326,(R u65 Z25 65)⟩,⟨Z895,Z4874,Z895,Z895⟩,⟨Z1729,Z5338,Z1729,Z1729⟩,⟨Z2487,Z6092,Z2487,Z2487⟩⟩,⟨⟨(R Z297 u69 69),Z3756,Z7627,(R Z297 u69 69)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5019,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1924,Z5462,Z1924,Z1924⟩,⟨Z2735,Z6416,Z2735,Z2735⟩⟩,⟨⟨Z518,Z4230,Z518,Z518⟩,⟨(R u71 Z1169 71),Z5152,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z5714,Z2151,Z2151⟩,⟨(R u104 Z2924 104),(R Z6731 u74 74),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z657,Z4761,Z657,Z657⟩,⟨(R u28 Z1410 28),Z5258,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2286 100),Z5826,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3263 u123 123),(R Z7059 u74 74),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,Z7392,(R u1 Z45 1)⟩,⟨Z914,Z4893,Z914,Z914⟩,⟨Z1763,Z5380,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6176,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3821,Z7706,(R u71 Z328 71)⟩,⟨Z1058,Z5065,Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z5495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6484,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z551,Z4366,Z551,Z551⟩,⟨Z1215,Z5171,Z1215,Z1215⟩,⟨Z2207,Z5744,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4782,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u89 89),Z5279,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2347,Z5850,Z2347,Z2347⟩,⟨Z3325,(R Z7139 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3619,Z7464,Z158⟩,⟨Z954,Z4921,Z954,Z954⟩,⟨(R u100 Z1846 100),Z5397,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2619,Z6252,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z366 71),Z3863,Z7827,(R u71 Z366 71)⟩,⟨(R u54 Z1089 54),Z5084,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5538,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2850,Z6580,Z2850,Z2850⟩⟩,⟨⟨Z579,Z4646,Z579,Z579⟩,⟨(R u28 Z1291 28),Z5188,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2238 u123 123),Z5771,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3120 u92 92) u123 123),Z6873,(R (R Z3120 u92 92) u123 123),(R (R Z3120 u92 92) u123 123)⟩⟩,⟨⟨Z780,Z4803,Z780,Z780⟩,⟨Z1590,Z5298,Z1590,Z1590⟩,⟨Z2407,Z5868,Z2407,Z2407⟩,⟨Z3378,Z7185,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z247,Z3708,(R Z7555 u116 116),Z247⟩,⟨Z980,Z4951,Z980,Z980⟩,⟨Z1888,Z5415,Z1888,Z1888⟩,⟨Z2668,Z6328,Z2668,Z2668⟩⟩,⟨⟨Z450,Z4018,Z450,Z450⟩,⟨Z1129,Z5107,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z5573,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2868,Z6660,Z2868,Z2868⟩⟩,⟨⟨Z620,Z4735,Z620,Z620⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5206,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R u100 Z2270 100),Z5797,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6986,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4849,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5317,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6008,Z2438,Z2438⟩,⟨Z3428,Z7261,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3500,Z7347,(R u65 Z32 65)⟩,⟨Z902,Z4879,Z902,Z902⟩,⟨Z1743,Z5367,Z1743,Z1743⟩,⟨Z2499,(R Z6108 u74 74),Z2499,Z2499⟩⟩,⟨⟨(R u7 Z304 7),Z3760,Z7654,(R u7 Z304 7)⟩,⟨Z1025,Z5043,Z1025,Z1025⟩,⟨(R u104 Z1951 104),Z5471,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2764,Z6428,Z2764,Z2764⟩⟩,⟨⟨Z529,Z4274,Z529,Z529⟩,⟨(R u71 Z1175 71),Z5158,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5723,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),(R Z6744 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4765,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1414 28),Z5262,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2295,Z5832,Z2295,Z2295⟩,⟨(R u126 Z3301 126),(R Z7076 u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7417,(R u65 Z67 65)⟩,⟨Z926,Z4899,Z926,Z926⟩,⟨(R Z1787 u36 36),Z5384,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2556,Z6192,Z2556,Z2556⟩⟩,⟨⟨Z334,Z3830,(R Z7721 u116 116),Z334⟩,⟨(R Z1072 u69 69),Z5070,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5499,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2826,Z6502,Z2826,Z2826⟩⟩,⟨⟨Z555,Z4414,Z555,Z555⟩,⟨Z1227,Z5175,Z1227,Z1227⟩,⟨Z2214,Z5749,Z2214,Z2214⟩,⟨(R u57 Z3029 57),(R Z6816 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4788,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1533 126),Z5285,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2384 126),Z5855,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,(R Z7154 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3633,Z7476,(R Z165 u36 36)⟩,⟨Z966,Z4935,Z966,Z966⟩,⟨(R u100 Z1853 100),Z5402,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,Z6270,Z2632,Z2632⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3880,(R Z7838 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5551,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2854,Z6600,Z2854,Z2854⟩⟩,⟨⟨(R Z594 u74 74),Z4670,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R (R (R Z1337 u74 74) u89 89) u92 92),Z5192,(R (R (R Z1337 u74 74) u89 89) u92 92),(R (R (R Z1337 u74 74) u89 89) u92 92)⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6897 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4807,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5302,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2415,Z5872,Z2415,Z2415⟩,⟨Z3386,Z7199,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z269,Z3716,Z7582,Z269⟩,⟨(R u28 Z985 28),Z4964,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1897,Z5421,Z1897,Z1897⟩,⟨Z2675,Z6348,Z2675,Z2675⟩⟩,⟨⟨Z458,Z4058,Z458,Z458⟩,⟨(R u7 Z1139 7),Z5112,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z5577,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2874,Z6672,Z2874,Z2874⟩⟩,⟨⟨Z631,Z4743,Z631,Z631⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5216,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2274,Z5802,Z2274,Z2274⟩,⟨(R (R Z3232 u61 61) u64 64),Z7010,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4860,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5321,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u79 79),Z6028,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3445,Z7279,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40124 ok40124)
