import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s32015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136351656763446) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 136354475704372) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 1130511268676403222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811059) (lf 6494001592850987663380) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 131957099675659) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 8486484160886587736122) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698586323) (lf 16845684774) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 7305739405685070168100) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 136350984929320) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869908) (lf 8412697198885266473044) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120410684874907) (lf 5534653800828964536328) (lf 120410684874907) (lf 120410684874907)) (lf 3178809)) (node (node (lf 10404369013426366930954) (lf 1116994973712465964) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576148527) (lf 1130488177992351752) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911015) (lf 6125012663782550487052) (lf 16040911015) (lf 16040911015)) (lf 3359091))) (node (node (node (lf 1204359) (lf 16643588107) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 123157516714038) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455107) (lf 1130512368456482842) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 90170020102166) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 1116987276057215004) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 1035940071326974024) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 1130504673351368752) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 8191210143922015158310) (lf 3162391) (lf 3162391))) (node (node (lf 12147925139) (lf 112155286896680) (lf 12147925139) (lf 12147925139)) (node (lf 65425170161703) (lf 1117012568717344854) (lf 65425170161703) (lf 65425170161703)) (node (lf 8265145767599913156766) (lf 82472499068936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211591)) (node (node (lf 18143888236565) (lf 1117012565898772524) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 16442785800) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 6789140486433576091660) (lf 1925227) (lf 1925227)) (lf 981870490002604060))) (node (node (node (lf 4630618117) (lf 981902375571374166) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 8634058111277509328950) (lf 26940786647049) (lf 26940786647049)) (node (lf 182524098199564) (lf 2056224) (lf 182524098199564) (lf 182524098199564)) (node (lf 16577781975) (lf 10335027226) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 7896125283639350624284) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 16644833352) (lf 16040452263) (lf 16040452263)) (node (lf 135804653084887) (lf 16845832248) (lf 135804653084887) (lf 135804653084887)) (node (lf 3244321) (lf 8781532978078582079530) (lf 3244321) (lf 3244321))) (node (node (lf 1252047979033059334) (lf 123159664312360) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 9076653869361651826838) (lf 8634103167064992415834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 6789149491433807593480) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 14966579351) (lf 1116994974249336884) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 1130512367516958732) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726117) (lf 7305793435686459179020) (lf 15906726117) (lf 15906726117)) (lf 126452897726504))) (node (node (node (lf 319495) (lf 16107962379) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 131953878171706) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 1130514568150859812) (lf 6375989319) (lf 6375989319)) (node (lf 778303) (lf 855785088431357984) (lf 778303) (lf 778303))) (node (node (lf 3288473613) (lf 1053965468576858140) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1080983771027292236) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1130514570432561222) (lf 15101272279) (lf 15101272279)) (node (lf 3506477) (lf 122058139484216) (lf 3506477) (lf 3506477))) (node (node (lf 14563844233) (lf 136354877718568) (lf 14563844233) (lf 14563844233)) (node (lf 2039993) (lf 131957100642410) (lf 2039993) (lf 2039993)) (node (lf 15369789637) (lf 108860778528776) (lf 15369789637) (lf 15369789637)) (lf 3424613)) (node (node (lf 12013854883) (lf 8412670159695316156468) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839556) (lf 1130512368053829652) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192090855) (lf 7231817312605183361044) (lf 132507192090855) (lf 132507192090855)) (lf 136350985707564)))) (node (node (node (node (lf 548871) (lf 1053944576446644282) (lf 548871) (lf 548871)) (node (lf 1026915284114751620) (lf 1117019163505508404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 16845553686) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 7231889370199221420052) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 16644964363) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1026943872825851962) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 1103483075184492586) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 7453367401470543560740) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 123157382332456) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1035951073825439828) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126020317460381850) (lf 5534689829625983565832) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359035)) (node (node (lf 120407194837147) (lf 136350985158700) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 1103473177297993736) (lf 12819325111) (lf 12819325111)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191)) (lf 3539315))) (node (node (node (lf 1335435) (lf 1053954470104891403) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 7822338321638029361206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 1130534358689366042) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007269) (lf 101165136543766) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 1116991674103791644) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 123159664312392) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 1130512369932877872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293463) (lf 8191237165519779430438) (lf 3293463) (lf 3293463))) (node (node (lf 12147990677) (lf 125351037042728) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091763) (lf 131956429471830) (lf 105015777091763) (lf 105015777091763)) (node (lf 1004422578034032798) (lf 84671522357256) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342663)) (node (node (lf 1279038238836817932) (lf 131956429127724) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 90169349013516) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136349911932956))) (node (node (node (lf 11074084997) (lf 136353804247126) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1035951071812173878) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1130494776941264932) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130777) (lf 93468823470106) (lf 16712130777) (lf 16712130777))) (node (node (lf 1433739) (lf 1117004868243521564) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 131956831207496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 1130512370872401982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162407) (lf 7231952435987167510576) (lf 3162407) (lf 3162407))) (node (node (lf 14429708439) (lf 1026940568519524392) (lf 14429708439) (lf 14429708439)) (node (lf 171527639580724) (lf 1080990369036681306) (lf 171527639580724) (lf 171527639580724)) (node (lf 15772475619) (lf 8781397851398063046664) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 158331889221648) (lf 123157382496308) (lf 158331889221648) (lf 158331889221648)) (node (lf 117111747289283) (lf 1130525561656688652) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 7453376395475658784780) (lf 16175177933) (lf 16175177933)) (lf 16643325963))) (node (node (node (lf 1368199) (lf 16644833419) (lf 1368199) (lf 1368199)) (node (lf 8633913991695816810634) (lf 1117004870256787514) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 8634112140179386712092) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1053965471798083660) (lf 12550840499) (lf 12550840499)) (node (lf 16711885013) (lf 1130534361642156102) (lf 16711885013) (lf 16711885013)) (node (lf 3260721) (lf 108864402407486) (lf 3260721) (lf 3260721))) (node (node (lf 118757323341960) (lf 810742495758942252) (lf 118757323341960) (lf 118757323341960)) (node (lf 1414164371814629402) (lf 1117019166726733924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369543845) (lf 122054918258696) (lf 15369543845) (lf 15369543845)) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 1008923976355463220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 1130525562193559572) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411994831) (lf 747678904554356756) (lf 131407411994831) (lf 131407411994831)) (lf 1053941275965161483)))) (node (node (node (node (lf 548883) (lf 136351925231674) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7527109351664846848054) (lf 1368103) (lf 1368103)) (node (lf 58829040083011) (lf 1103472078994309146) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056439) (lf 7305739396888977145876) (lf 2056439) (lf 2056439))) (node (node (lf 1155085) (lf 981870486713860124) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 136354475753530) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 1130511270018580522) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211535) (lf 108862657576996) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 981884780365135912) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098977826827436180) (lf 1080989269122383956) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195735) (lf 6124985639985762959368) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)) (node (node (lf 120409073901723) (lf 1008922876306948140) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 1130500272620437512) (lf 12819292319) (lf 12819292319)) (node (lf 16712081639) (lf 747674506507845644) (lf 16712081639) (lf 16712081639)) (lf 3219847))) (node (node (node (lf 1597603) (lf 136353133191244) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1008922876978036790) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 138000118136864) (lf 129207314768067) (lf 129207314768067)) (node (lf 974935) (lf 118757322850326) (lf 974935) (lf 974935))) (node (node (lf 7527046280383705464964) (lf 1116992773615435804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 131955757334600) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1130522265537675312) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 111061815083046) (lf 3244315) (lf 3244315))) (node (node (lf 14295670933) (lf 954875276826345512) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841255) (lf 1117021364810498134) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101313240) (lf 6125057697579801018376) (lf 15101313240) (lf 15101313240)) (lf 3260747)) (node (node (lf 10537353364) (lf 1117019162968637484) (lf 10537353364) (lf 10537353364)) (node (lf 14161600707) (lf 137998104789004) (lf 14161600707) (lf 14161600707)) (node (lf 130307900137643) (lf 91268860657676) (lf 130307900137643) (lf 130307900137643)) (lf 98965106622504))) (node (node (node (lf 13221601413) (lf 136354072715354) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1117018064128081974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 1130500274499485732) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056411) (lf 8191246166121964421146) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 1008923974744850460) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 16644964424) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 1130525565012131902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408169) (lf 108863462883376) (lf 3408169) (lf 3408169))) (node (node (lf 7896026205551422750854) (lf 125359358771240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 136355549757530) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 6789194527430081380360) (lf 15772442787) (lf 15772442787)) (lf 3440987)) (node (node (lf 2617548835) (lf 7822338320538517733428) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 137998641659924) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 8781559983183671934988) (lf 15906480301) (lf 15906480301)) (lf 918828887084204043))) (node (node (node (lf 40134926016521) (lf 131956697292900) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 1080980471284400186) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1103478676869480486) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 91270471270436) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 136355549249564) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8634103159368411021388) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130534361910591562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 118760409858116) (lf 3424565) (lf 3424565))) (node (node (lf 118759605043336) (lf 8043591158634331406380) (lf 118759605043336) (lf 118759605043336)) (node (lf 105015911276715) (lf 1080992568865276006) (lf 105015911276715) (lf 105015911276715)) (node (lf 13208400242012121219142) (lf 6789068428839538032652) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359083)) (node (node (lf 55528894308389) (lf 8412697181293080428596) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 1103472078725873686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 891794094777696276) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 136351522578484)))) (node (node (node (node (lf 1138821) (lf 126450682888203) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 8633913996089433210934) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 1130500273828397082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 108861583835156) (lf 2056419) (lf 2056419))) (node (node (lf 81000833945388945089052676) (lf 6641602571436743295004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 1117019163908161594) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522515988) (lf 16845717546) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195157) (lf 7453277330577507614758) (lf 3195157) (lf 3195157))) (node (node (lf 10182836931262867980292) (lf 981886979388424232) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638441930775) (lf 136355549708372) (lf 34638441930775) (lf 34638441930775)) (node (lf 123710025162911) (lf 6051207670890045292552) (lf 123710025162911) (lf 123710025162911)) (lf 3350935)) (node (node (lf 8043618172539944263818) (lf 1117010366875484204) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1556664) (lf 1130511267736879112) (lf 1556664) (lf 1556664)) (node (lf 16108011748) (lf 891789696731185164) (lf 16108011748) (lf 16108011748)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 131955623551060) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061863) (lf 8634040096878999814198) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058123378647646346) (lf 134703328296992) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986667575) (lf 828746997589868570) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 1116994972638724124) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 125359358771272) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 1103489673193881656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490077) (lf 7305703380186586021930) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 123159530078248) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1053965472737607770) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 90169080578056) (lf 7181475939) (lf 7181475939)) (lf 3490125)) (node (node (lf 10671579287) (lf 8633895980591412068404) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 1130496974353940492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234301610) (lf 96766418878476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 116557292929064))) (node (node (node (lf 7231862348606289805445) (lf 126458870685798) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218878664867) (lf 1117021362663014454) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (node (lf 16779215084) (lf 909818389160312864) (lf 16779215084) (lf 16779215084))) (node (node (lf 7600842271574581133446) (lf 8634058096983858167836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 1117010369022967884) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 16845930564) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260715) (lf 8191246182614638837816) (lf 3260715) (lf 3260715))) (node (node (lf 12416376969) (lf 16644833320) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 136354744500324) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 101164197019656) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 11476967587) (lf 8486421107193269551156) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 1130496974890811412) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833871) (lf 6051225691885624573972) (lf 61030076833871) (lf 61030076833871)) (lf 1053936877918584843))) (node (node (node (lf 9740205152082650513412) (lf 1053968763756265483) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068262641749675245580) (lf 8634040099078023069754) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 1103489671985922086) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 6789194542823244169252) (lf 3416479) (lf 3416479))) (node (node (lf 3422740499) (lf 963864884028997672) (lf 3422740499) (lf 3422740499)) (node (lf 6863008549520194945170) (lf 136355549642828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558295504352788506) (lf 16846143582) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 122059079008326) (lf 3359031) (lf 3359031))) (node (node (lf 50031738724379) (lf 1116991675177533484) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 1130480481410842632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007367) (lf 8781316788803793485836) (lf 15504007367) (lf 15504007367)) (lf 3506539)) (node (node (lf 125905692565667) (lf 1026943872423198772) (lf 125905692565667) (lf 125905692565667)) (node (lf 963883583311200390) (lf 1130500273559961622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194289) (lf 6493992585651732906004) (lf 16175194289) (lf 16175194289)) (lf 981884783653765174))))) (node (node (node (node (node (lf 155653) (lf 136351656099851) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 8486529193584326639668) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1130512368188047382) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 7453232284685629177876) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 136355146186763) (lf 221195) (lf 221195)) (node (lf 1351106279510409228) (lf 8634058113476532584506) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1130525563401519142) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 101166076067876) (lf 3260681) (lf 3260681))) (node (node (lf 10403111059) (lf 98960878764072) (lf 10403111059) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 1080983771564163156) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1126021967331868874) (lf 5682227753418909384712) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227961)) (node (node (lf 10404369013426299748362) (lf 918828887084433452) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 4228341815) (lf 137997836353544) (lf 4228341815) (lf 4228341815)) (node (lf 16577781959) (lf 6272586616372495335436) (lf 16577781959) (lf 16577781959)) (lf 3424627))) (node (node (node (lf 1335431) (lf 16644137032) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 1026920777310076982) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 7231871356900223533078) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 7822230220953321111580) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 136353132675144) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109380) (lf 1130507971886301232) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211543) (lf 7305793449980110340134) (lf 3211543) (lf 3211543))) (node (node (lf 14295408787) (lf 116553870278696) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 1026943874704900182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008928926708973726) (lf 7969669054559328321544) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227975)) (node (node (lf 18143888236557) (lf 1026943871886327852) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 16845438984) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7231862344203410636812) (lf 61030076604459) (lf 61030076604459)) (lf 123155772399644))) (node (node (node (lf 4630683653) (lf 123159664713814) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 1080983769550897206) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495237412451287052) (lf 138003608223776) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781943) (lf 7453223280784909303834) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 1008918477186629660) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1035953265466703944) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 1130522266074546232) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277089) (lf 108863060230186) (lf 3277089) (lf 3277089))) (node (node (lf 10256777044238822162438) (lf 131955757334568) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 1080989269525037146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 7453232278088559411208) (lf 15772459235) (lf 15772459235)) (lf 3473749)) (node (node (lf 14966841503) (lf 918833285130944564) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1130514566540247052) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726093) (lf 107761535320076) (lf 15906726093) (lf 15906726093)) (lf 126450682626059))) (node (node (node (lf 581639) (lf 16644833287) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 136351924682810) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 16443015204) (lf 7449731143) (lf 7449731143)) (node (lf 7449862207) (lf 12348489760) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731785) (lf 131956428996636) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1117012568046256204) (lf 3959857203) (lf 3959857203)) (node (lf 16711885015) (lf 16443293766) (lf 16711885015) (lf 16711885015)) (node (lf 3522861) (lf 130854232637496) (lf 3522861) (lf 3522861))) (node (node (lf 14564139157) (lf 131957099675688) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 136355147153514) (lf 1531963) (lf 1531963)) (node (lf 15369789605) (lf 7969885227341442498568) (lf 15369789605) (lf 15369789605)) (lf 3457381)) (node (node (lf 15235080355) (lf 8634031088580233429044) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1130514567077117972) (lf 1630279) (lf 1630279)) (node (lf 132507192090831) (lf 7305604288900155785236) (lf 132507192090831) (lf 132507192090831)) (lf 123157383012404)))) (node (node (node (node (lf 155659) (lf 1053944576715079738) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 1080992565509832756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460469257547055112) (lf 1130525562327777302) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2007267) (lf 7231916391796985692180) (lf 2007267) (lf 2007267))) (node (node (lf 1269899) (lf 16644964491) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1035951072080609338) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 1130504672948715562) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 107763145932836) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 1035926877187244072) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1053965472334954580) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956382669815962) (lf 5682263782215928414216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391803)) (node (node (lf 102814874558611) (lf 8412634126500250615852) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 1130494775062216712) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 1597579) (lf 131955086163979) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1008918478931460150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 134701180551200) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 107762206408726) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 7527091322972686172188) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1026938369496236104) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070629994644) (lf 1130514568956166192) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326231) (lf 108862791794726) (lf 3326231) (lf 3326231))) (node (node (lf 14295474325) (lf 126450682888232) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 136354475982934) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313240) (lf 738665108095631368) (lf 15101313240) (lf 15101313240)) (lf 3457353)) (node (node (lf 1279039888305586188) (lf 136354475638828) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (node (lf 1630361895557480490) (lf 8191093036038052151308) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136349911056395))) (node (node (node (lf 13221568645) (lf 123159932780555) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 1053965470321688630) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 1103475378200330276) (lf 130305886871693) (lf 130305886871693)) (node (lf 16711884985) (lf 7010591495007622332442) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 1008922875233206300) (lf 1695883) (lf 1695883)) (node (lf 1369121227842879504) (lf 136354877718600) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8191327264458147414166) (lf 1130514569895690302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227943) (lf 8781478938181588418608) (lf 3227943) (lf 3227943))) (node (node (lf 14429905047) (lf 1035947767908483112) (lf 14429905047) (lf 14429905047)) (node (lf 171527639580712) (lf 1117019166055645274) (lf 171527639580712) (lf 171527639580712)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363)) (lf 3424599)) (node (node (lf 19327623196) (lf 1026919677798449204) (lf 19327623196) (lf 19327623196)) (node (lf 125907840311491) (lf 1130534357749841932) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 108861046964236) (lf 16175177901) (lf 16175177901)) (lf 16644137000))) (node (node (node (lf 1630343) (lf 1035953265466703883) (lf 1630343) (lf 1630343)) (node (lf 8633913990596238000266) (lf 8043735281518988918842) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 1130525563267301412) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 6789149506826970382372) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1080990364875931676) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 131956429389900) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 16443326538) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 8191246185913173721150) (lf 3309873) (lf 3309873))) (node (node (lf 118759605059732) (lf 7527082324569524437036) (lf 118759605059732) (lf 118759605059732)) (node (lf 1414164371814563866) (lf 1080992568731058276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074083391570215076) (lf 130851011411976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408231)) (node (node (lf 1351717) (lf 8412679166894570913844) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1130534358286712852) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317913796814) (lf 828743699054985236) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 131953475354635)))) (node (node (node (node (lf 548899) (lf 15033491528) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 8043618185729653817398) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 1130493676758532122) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 101165002326036) (lf 2023651) (lf 2023651))) (node (node (lf 24740152582149) (lf 123155771621404) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062946280693907620) (lf 1117018064396517434) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 1130512369530224682) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 123157516566568) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296204436) (lf 1117018066141347924) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025195727) (lf 6493920521460625080328) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)) (node (node (lf 120409073868947) (lf 1117009267363840044) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1130504670667014152) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16712081637) (lf 828739301008474124) (lf 16712081637) (lf 16712081637)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 123159530496084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1117009268034928694) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 138000520839200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974903) (lf 122055857782806) (lf 974903) (lf 974903))) (node (node (lf 7527046286980976582794) (lf 8043618171436002656284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 136353803845704) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1130525564072607792) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 8191264187117543702566) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670533) (lf 981896874993221672) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 136355549724758) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843416) (lf 6493992579054663139336) (lf 1843416) (lf 1843416)) (lf 3375437)) (node (node (lf 10537353356) (lf 1117021361991925804) (lf 10537353356) (lf 10537353356)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 8191102043237306908684) (lf 131407411765419) (lf 131407411765419)) (lf 98959536488459))) (node (node (node (lf 11074183301) (lf 125359359058020) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8634112154473037873206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131049612) (lf 1103483074781839396) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056379) (lf 8781650062872800903194) (lf 2056379) (lf 2056379))) (node (node (lf 1433759) (lf 1117010365801742364) (lf 1433759) (lf 1433759)) (node (lf 16174686383) (lf 1008922878454431820) (lf 16174686383) (lf 16174686383)) (node (lf 9076798001593970114710) (lf 1130534361105285182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162411) (lf 118759067680816) (lf 3162411) (lf 3162411))) (node (node (lf 10134659209) (lf 126458870415400) (lf 10134659209) (lf 10134659209)) (node (lf 136901614297269) (lf 1035953273654001764) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 7453277314084833198088) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 2885984291) (lf 8043699249423435006004) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 8855504637150434525356) (lf 122055186694156) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 981879282806915079))) (node (node (node (lf 9740061023700435124228) (lf 136354743771236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 1117009268303364154) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998051014) (lf 1130500274633703462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260675) (lf 8191102056431446442020) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 810742494416699432) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1117018065604477004) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 16443441240) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473717) (lf 122058944790596) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 1008905284120641580) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1117021365884239974) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400242012121219110) (lf 7010429357724455305228) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851)) (node (node (lf 55528894341157) (lf 8486484157588052852788) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 1130493676490096662) (lf 127007486173379) (lf 127007486173379)) (node (lf 1076488969238724782) (lf 9932374036) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 837769590141796359)))) (node (node (node (node (lf 1204357) (lf 128649974579211) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1116994974383554614) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1130504671874973722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 118757188632596) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 8043555121041219354652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1117021362931449914) (lf 1433647) (lf 1433647)) (node (lf 1531270608053633044) (lf 1130522265135022122) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 96768163708966) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046450943836164) (lf 123157785034792) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772698647) (lf 1008926177660452950) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245099727) (lf 6124994647185017716744) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 1008926174841880620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1556656) (lf 1103490769484300296) (lf 1556656) (lf 1556656)) (node (lf 16644882660) (lf 9395503116) (lf 16644882660) (lf 16644882660)) (lf 9060024331))) (node (node (node (lf 2483101701) (lf 136353670029396) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1117010367546572854) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 138001997414432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130791) (lf 855768595756744730) (lf 16712130791) (lf 16712130791))) (node (node (lf 9961593105863934033926) (lf 918820090991411228) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12819226795) (lf 126458870415432) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038389123694614) (lf 1130512370469748792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3522845) (lf 7453277332776530870314) (lf 3522845) (lf 3522845))) (node (node (lf 1252030384766599174) (lf 1026937269984591912) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9076653869361651925158) (lf 131956429504602) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 8191093033839028895752) (lf 7181492323) (lf 7181492323)) (lf 3539277)) (node (node (lf 12819095707) (lf 1116992775226048564) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1130500272888872972) (lf 1613893) (lf 1613893)) (node (lf 9224435015574619766954) (lf 7010591487311040937996) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 117656804573224))) (node (node (node (lf 1105927) (lf 126458870415371) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 136355549462582) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1130511269615927332) (lf 5302214727) (lf 5302214727)) (node (lf 974943) (lf 11140382752) (lf 974943) (lf 974943))) (node (node (lf 1187857) (lf 1117012564825030684) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1008926176989364300) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043093) (lf 1130525565414785092) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375405) (lf 111063023042616) (lf 3375405) (lf 3375405))) (node (node (lf 14563860617) (lf 131956696973352) (lf 14563860617) (lf 14563860617)) (node (lf 1515701) (lf 1053968771675144294) (lf 1515701) (lf 1515701)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 12013838499) (lf 1117004869854134324) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 1130504671472320532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960527) (lf 6125012668180596998164) (lf 7449960527) (lf 7449960527)) (lf 131952938418187))) (node (node (node (lf 9731907717) (lf 131956831207435) (lf 9731907717) (lf 9731907717)) (node (lf 1351106279510458404) (lf 1117010367815008314) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933395) (lf 1130511269750145062) (lf 5704933395) (lf 5704933395)) (node (lf 3383707) (lf 7453277329477995986980) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 981879282806915112) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1008923978502946900) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 16846274670) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 122059347443786) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707987) (lf 1008906383632285740) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998013082) (lf 1130484879457419272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007335) (lf 5682272791614206427148) (lf 15504007335) (lf 15504007335)) (lf 3539307)) (node (node (lf 125906229436579) (lf 1035951071677956148) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 1130504671606538262) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177905) (lf 6789140490831622602772) (lf 16175177905) (lf 16175177905)) (lf 123157517230134))))) (node (node (node (node (node (lf 286725) (lf 136351656796214) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 1117018063993864244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 1130514567211335702) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 91269397528596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 352267) (lf 136355146457194) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080983769819332666) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 8191183121224739258404) (lf 3293449) (lf 3293449))) (node (node (lf 12013723795) (lf 963869282075574312) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1117012568583127124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868826) (lf 630578716770140168) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277113)) (node (node (lf 87421711769747) (lf 1026915279751938092) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 1103472077786349576) (lf 4228341807) (lf 4228341807)) (node (lf 16577781927) (lf 6789095450437302304780) (lf 16577781927) (lf 16577781927)) (lf 3473779))) (node (node (node (lf 1597575) (lf 1026932871938015243) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 131953609736246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 16845586458) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224480056518695862450) (lf 91269531746326) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 8412526031313100505116) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 123159530078280) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 1103489672657010736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227927) (lf 7453367402570055188518) (lf 3227927) (lf 3227927))) (node (node (lf 99516339626131) (lf 117653516124200) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1035951073959657558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008928926708908190) (lf 693629111553441800) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743)) (node (node (lf 15944730714125) (lf 1035951071141085228) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1103500665089097736) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 7305649320498383061004) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035913683047514123))) (node (node (node (lf 9463472261) (lf 123159664312331) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 1117012566569861174) (lf 31339370061833) (lf 31339370061833)) (node (lf 182524098150412) (lf 138004682096672) (lf 182524098150412) (lf 182524098150412)) (node (lf 16577650871) (lf 7453232287984164061210) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 8412634117704157593628) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1053967664244621384) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1130525564609478712) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195173) (lf 8781541985277836836906) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 136353803845672) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 1117018066544001114) (lf 1515577) (lf 1515577)) (node (lf 15369789635) (lf 91268592222216) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 999903581552459926) (lf 954862082686779444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926090784102505085681668) (lf 16442818572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726061) (lf 8191237151226128269324) (lf 15906726061) (lf 15906726061)) (lf 16107266088))) (node (node (node (lf 1122439) (lf 16644833415) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 8043699252721969889338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 16845668388) (lf 7449862223) (lf 7449862223)) (node (lf 1720439936224313406) (lf 13153894432) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3288473609) (lf 136354475507740) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1026943874033811532) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 16845946950) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178801) (lf 8781623057767711047736) (lf 3178801) (lf 3178801))) (node (node (lf 14564139145) (lf 136355146186792) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 16644964576) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906676933) (lf 111059801817096) (lf 15906676933) (lf 15906676933)) (lf 3506533)) (node (node (lf 12013887651) (lf 1117009267900710964) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 16442884116) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192090799) (lf 8781343814799604269076) (lf 132507192090799) (lf 132507192090799)) (lf 1026919677798285323)))) (node (node (node (node (lf 286731) (lf 136351925198906) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 1117021362528796724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 96766955749396) (lf 2007251) (lf 2007251))) (node (node (lf 1400971) (lf 774704900767809564) (lf 1400971) (lf 1400971)) (node (lf 97318390243469) (lf 1053965470590124090) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 8191237164420267802660) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 136351521865768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 131956429455444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1826911) (lf 666607513789169672) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 120407060603027) (lf 8486421102795223040044) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 1130496974085505032) (lf 12819325087) (lf 12819325087)) (node (lf 16175128805) (lf 8781343810401557757964) (lf 16175128805) (lf 16175128805)) (lf 3449251))) (node (node (node (lf 1335443) (lf 136353133158476) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 8412634131997808754742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509461699) (lf 137999715434528) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007221) (lf 108861718052886) (lf 2007221) (lf 2007221))) (node (node (lf 6346382602072256233604) (lf 1008906382558543900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 1035945568885194824) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 16443113520) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 7969885243834116915238) (lf 3162395) (lf 3162395))) (node (node (lf 12147925125) (lf 16106717224) (lf 12147925125) (lf 12147925125)) (node (lf 105015777091735) (lf 1117018066275565654) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101313240) (lf 747672307484590088) (lf 15101313240) (lf 15101313240)) (lf 3162443)) (node (node (lf 86322065875085) (lf 8486529189186280128556) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164155175485482) (lf 8781388846397831544844) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 136349911965724))) (node (node (node (lf 10000375941) (lf 1035947767908483083) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 131956429209654) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1130496975964553252) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521802424) (lf 7305739400187512029210) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302663) (lf 1080980469271134236) (lf 1302663) (lf 1302663)) (node (lf 1369121227842846736) (lf 131957099675720) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061571222) (lf 16443228222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260711) (lf 7305766433879904206896) (lf 3260711) (lf 3260711))) (node (node (lf 118209782145171) (lf 1053962166686400552) (lf 118209782145171) (lf 118209782145171)) (node (lf 171527639564328) (lf 1080992568059969626) (lf 171527639564328) (lf 171527639564328)) (node (lf 15504007331) (lf 93467615510536) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 19327623184) (lf 131953475518516) (lf 19327623184) (lf 19327623184)) (node (lf 125908377182403) (lf 1130485979774369812) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 8191246158425383026700) (lf 15906676941) (lf 15906676941)) (lf 810742494416699403))) (node (node (node (lf 1122313) (lf 1053967664244621323) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 1008922877246472250) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 1130534359360454692) (lf 14966972615) (lf 14966972615)) (node (lf 3219847) (lf 7231871364596804927524) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 1117019161894895644) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 136354475901004) (lf 12148170899) (lf 12148170899)) (node (lf 1117015867454570708) (lf 16845979722) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375413) (lf 8781650082664010203198) (lf 3375413) (lf 3375413))) (node (node (lf 972878684649324680) (lf 7822230229749414133804) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1414162721943142426) (lf 1117021365750022244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 29140078370853) (lf 1117010367412355124) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1130488178931875862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080995317913796782) (lf 855765297221861396) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 136351522545716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15032975371) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1008908583326662710) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1130494776270176282) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 8191183112428646236180) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 1026906483658653724) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8634112156672061128762) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972254741) (lf 1130514568553513002) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 8191264186018032074788) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 1053942375476805672) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1117019165652992084) (lf 1499191) (lf 1499191)) (node (lf 123710025195679) (lf 6789068426640514777096) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 6862900449933387776138) (lf 1008923975818592300) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819308721) (lf 1130507969201946632) (lf 12819308721) (lf 12819308721)) (node (lf 136355549855972) (lf 855760899175350284) (lf 136355549855972) (lf 136355549855972)) (lf 3359103))) (node (node (node (lf 1089541) (lf 1035944469373550603) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 8043744286519220420662) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 138001057775648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986798679) (lf 738675003700281370) (lf 7986798679) (lf 7986798679))) (node (node (lf 7527046286980775231620) (lf 1008908581581832220) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 123159932780616) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907527) (lf 1130534360165761072) (lf 65427317907527) (lf 65427317907527)) (node (lf 3375389) (lf 118758396592166) (lf 3375389) (lf 3375389))) (node (node (lf 117110136348821) (lf 1026932871938015272) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 1026943874973335642) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 6789140484234552836104) (lf 1859683) (lf 1859683)) (lf 3440973)) (node (node (lf 86321998758028) (lf 136355549380652) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234498250) (lf 7453250294686092181516) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 100064618266664))) (node (node (node (lf 13221666949) (lf 125359358771211) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 1080990366620762166) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1130504672546062372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 747687700647411744) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 1008926173768138780) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 1117009269511323724) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103490773510832196) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 107764488110136) (lf 3195179) (lf 3195179))) (node (node (lf 12416376981) (lf 128657893703720) (lf 12416376981) (lf 12416376981)) (node (lf 1515703) (lf 1053967672163516516) (lf 1515703) (lf 1515703)) (node (lf 195719848542276) (lf 96766150443016) (lf 195719848542276) (lf 195719848542276)) (lf 3490139)) (node (node (lf 2886000675) (lf 1008918478797242420) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1130494775867523092) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999)) (lf 123156845395979))) (node (node (node (lf 9740205138888510980100) (lf 136354743484427) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 8043744288718243676218) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130504672680280102) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 6789167521225479897124) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 94562832187432) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1117019165116121164) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 16846094424) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 111063962566726) (lf 3506485) (lf 3506485))) (node (node (lf 32437539397651) (lf 8412526040109193527340) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911211163) (lf 136355549855846) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400238163494748198) (lf 7305577262904345001996) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441003)) (node (node (lf 88255274378863047984037892) (lf 1080983769416679476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 1130494776001740822) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194349) (lf 1071938082556870676) (lf 16175194349) (lf 16175194349)) (lf 837769595577647158)))) (node (node (node (node (lf 1335429) (lf 16106717195) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 918834384642572342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 1130507970409906202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 10066591766) (lf 2056371) (lf 2056371))) (node (node (lf 112709673787525) (lf 8412490002516081475612) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719403) (lf 136355549495354) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 1130525563669954602) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277077) (lf 101166210285606) (lf 3277077) (lf 3277077))) (node (node (lf 10182981059645083369476) (lf 1053944574500093992) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307680295) (lf 8412697199984778100822) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245099679) (lf 6493929528659879837704) (lf 122610245099679) (lf 122610245099679)) (lf 3178821)) (node (node (lf 8043618172539877081226) (lf 8412697176895033917484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12752191664) (lf 1130512367248523272) (lf 12752191664) (lf 12752191664)) (node (lf 16644964582) (lf 6125057699778824273932) (lf 16644964582) (lf 16644964582)) (lf 774704907143184412))) (node (node (node (lf 4630585349) (lf 136353669611531) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 1008926175512969270) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 138002265882656) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 882790193923620890) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 123155771883548) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 128657893703752) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 1130514569493037112) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178785) (lf 8191183124523274141738) (lf 3178785) (lf 3178785))) (node (node (lf 1252047976952643590) (lf 131955623100456) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9076653869361651925142) (lf 136354476015706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024067) (lf 6272640657369000624136) (lf 6913024067) (lf 6913024067)) (lf 3375445)) (node (node (lf 14966579355) (lf 1008908583192444980) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 1130504670935449612) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224444022773874507946) (lf 101164465455116) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 15033491496))) (node (node (node (lf 73735) (lf 128657893703691) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 963872580610621498) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 909407) (lf 909820588183601184) (lf 909407) (lf 909407))) (node (node (lf 1140957193) (lf 1026943870812586012) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 8412697194487219961932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 1103512763743715396) (lf 14564384981) (lf 14564384981)) (node (lf 3440941) (lf 8191264197013148352568) (lf 3440941) (lf 3440941))) (node (node (lf 14564139159) (lf 136354743484456) (lf 14564139159) (lf 14564139159)) (node (lf 16711622837) (lf 131956832206950) (lf 16711622837) (lf 16711622837)) (node (lf 195719848296484) (lf 7453367386077380771848) (lf 195719848296484) (lf 195719848296484)) (lf 3375461)) (node (node (lf 15235063971) (lf 8043735278220454035508) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1130507970007253012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960495) (lf 6789095454835348815892) (lf 7449960495) (lf 7449960495)) (lf 136350985674796))) (node (node (node (lf 79174032212100) (lf 136354877718539) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068262641749675245580) (lf 1008926175781404730) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 1130512369261789222) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 96768029491236) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 123156845396008) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 1117010369559838804) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066907) (lf 1130534363252768862) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 122060286967896) (lf 3424567) (lf 3424567))) (node (node (lf 10404224881745549475850) (lf 8633895976193365557292) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1126002723126591642) (lf 1103464381204840456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577847527) (lf 82472767504396) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 99517413499013) (lf 1053965470187470900) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1130507970141470742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507124990128) (lf 7231862348601457147924) (lf 132507124990128) (lf 132507124990128)) (lf 123157516566539))))) (node (node (node (node (node (lf 548869) (lf 981886982677020730) (lf 548869) (lf 548869)) (node (lf 1026919682631049378) (lf 8634112153373526245428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964745) (lf 16442900502) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 6789167512429386874900) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 16644964487) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1117012566838296634) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 1130500274902138922) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 981883680853491752) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112755220) (lf 1026943874570682452) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1126021967331803290) (lf 76974940848136) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3309881)) (node (node (lf 102815008792731) (lf 131952938647596) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012849198) (lf 1130493675550572552) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15503777959) (lf 7010456379322219577356) (lf 15503777959) (lf 15503777959)) (lf 3506547))) (node (node (node (lf 1204363) (lf 1035940071326973963) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 136351656247350) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1130525562596212762) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 96767089967126) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 8486313007608072929308) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 136353669611592) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 1130511270421233712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 107763280150566) (lf 3277079) (lf 3277079))) (node (node (lf 10537312389) (lf 15032975400) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730988573316399126) (lf 1053965472469172310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008928926440472734) (lf 7010456377123196321800) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293511)) (node (node (lf 18143888187405) (lf 1053965469650599980) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 1130525561388253192) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 7453223273088327909388) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1053928084040663068))) (node (node (node (lf 10000343173) (lf 1035945568885194763) (lf 10000343173) (lf 10000343173)) (node (lf 10920688686960707141640) (lf 1026943872557416502) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 130305886871749) (lf 1103473179177041956) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117028512710705334) (lf 8191102050933888303130) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302667) (lf 8486421093999130017820) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 136354743484488) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1130511271360757822) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309861) (lf 8191264189316566958122) (lf 3309861) (lf 3309861))) (node (node (lf 12282224791) (lf 123159932780584) (lf 12282224791) (lf 12282224791)) (node (lf 31339772813353) (lf 8634112174264247173210) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369789603) (lf 8191102041038283653128) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 158331889221648) (lf 963869282075738164) (lf 158331889221648) (lf 158331889221648)) (node (lf 97926681079912863791333380) (lf 16845471756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177957) (lf 8781532961585907662860) (lf 16175177957) (lf 16175177957)) (lf 16644104232))) (node (node (node (lf 1237127) (lf 16644833291) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 1008918479199895610) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 1103500666968145956) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 13288128544) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 1117018062383251484) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1035951073288568908) (lf 12282405043) (lf 12282405043)) (node (lf 15101272277) (lf 1130525565549002822) (lf 15101272277) (lf 15101272277)) (node (lf 3244337) (lf 8781650079365475319864) (lf 3244337) (lf 3244337))) (node (node (lf 101165137297544) (lf 16644964392) (lf 101165137297544) (lf 101165137297544)) (node (lf 1414164371814629418) (lf 8634112179761805312100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906676901) (lf 118756383326216) (lf 15906676901) (lf 15906676901)) (lf 3539301)) (node (node (lf 15235113123) (lf 8043744285419708792884) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 16845537300) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192058031) (lf 738671705165398036) (lf 132507192058031) (lf 132507192058031)) (lf 1035926877187244043)))) (node (node (node (node (lf 286739) (lf 136351924568075) (lf 286739) (lf 286739)) (node (lf 1026919682631049348) (lf 136355549446196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 50032947060803) (lf 137999044313114) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 7231952420594004721684) (lf 2007219) (lf 2007219))) (node (node (lf 1663115) (lf 810733698323644444) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 131956429242426) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569875) (lf 1103489672254357546) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 8781532974780047196196) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 100060390408232) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 136354475966548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087639) (lf 6051198663690790535176) (lf 6376087639) (lf 6376087639)) (lf 3473723)) (node (node (lf 120409073885339) (lf 1117004869317263404) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 1103478674856214536) (lf 12819292335) (lf 12819292335)) (node (lf 16711999717) (lf 738667307118886924) (lf 16711999717) (lf 16711999717)) (lf 3187075))) (node (node (node (lf 1597587) (lf 136353132675083) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1117004869988352054) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 137999849668640) (lf 129207314800843) (lf 129207314800843)) (node (lf 974951) (lf 111060741341206) (lf 974951) (lf 974951))) (node (node (lf 7526974222789667537028) (lf 8633895967397272535068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 1053959967663112264) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 16845766704) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 8191246172719034187814) (lf 3195163) (lf 3195163))) (node (node (lf 14295408773) (lf 16643588136) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 1117019165787209814) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843422) (lf 9127067656) (lf 1843422) (lf 1843422)) (lf 3195211)) (node (node (lf 86321998758028) (lf 1117018063456993324) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 130307900334251) (lf 7453232280287582666764) (lf 130307900334251) (lf 130307900334251)) (lf 94560953106443))) (node (node (node (lf 11074117765) (lf 136354072313867) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 136354475720758) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049668) (lf 1103478676735262756) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056427) (lf 108861986488346) (lf 2056427) (lf 2056427))) (node (node (lf 1433735) (lf 1117009266290098204) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 136355146186824) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 16845881406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309863) (lf 107763951239216) (lf 3309863) (lf 3309863))) (node (node (lf 118209782210711) (lf 136354072313896) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 1117021365078933594) (lf 12416639157) (lf 12416639157)) (node (lf 15772442819) (lf 8781415865796572561416) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 1335331) (lf 136351522029620) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1130488178797658132) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 8191264172823892541452) (lf 15906676909) (lf 15906676909)) (lf 837764098019508268))) (node (node (node (lf 40134925950981) (lf 131956696973323) (lf 40134925950981) (lf 40134925950981)) (node (lf 1417261) (lf 8634031091878768312378) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1130496976098770982) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 96766755176584) (lf 1117021360918183964) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550856883) (lf 8486529206778466173004) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1130525565817438282) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 108864805060676) (lf 3391797) (lf 3391797))) (node (node (lf 118759605059720) (lf 7896017206044386557996) (lf 118759605059720) (lf 118759605059720)) (node (lf 11584834533905444192282) (lf 136355549839460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 55528357437477) (lf 1008926175378751540) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 137998775877654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317913600174) (lf 882786895388737556) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 136351521865739)))) (node (node (node (node (lf 1106053) (lf 15033524296) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 8486340043499488362550) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 1130496975293464602) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 107762072190996) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 136349911154716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 1080990366889197626) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522516036) (lf 16443064362) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293455) (lf 6789194543922755797030) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 136351656099880) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638441930791) (lf 1117021364676280404) (lf 34638441930791) (lf 34638441930791)) (node (lf 123710025162959) (lf 81372987424776) (lf 123710025162959) (lf 123710025162959)) (lf 3277119)) (node (node (lf 8043492070650799079562) (lf 8412679162496524402732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752191664) (lf 1103489669972656136) (lf 12752191664) (lf 12752191664)) (node (lf 136355549855972) (lf 882782497342226444) (lf 136355549855972) (lf 136355549855972)) (lf 3383707))) (node (node (node (lf 872488965) (lf 131955623100427) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1008923976489680950) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456714) (lf 138001460477984) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798647) (lf 747682203089240090) (lf 7986798647) (lf 7986798647))) (node (node (lf 385035) (lf 8633913981795782049820) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 136354072313928) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 1130507972423172152) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440925) (lf 122056931524646) (lf 3440925) (lf 3440925))) (node (node (lf 7822230220957683957892) (lf 136353132675112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 1035951074228093018) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 7453223270889304653832) (lf 6913040483) (lf 6913040483)) (lf 3457357)) (node (node (lf 10537304204) (lf 1008906384169156660) (lf 10537304204) (lf 10537304204)) (node (lf 15235375299) (lf 1103475376589717516) (lf 15235375299) (lf 15235375299)) (node (lf 9224444023324234498218) (lf 7453277316283856453644) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 9060286504))) (node (node (node (lf 13221798021) (lf 125359359090788) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 1117019163639726134) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131000460) (lf 1130507971080994852) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007277) (lf 11006148640) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 8486484144393913319452) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 8412679180088710447180) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603593) (lf 16443277380) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244331) (lf 108863999754296) (lf 3244331) (lf 3244331))) (node (node (lf 14563860629) (lf 16107962408) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 131956697989220) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542244) (lf 7231952413996934955016) (lf 195719848542244) (lf 195719848542244)) (lf 3539291)) (node (node (lf 11208532131) (lf 8412634130898297126964) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 1103475377126588436) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960551) (lf 82473304375316) (lf 7449960551) (lf 7449960551)) (lf 1035922479140667403))) (node (node (node (lf 79791760605864921497911300) (lf 136354743804004) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1008923976758116410) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 1130507971215212582) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 954857684640038952) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1117021364139409484) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 16443490398) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 118760544075846) (lf 3522869) (lf 3522869))) (node (node (lf 50029725442067) (lf 8486313016404165951532) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078634) (lf 136355549888618) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911075) (lf 81373255860236) (lf 16040911075) (lf 16040911075)) (lf 3457387)) (node (node (lf 99517413499043) (lf 1117012566435643444) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 1130496975025029142) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192107185) (lf 6125057704176870785044) (lf 132507192107185) (lf 132507192107185)) (lf 918834388870463542)))) (node (node (node (node (lf 1597573) (lf 16644104264) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 963870381587365942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1130511268944838682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 7231862349700968775702) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 8486276978811053899804) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 123158993141832) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1130534359763107882) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293461) (lf 8781478932684030279718) (lf 3293461) (lf 3293461))) (node (node (lf 10537312403) (lf 136351924568104) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 8634058128869695373398) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708973774) (lf 7305586267904576503816) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162439)) (node (node (lf 1286173) (lf 8634058105779951190060) (lf 1286173) (lf 1286173)) (node (lf 1507504) (lf 1130514566271811592) (lf 1507504) (lf 1507504)) (node (lf 16644964580) (lf 6272631652368769122316) (lf 16644964580) (lf 16644964580)) (lf 837755301926486044))) (node (node (node (lf 2483134469) (lf 136353670062164) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061861) (lf 8412697182392592056374) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 2007072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 891797393312579610) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 136349911416860) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 16107962440) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 16443179064) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211553) (lf 7453340383171314171946) (lf 3211553) (lf 3211553))) (node (node (lf 10256777044238822162438) (lf 136353669611560) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076626847213796245654) (lf 8486529214475047567450) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024035) (lf 6494001586253917896712) (lf 6913024035) (lf 6913024035)) (lf 3391829)) (node (node (lf 12819095703) (lf 8633913994989921583156) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 1130507969470382092) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177963) (lf 8191183108030599725068) (lf 16175177963) (lf 16175177963)) (lf 125351036780555))) (node (node (node (lf 188423) (lf 16107962503) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 123157785149498) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 1130512369127571492) (lf 7449731147) (lf 7449731147)) (node (lf 909375) (lf 11811553312) (lf 909375) (lf 909375))) (node (node (lf 2214731789) (lf 1035951070067343388) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 8486484170782192386124) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1130534361507938372) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 118759604551736) (lf 3457325) (lf 3457325))) (node (node (lf 12416360585) (lf 131956831207464) (lf 12416360585) (lf 12416360585)) (node (lf 16711622837) (lf 136354878718054) (lf 16711622837) (lf 16711622837)) (node (lf 15906676963) (lf 107761266884616) (lf 15906676963) (lf 15906676963)) (lf 3391845)) (node (node (lf 11476983971) (lf 1008922876843819060) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1103489670777962516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927759) (lf 7010456383720266088468) (lf 7449927759) (lf 7449927759)) (lf 136350984929291))) (node (node (node (lf 1138699) (lf 136354878021734) (lf 1138699) (lf 1138699)) (node (lf 1351106279510458380) (lf 8412697184591615311930) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430150867) (lf 1130514568285077542) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 7231952429390097743908) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1053936877918584872) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112869924) (lf 1008926177526235220) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (lf 3473719)) (node (node (lf 10404368996933625331722) (lf 1116992774689177644) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 6051225687487578062860) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 125906229502117) (lf 131956429193268) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442438) (lf 1103489670912180246) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 811091) (lf 90169885884436) (lf 811091) (lf 811091)) (lf 1053942377691824182))))))
set_option maxRecDepth 524288 in
private def p32015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x321c7bc82bb200700b41365001857609b27ffc4c70a513ff6328864f08be118c6558f3119513fee2d183a509e2107a7cec08b1f392eee7988ce68cdb03c407b8fb3182d002667d80090cda0e7a48ac073000604ea33ac0f70ce9226e02f813a8cdb3f4c7d582bf00d2194c328864f06560e4c11480c701aa070c0dd8031039e075c0d9843b122a19b46198c19177631446438cb31956068c2788275113519b602f8f991fca3fec336827104e62eca7fdc2a3187a2f0c6118cef01ce068c232891c9fcb06cc3288bb9189a305c6188c95193a09dc0d184f1113524560df80c71f5624545fb4009857e01a47f280089ff33fd405d46758cea02ea7fbc78b0d493fd63528fe38f161a4a33ac6750d291a5e05d869705961bae33b86ea800f001c1f74fcf8b4630127ccc083010a305a62dc0e5174525de2eb8976933f1e3c350491d80be3eea33cc05f0076038c03980bb1f3219f2004c0090cf11f4e0738c408cf30e7c15f8069065608a2004c655057e02247f9829319f61944327801d005a00c47d9867918b6030406a81c3016202b421d81b1087a067c00481bf0fa500260168fb3039e195415f8ff305260214154891d00be00244cf8c19196632ac07b846509e2168c20e8fcf02fd267e120823f04e219b465e815f173d19b615480850ca2193c22f85a3133e094c36a866d0d2202ec0738c0f09e2310a004cc51182630b46358c6101ee039c0044c5b857e194c7f18392923b195415f8ff30526194c48a839306560cd45fd8bf9047e2fca48ac02d1f6600c4328864f01aa070c0df843b17f22fcc5f68c05181609c42d184f1133d1f4e7fa8bf68cf333ec7f186788e17316c5c3840518bd19e60168fb30062007432a82bf01123fcc14982110ca61944327837f1f1a0e4c05880ad01aa070c0df843d033e10ec1cf83450cf22fe45fb8bef18162fcc5f68c0505460214073846509e209c43e98f9a8cf31954149864f00be3fd438585a30cf22452385c2a9010a32ac6308c3d19de09c407384651f3519e632986510c9e168c47f891d129a0b9431983230df619e4385836909e231ac1388cb29feb30c46438c17193a325407382a3010603dc004c46509e200227f9c6530c9e077c1364ff1833e071a7f7c0651fdb011403e4feb8d9a19d633a86a702753fa614f80611f353f9e114831502753f960eb82291fc70cac1cf4fe1807201ca7efc2c71e5a08727eec78f0d913f6e1aa839e9fb304ec7dbcfb70d413f5e344866d1fab1afc0e34fd38caa194c32782950532023415d8fd183b209b2398c78f0e3d1ace3c88690801305fc35786b30cda19d434887310176002420c4fcf8d661df43984fcd82fa3ea67db86ac8f4f3ea434b479f8ca6193c044808b03661e9c126879e9f97036422c8fba9f933e6435e4fc782a606c27e2c6530ca23f0e045819897d72fac0d1808917953f063298fbf87260ad41cf4fbd8c3a18440338069067e3e427d8c1d51f613eee05d8fb98d1e3ede3348fb58d7a07227d9c1bb1ef13ec6030823b02760874353877d0d993ebe09d80730d421e3c33e46998f221a627d6c7970f013eae329864f1f4702347d14f21811e3c827d4c21d0cee1b3a3b9c7930ee53e9e0aa839e9f4b1b3c05d86770d2d3e7632986511f393e8e15d8268840f081c00e820e9f43022c7ce4f9f83aa08727cec10303393e6e16380bb0dca3e663c7868e97d7067c0d081a317d62f2c7cbc04d01593e56328864f08c211747c9cce91e6233c27c8c653019a033c1c948f98ca2186c30888fb0a1e23e447e8f8f89c213327c6c6531f17030406183929f1301a47c3c2bf1f0b075c1144f8180ca3e027c1c069057e075c1154f8180fa05947bfc0ed073d3df600f803104093dee07682dc9ef3194c3288f77811606727bac61b0c220fec1fe846d09993d8e7b1870883c307840f186249ee7052c19f46ef8f261bba7b7c62d1edd3dc631a83eb09713dbe173830e9edb18fc31383570c993dae79280329ed304a47b346f98f2e1be27b3c62705d20d7c1874f658c5611fc26e812b09493d8e3cb86ec9ec318ac1748131061d1e0e23c84988e9f1e0c30247418f1a1d0233dc67b0e9e13ca7afc64b0a653d7627585329eb713d41b48f598eaa1d6c3884f578e7a3d563cb874e8e9312e439e87970e913d4e329837906f60bd41334f5186c20e7a378c78d0de13d3e1b083989e9b0e6c7a5c2db05a603627a4c5f50cb13d1e05081b29e8b186430586589e870aec1324f418572099a79fc5cd079e113a79ec5c30856113a79dc4d71e7311dc24b4f37803600bc1ec4f3583b607641be4f3386f20df404681d90576099a798c08f08ce0ebc21d4f2f85923cb6364878f0dc90df6329837c9e57030406285248b071df435345798af2160c3124f2985d20c32793c0cb01a200ca792c1db03ba1892265c641099601ac23383fa9e4701ac23383f89e4311a421d4f1f88e2036278ec6130c3e133278dc5d10cb13c662cf85990c76193278bc0651e2b03b403e4f1380ca01f2788c12103ee00ca268c4d10c2a132a291cb9f09e22e9a28fc52301aa147a787c5d11e1b186c785c60d0cb13c2615e82689e0f077c1324f05882616a23afc7930ebd3c0e3118615037206ec19e4f01882613e23cac7970f293bb608581969dd7120c24280329d433bb4775856f1d413bfe0ef82b90461) (ReplayFast.packedGroup 6 0x26e6327865312fb0d8454d48b78c9e194c304861b179e06c445b811514de12942738a8c81c319541078c1b072a30644be8c1303da08cc0708c1505260afc7f9497d841e0e5460c8f87182a08ec0af8b808e13193c32981991432182430e835b061a0c3c38482cb18391c26329864f1016194450541998c9e06645d783450e1207ac8278b708e131c243298199175e28e40dd83930576083c3278395068a2554304861d0caa0c4414989b912fa0b8c0f6902e9473193c1ca8f8d0ffe255460c8a3905760b0c60b903703aa08cc5b58c12947319443278a410c22194c30d88ff0726070c613850f14723e3c5254baf8c9e066452c864f0c12184432684eb14951c26384839896e30d6c4dc47098c9e06641b08a5883331c240cc82cb07312d9e304861d182a31d4107830f140d0b2e7c8839f1f820ad40dd81bf18362fb418d8f851829066638489550ca60d6c0cc8f8d072a2d9c1c980c901ae0a6c15d82c3206e084c5b58f9d1f6600b400d80f1040a09bc620903700c233ec5b88baf18b608ec1658b8c975f40146438ffd1722094c071904896e340dc0308cfb0ca205945b88bf9200a321c65882530dae1e2c352813d095a12c42948cb296e3039c8254b6b99f6303c60c8c1701ce08ec5c080490596057c1378273036202b45d74b67833206ec0df81c316ce309a0ccc35b0e12418c60e813916d6328c0cc81bd19a22d9e1b090648333022c3288653033a0664016801b01fa2d9c1024b6b858a0e6a5b3c28d036d1c26304861d0e120d6c1864a0b824204a40cd47098e12281e4aa86090c22193c1a28347141a193427589fc8e1318cc17289550c9e281c1b487090e1a1e5c3c686ed0dfa0bfc19181f1042e282c5b68b730b1a2dda505c64f14162d9c2c98b70941716442c78b6a940f193c506863305ca2554327836914161c343c686fd0646085c2c88a06a0cb193c3288b4f0c22186c286850f16623e3c5b15063983a3e745fe49558c9e25541b089648f272fec7ce8c1a8e7f1e4c39f49558c9e259432786090c2219342758954a0c30b8c180505f85c60da282ec43b1995416e17182fea0b340a466550579996117c66950538116193c3299052a0ab06ec1c9505384d609a401680d31ef13e760dc8f9ca067022c3288653206540f604586510ca600dc01c8bbf17ba40ce07e81ad0335406e172838306d13fa660b85a318453f962918b809f2f0384162839e9e5f0a7414f8c6e975711c4292499588c2117481948ff8ca606fc19683928fa703a454b420f81fa3eca070c2c501c240dc161864f06c223dc06a81bb0be61f4c0d881271202057c16290370586193c47b80d50be6083c12085811715083e161864f11ee03542f785f306b623fc624858d041d23fe161864f11ee035447cc5810be51f4e45080d50182031c3e988f311f223fc0d18581185d23fe2c08c1491f316045da48f38182031c7cb47d38ca21954327810d015a02cc00f80510876113a086c10d0fa62eac0d08bae8fa7069c0d18bce821b2f4460781a5176103861a286090c361f4c161810d02ca057c252835b06c223dc06081bb03622a5c45088f301c2039c5d848f78ca64142479c37f0ca2194c47982331342260447c897891e73eac3d788f7030a23cc08a8bd891f305e4827410d9f56043400d8fb31f321f4c161865311f104367d587d30586194c0868fb31f3223e68288c5b05861844327861b01aa06fc0e185f311f208ec5bf8ba70afe2e74269852f096e265247cc1c3037e3eac0c288f919390616161829f00c2193c7f484590be615b4797900a821b1f4c1618c5b053e08440308fab0ca21874327861b005a009c0179055018203540df81c30be610ec2b68185037602b47cc810d061640f447f8fe486170c2c10248ff8ca2193c47d88ff1f36105480d4185804e00bc328864f01aa10ec016829f0422018430e861b030a3e640868125040a40f447d88ff1f3610548295055805e009c01687d30586316c14f821100c23eac328864f0ca60e4c1a78205207a23ec47f87af1f36116420a85f3087615b4829d01b192941461aa8392a09f0b8c817504d8b163cc480d47d39f5632643e9904d19f5177e03086950d9a02ec2ef8224a09b0754165504b85963262824c0bb0d661b52165c085053e018434b82cb0bb61b9412986d38f1e1b4a823c6510c9e32547988c92a0630184151866981761a3c3349030a08b023415d86530c9e09a41378fe8a08707542b78224a08301847cf82230ade324a81fc78b0d9540f6119823b170d40ee36090398f161a027f0c06104763f8281bc009190140d62d18c7ea06731fc7988c7c9feb017c05d8ff5028540c637282cca05f0bfc7b18368a05b1e5c384502b81aa0e4a814c6510c9e3cc4672502798fe15bc67050258f221a22811c6510c9e3054611856f1e623082810cce51ffe33e280fc5571f5b18147d6875ca03b013c0564fe39fc61b2a7ffc46d1ffd406e63f8b9f2016039479750198d1e1e3c3434a978112011405648eb8ca619445a48a9702f223aa33bc45f08c63382003c6c90d9e19a433b867d0e4e001a338c671202f1a4c05d501581761a3c34986690ce219f43918007800e01da809c06100c631f2808c6690d1e02ea807c4690a5140360e7826ca017075410f5009874a401e25b83f09fff19447ff50058ca6193c04180851832)) (q (ReplayFast.packedGroup 6 0x116c22f8ce719fa3f562c485f2932b26540de8315016e320c6588c9d02e6038406a80d3019a031c328864f045200c4208843b19fa3eee2d18cee932b02dc0dd80d501a6031c02e86510c9e194c7dd8f8518ee30bc4ca904b201a31bc829826d04de00b401881d9033610ec624819f18fe021c7ea87910d12025c5da900518e60a841208f9aa01b02dc4ca85d9037631dc7c2817301c20354069805d0c9e021415380bb0d261e2c391900d18fe168c64285f30ada40242bf8c7ca09700dc01c8bb520662f52806c0b7132a176406a80c700ba19443278f31087631f41d083a9096e0fb42028c7a932b194432789949f770354069864f1f763e5623284611f2a17cc2c48ce49f7732c42ec81bb201a1c8c392878b0efa1a4c3538fbb191a4164154841119a53eee80687230f161a4c658805d209630c40718fbb010e104405d9067855e327a825d00d0e461e2c349805d010a0a9c83280ba8e170354063805d00da19443278c611e6210ec62f83a1075212dc38583eca01b40347ddccb1062a06ec06a80d3019a031c02e86510c9e194c114802d0062066c21d819f187a332c64a80e3010a0a9c7dd500d99620c542ec817301c2034c066805d201a168c117856d0b0e4024649500d862a176406980cd00ba08bc2b690090822161c6744fc9880a0fba405c56d045517667ce81bd181606ec5fe80b717ea202c208c0d501a6193c47c40b7837a06ec7ce80d501a6017432780b708222fbc5fe8c0b01c60aac83385d920d202ec349878b0d963f2411b8bf3179e2fdc0ea82250ada17cc4054fc981a6031c32786531f3e08748068bf68bb306ec1cd441180da3f2420880e318b630ca208cfc9016e05cc07081bd01aa034c02e8411047608dc6198c510bb21df48254411816e1044839c2ab1f5d401e06980c70c9e194c7cf821d1fd740346184faf80ba24543ac86cf043a003c0028fae9f9302dc0de80d3018e017432786531f9210441558feb200e24543ac86cf1f3e08748068c9c922b017434286a912293fae7e48411055602dc069805d01c603745d89033200a2f4461880f31fd63e7a803cfc908220aac05b80d501a6017432790070efa1a54366821d044600342b680bb0be641c62328f94a00f3f2420880b72096401a837cfe30445401e06a80d30c9e401a208c0b70376031c02e86510ca640f461b80e300e619f4340878f0f161a843608410a0db30f47988c3aa0971b0c3538ff09f9308dc83281bd01aa034c3278fc9209641b46268c6b20a60b5c2f7866318d941b60de8bcf193a41b42fc906aa0db2f3c06a80d30c9e17bc835c663193d30b66188bcf185941960718c40a09702dc0b980e1037a0354069805d0c9e17643be86a70d863fc462190078cc63fcc6224ff1818e0174328865308213f2605b817301c206f40dd80d501a6031c02e86510ca630dc62b80e3179e32342ec877d0d4e1b0c208c13b038e03c483240b782e603840de81bb01aa034c063805d0ca2193c208831f016e30dc668823b046e085410b80e31946315c5e78c8d010a3f242f78cd308ca168c05d8ccb0d263cc421d878b19920e8439190069f9317e46698465179b02ec7e481cc882306ec1cd8f9d20962eb401b81bd1816419c0dd8bfd05562fbc071805d01a641a405d86910f2219ac347878f0d7a19f4343817301c2031c328865300e6084c2088ff1033510467ce8bef01aa031c328864f005e03c407e843b002a2f346028411034e0262825cf9d037a302c83381bb17fa0aac5f780e300ba034c83480bb0d1e1e3c35e867d20662f3401c8073046e2fcc8258954a0d302140408bf7200a2eb2833c6510c9e11742308c051e62300a05bc1bb01a6031c02e86510c9e194c18f903d186e038c039867d0cfe1e3c3c8868f0d421a2482c80b7053e0a946518c8d20a64014136826f177e00b404b9065833e066a82cc1bb186e038c0de8cd100ba1944327905917ba03cc09e84b719923cc4665808708ba02ea82cc1bb186e038c0de8cd100ba40cc5df8081017611742309058a0c7328c18f8bf8a097067c7ce9049838e2fba81dc1c71859176615281d5010a193c34a86cd017608942b685d90be63e5467e502f8ca60ad482a46b3802a02ec359866a9fa317e42f64c518c9e194c6288c87011a3f425e7c1d9179d407621d8caaa033082c394c1d905291c6638c8728a00b02243278653050e09a27f9c5f90bdd3f6680c80ba9f1f013c14581d904093e1e34880ba9f0b038c6174f1581ea03cc60a8f9d17e932c604688b69943067c0d1895517792f3e3278653011a0a141354bafa076071a5b8c36502f92dae81c868a96cf03dc09d419980d20662546c08504a129be7bc80fd036d0b2e04586510ca6006c029804f0595292e158826c916f193c32988b681c30384612806d06aa28e67ce861d0c22059c107833c941701740718fd8940f3fdc36049bf80ca011c78a497d8ca225f24dcc6a10f1e1af40e6497d8a66147a4aac08901d60a3480e48b783be0ae4136480b8cc63032404c2b304510b2e0db819a81c30384165837f07320d841c1864f14b11c260aa83988597193c32980e106fe25f41cc419985663e12070c64f0ca6066450c8709140e03844dc8cb681c3193c0cc86530e1226fc50c8a071012202c4aa80e1116e06ec1c982bf056a282c1658b67194208cc62a4a0b8332) (ReplayFast.packedGroup 6 0x5412983a10b4641725e8c22101aa034c3278bd10bde00241cd4bd18caa10442fe46778cee33a422d8cf08dcf33440e08bfc8d031a043c586e7059910462088220870f2f441508c8c844308840df839b0bb20e1a619cf99182e07542324c2d8afe32a260dc36514f92f560d18892870f08840df83870e2b1c5415682af18ed1c5664282ab19a50e1e67d9065044206fc1c380b70ca2193c32e8c8319a2309c38a8c9d06ca2f5422f846317772eec6774bd58e2a32740ea80b7184e020c06a80c700ba194432780bb0d221a4c3c8878b0daa1c8c12b85a319de3cc421d8ce707420ea42b78fc919b51c5605b8c270106035406980cd018e0174328864f0ca609b401881cf03b210ec6358cef046e117c232856d0ade0fec67346bf8ade3f22350c56f1901177e2d18a8288cb3e9410f43878382088660480d300ba0884350846505560c7c1c385df17aa037438b900717621b2c802878b18621c5435f4bd5863e0e1c8394bbd8ca2193c22f846320d91c5e1bf839a8447290c11145df816e303a1c3c0b7181e08dc11d831f05560354069805d0c9e020c6199065185a07541b283870e2a1c5c3c5877d0d96177c1128995188911961108465186d290e79682cc88cb034c1108a5518861a8406a864f177a119414f82a5055a30cc6188c451f560b5c2f74465816e303c04180d501a6031c02e864f0ca6290c18d8c35072a30cc0728465188a17cc2b682cd0dce1e2c365821f20163faa232cc3308ca40c25dec23d047630d41ca8c3294ab070c61b4a4380ba401c36787590d522d9a374c26f04a11a861108c2e8bb3035406983818c9e3fca110c3811902070c07180b701aa031c02e86510c9e08842ec86a114aa1b04361878b0efa19bc34086a50d961a543748a4300e608ec10a8213183232cc04180f70176005422e83a12039290e071805d0002000c09e8a430476085465980bb096e11748148caa948712b406a80d3019a01745218c5119660a9480584b70ada0ffc6544a4381c6290a52ac0e30399290e14f82cc8d43038c34445d984420c6c0e180e3072a33142ec8c550d131a34340878b0d8207322ecc0b71836020c071805d179e32846458fb9054a02ec22e8461205232f2110c0e3016e3c542ec82211832304c5e78c17054a3ebc11e83951835176678a80e300ba020c07b8b6714161a84353819f03461e3c3be867d0d2a1b343468689072a1762346c05d046e00ec03945d981c617645d98bbd179e08f45dc82a51f5d17664aa85d9047a31521c0cccf07021a3407180d3018e0174327865305563ebc11b8a4304d2295407b8b6714161a940cf81a30f161c541cd838706ca2ee44aa8c4c94ab02dc6124a438d1a0e0407182ab1f5e08dc78a81390c3a18441a180b701aa034c32886190c9e290c0708c1918262f3c60b82d70bde30a47f485a31e62408c2c58a5494870aac02e865101ee2d9c50586a50f161c541cd82d7070e05e4521468d870202dc07180d300ba305463b80f716ce1a3450586a5176a067c0d0878b17aa1c544798ff918de0a9c35fc365070d0e0605b80e301a63e1460a8c7701061a345da8381033e06845ea88f304de3fe463782a706ca0e6c4aa8c4903a6094436a87910d7e07327fec0d501a6193c2f985910bdd3fe6137805d200a0a2c6398c490542090401d82c700e63f3681c86e687031a345da80b7182a038c06980c70c9e194c0e38f950d860e041b2877d18de1ba41368269200a07641378c7318920904163468d816e305404180e301a6031c32786530346071c7ca86c306ca1df4637868d04d209bc01b80969f2b03dc0418fcc9f0b0c7c667491582c614ca110c0e3016e0354069805d0c9e08dc0e88faf122a0ab43ac8c290d9e088278ac0e304760a7c7d74221844226562b685f28d130354069864f18a2075415280bb044a3ff42b685f31969176607180d501a601743278faf00e60a7c15282ad000a00ec6288221200a15b42f98c9e816f035406980c70ca2193c32981bd016e17644ca8689190630bc8068c6f20a609b4137802d0062066c21d819f18fe021c8258f85038e282c3618f150efa2f543469033012e2ed2344c5d9037a3e7406a80d30c9e32c48348ff91f2a1a227fcc6510c22193c30d8085010e32548238f31096e134c29788448d1341a465885d9037a06ec7ce805d0d12323461880e320763fe405d503b9962035406986110c9e194c30d82af193e17cc2c4852f09a6324c25b838514ed3fe62ec8cb11862038c4ca90748d1341944ca85d9037601743448003207a04ec1538ff88d13419483489950bb206ec06a80d3019a031c02e86510c9e194c344819b005a00bc078843b02761a9c3be86950e4a02ec15382a90456332c669856d0b1240246644bd1854e0a746514689a0d217640b980e1037a06ec7ce80d501a60174308864f0ca6186c344906517a202ec15382a9049e334c2f985890a5e134c6648ff1896e29da5e8c9950bb2017434786930f1e1e2c35e86a5027603cc7f88bb120662f42344c19f02e603840dd805d012203740db868904de092c13a80bb0d1e1e3c35e903b0732075c165830a8d13037483489950bb206ec06a80cd00ba025c34586890f161e443528691028202ec25684b7054e0aa46648cd30b120ffa83ac68f0d261e3c3c586bd0d4a3fc2834c1bd19f1416606a80d30c9e))) (q (q (ReplayFast.packedGroup 6 0x74e0cf80b7044232c47cc8c3117ee322c0d18bb912aa19e462641c58d221e4439786d50d5e3e64328864f038a074c0c0817f00221c2c1b28cc919a63cc47f58cca8e1732348358c9c83a7030406386510c9e067c0e987090e16332461b8f310342068c6658bdd177e168c026841d087a02ba385c6510c9e194c1b286e915063cc43318fba8e1331146698beb06ca09bc0c1800f04a1074e384901c8393302c2788c04817305d411080d501a61944327870b0386070405c8257039223cc12a8f311e2a415c1b28a551f2a074a52acc0d08be301212ac1c1038605d405b822119623e6461d8fa904a923ce6588c931e2a247212bc257054e0aa46648f1519a5095e6588c8d19263c547ea41c981721c2c0e081c302ea02dc1108cb11f320354069805d0ca2193c05d86910f221abc36a82551e623c5433781c902fa003c07b82571f9e30320e4c70b017219bc347878f0d7a070c1b281c9186d19be347878f0d7a0884658903284ab300c6498cc901ee2dc205cc70b0382095420880b903a72ef462240b9844232c40ba891d017205dc0bc819f17a202dc7cc80d5019a01740d081a319f6117c8148c0517c62f0c670895511e63184137803b03a6094436b878b0cde1a9400a9007074212b41fc491da08e117c64f42558e16070c1108cb108220954405cfd518d9095638581c1082205e40cf817517a202dc1108cb11f320304063805d0ca2193c05d868f0d221e3c3c886bd0d5e1b5439787250dd23cc40e68c4514aa30f466d85a30836095421e809504de02cc5d846e9833e30ec0d081a317c22f044aa88f30dd2317a392c0b7044232c47cc805d01761a4c3c586a502ea034c0668c9317ee2d9c18a8587045d1c2e0ba80b7044232c47cc805d04a62fec2088cfb055202ec347878f0d7a1c2c39281c718851c963858221196205d412980b70e4a104467d82a917f63e64328864f09e2202c7988c3d123a3012405c175016e08846588f9918762474601470b816e08846588f9902ea2fec02e8253082233ec15480bb0d221e4436a86510c9e067c0bc870b17d2339a385c179033e02dc1108cb11f322f440ba8bfb00ba094c392841119f60aa405d86930f161a9439186910f221b54328864f09e2202c7988c3d180a06840d18be317862554479826f0e15202e0bb8c030a1e401a392c22102ea2fec6588253016e3e6402e86510c9e06fc3738365054e02ec40586910f221abc36a841102fa003c12b872519ce33f47988fba8e4b05d43924bfb81aa034c328864f17e641c4673905918a12fce78a8ce49017067c1108cb102ea094c0df86e7054e0d9405b8f9900ba194432780bb0d221e4436a84111016339c67e8be998863cc40d081a319de2fa45e485a311e609bc12a480b8dce1c9627886630ca2193c7c946e78ca2193c6648cd11e6213c46654253a08e13c464e4175816e08846588f9900ba10447e481751852305c81d82a9017505d68068411044232c4328864f0ca605d41298a830dce070c6468cd31e5a168c66546e784a61b9c7e48411016e08846588f9900ba2fec05d903d18d603dc604425382ea1b9c80682530e4a070c52a8f9517f91c963738fc9082202dc1108cb11f32017467d880b01760aa439280f717ed202e1298c0101ee202a129c6e71f9210440bb825303861c945f9417582ea1b9c8068fc9082202dc1108cb11f3201747fd903d017632445fdc3e30ca21844327861b09a62fec67d503d8dce02dc1108cb11f321a3c348878f0f221af4357817f01ee41227fdc1750dce40347e48411016e08846588f9900ba05ec60080bb0e4a32460e18c6d991a0aa46694725844232c406a80c700ba19443278cfb05522fdc64e84b709e2401c64a86a708761df41d083a90e4a0fb42028c9098031a4c3c586a50d1e1e3c35e86e7201a071c636480b8dce3f2411080d501a6033406386510c9e302c2788c050876202c1d48c008dcf40347e48411016e08846588f9900ba04e40df86e7191a334c15480bb0d221e443978f2d1ff6332a796c0b7044232c47cc8fc900ba40342088cd3191a0aa405d80d501a6033406386510c9e10ec40583a9198d05d60bc817518d7094c0e1841104a633ec0df83e3044232c432886110c9e186c2698bf317f70aa45fb8c9d096e177458f4bf384a606fc5e88221072a067c8068fc9016e32c47cc805d01761a3c349878f0f1619f43528c6d03462eb480384b7198a2f244aa8c6b0cf3090c33c4bad80ba2fec5d6895517e600ec121807298db01747968bef18af12dc09e4253833e40347e4841117a202dc1108cb11f3201746468cd3186e0aa40d081a301762f745df869112aa23cc3c88c5704de19ac36a82528e1702dc1108cb11f32094412a81d318da31ac2d1870aa0773f242088221016e035406980cd018e19443278ff90876202c1d48c1ea067071c618501d986206845ec501599623262806cc41016e08846588f991f9201742088fd517991ba60e986e8a00f017409e4ff9844232c405b8fe981c23fa46144feb8b46107a7eac2a720cd202e349878b0e460e84018805d080a202c1f74fc988223ee62318cfa9f4b12b47c2c0f702793cb652a8c429e2b193c7ea4cdb854e0d9400880130306105c12b4ca180ba4052628cf3119dd30d625b8ff484a708846588c8d016e3e6406a80c700ba1944327803b03a6) (ReplayFast.packedGroup 6 0x17432780bb0d261e2c39186cb038a2f446498bbf057a26525e8c65108e214a425680831ffe2f0c6378b6717ed2f0e32782bd0afe17ca5dfc05d0c9e194c63e8c931952023415e826d0476073c10f41c58ca202dc2388529095a01743278ced074a0fc42b681c50be52ef62388bb18c9e2eb615b8ff296e312fc2994b6781ee0c7c7fa425599fa0aa42318083016e017432980bb0d261e2c352825519060afc1c98315066a2d9c60542558552118c041805d03aa09542b78465047632ca05cc0b919f129e66418cfd0c321844327865319ce23fe2c588f38ade2a5235fc2b12009095604180b700ba194c15a8393062a0e5412a8cc4881f197c67e42538e4a025c207817582ee005205cd065017205d43d382530012333a129c0b920e2020c12981750f4e33ec154805d01761a4c3c586a5016e194c1598ccf07260c5419a81d396ce30220bac0b911e61e9c0ba80e5199e0ad465741758172074c12988f30f4e33ec04786510c9e035c21d83a907420a6c79890710106017405d86930f161c8c35f82b511fe05d42b790368d7f02e467d805d0dce31dc35f8cc691e7419447948ff99f631f43848ca891e702e4838808304a623cc67d82a900ba02ec349878b0d96193c32881d31e62339415480b700ba194c6408ccf03aa15bc1c98315044923ae1d4841d81d6115a129c64f0ca2074c79880b920e2020c05b86110ca6186c4798cfb083a32c41298c8d057e0e4c47f8315066a2fdc2698c3101ee12dc5058ff502f2177453c441d817223cc67d81d3011e41c404186510c9e326447580d705360aec158843b0dce31dc65183a90ade039411d841d198d23ae64c80b919f6074c04781730c9e194c47f826d03b223ac38a82a3055a31cc6248395200a31d45da852f036630bc1218bd491d71944327808f0ca609b40188439087a09a413786111e6218642c590710106017432a80bb0d1e1e3c3438725178e401405585fd11d632042b78ce494870394657491d80ba32146748cb519be08ec01e840500ed23fe07280dd193232bc8028bc691e702e43d3c66319f51c9601b809a8e1308ec81846d784760b32338c66319e119b681c86d6817302e467c46698476290c7cf417580ba1184338805d0e461b2c1f7840518f6329c0ea823b043d02e60ba82c1056e0a6c06b80c909e2020c02e86510c9e33b4798843b075232046578ce519b208ec0728461007a101405c80ba883b1014650417b847611920bac41d02f602dc32886550c9e05d433485ef0be6074c0478f31086e10ec0188025003e0ea406c8457014603ac297858d041219b4384870b880a3362384c65314bd1ba605b865307260c546558581053a3ec463f466f9e960e547de466989e211ac676441d816e194432a864f02ea0a9c0e9808f1e6211ac21b843b0bde17cc0188025003e0ea406c80db08ae028c07585810b1a0824672808300ba11846328c81195e08dc33441d389e233b20bdccf903a6107432a864f02f6023c328846b086e10ec1d48457003e0094018822103a602dc2f785f301b2028c075858d041232646328ccf082232ba336c6e718be32a4208c2711f2d05ee0e984f1082205ec0bc80b70ca6072466582c307260c545058c3c882333e40e98411083b0b0c66744118caa193c2788ced011e1944235843708760ea422b8067016e03640758ccf11fe0e7a12ac1d5047a1e9c05d42218ca6023432782bd04da00c4328846b0875074e1b28174838b0af464c417589e21944327865319da023c235843b0062326415e826c81731a4c81c8076816f419411080b701aa034c328864f02ea02e46108f311e2a3fe205cc0b902ea02dc1108cb11f320354069805d0ca2193c32981c50386070412b841103a60954798841d0cda1abc3c886910176295482b836515063e542ed8c448cdb05fc0c080f706ca2ff220ec0d301aa08840ba81c304ae02dc6588f9900ba247433780ba83a710440e281c3017205d4328864f0ca6074c20e866d1e62415c1b28a830cf3176c67d466da05219da20ec1d30822034c06a822102ea07140e18257038202e45e880b719623e64060805d0ca2193c05d86910f221abc36a872f0e121074798866d01ee060c1b28cce8cdb2ff46028cdb1fd5107666483650dd1074e20880d301aa08840ba81c50386095c0e08cb1123a1c920e2c0b902ea02dc1108cb11f3203540698411038a095c0df8cfb055230c45fb866d03a63ea40bf41d3844232c40e2841101a603540ba825719f60aa46188bd1072a322c8238bfb017202dc7cc80c1018e01740cf901d03462ee44aa804d189a02bc01d8243087a01cc33e878f0e5a177420e41c5882208845e8817517f602e405b8cb11f320174328864f01761a443c886af0e5e07141ca81bf19f6074c0bf801101ee300c5fb8f3111e5074e05b822119623e6402e80bb0d221e4439780b917a2194432781d30e163cc433c801101ee23ce7f58c048cf3193c328870b1e622f440e980b7044232c47cc805d01761a4c3c586a50d221e4439780b90cf22fbc61e8feb027a12b447946798c9e1944798819f016e08846588f9900ba02ec349878b0d4a1a443c8872f0d1e1e3c33e80b917a2068c5d69007095a23cc7f58cbd1786255433c8c6091e7035406683a107f11c2e0cf817517a202dc1108cb11f3230ec6018cbb03462f044aa867918bd)) (q (ReplayFast.packedGroup 6 0x1a4c3c7878b0cfa1b2c02e823d00e6001410e45db816e05ec15a865307260c541ca80b9010605cc02e865119823204620823d1782176c15283ed0122068c0d988908bb741bc05d417b999e02e405b86510c3a1844327817b08b2258c5d88fb919ca3cc47ff834314aa33ec640831f0bb629024b1c6510c9e258c8388cfd08c6117c6288be892c711645d8417b810601744b18c2d17621c5405d86930f161c8c3528cfb02f62ed44b18c2d0106017405b8bb10e2a02ec349878b0e4633ec0bd86510a5212b42868bac985b02e432886190c22193c32980cb01ae11b42388469038a1c2c6408ced0b1615bc5a385a319322d2416b826892c7258c5d88c0a92c7258c605c7a719f1258e06b80b9010602dc02e846b08de33b467c8c8119ca0e9415580bb0d221a4c3c8878b0d5e1c8c5e0900907de0fc46048407095a258c67a4bc18c9e2f02600c72117f71e443974bf9811e10da5fac0eb01b12fae16c80d897d3339c3318ce8978315b47e84bbf86aa0cea4b1c0d10c3a18444b1815102ba0cea4b1c0d70196020c3278653005a03c407d826d030605fc1b2901c8173419405c422389c2133a0bac0b700ba193c32982c3072617cc18a856d0afe30b463e823b044502e632880b9016e05d4292852912bf1384299417b82f60e841d28ced0d4319443278675811e10ea0bdc4630ca202dc29484ad00ba1a841f8417582f602e430c86110caa193c236847119f62efc6648175195217f40048c7d0b1608ec4af85d712c505d605b80d70ca605ec05c846d177e33241c9831508e233ec22c808300ba05d46588335192619d46014175817211b45df817b1992194c06b80b7072a32ec1c9831508e233ec23484590106017463e82ad047a05d405d8fe320812efe0bd80b908e233ec23686190c2219546678bbf195e17f40048c810b1615bc11d895e977f02dc06b865302f602e46678393062a11c467d8459010601745df8cb1066a32646048675855219d25dfc0b902f6333c1ca8cc108e233ec23484590106017464082ad0ade08f40ba846503aa326247fc23b1f350a8e15182ad18e523e618f85a314311c2e2368ce482f741940bd46c980d20acc06c42af99da33ec2d182ae87db2f1c35f8c98855f0f8c30c86110c9e194c47f8c8082f70abc81483ed01720abc234817b0c9e118c67d88f9062f023c328864f08d210ec1d483a117620a9c041805d190232bc66c81d5047600f420280770cfa1e3c33386c9002a3e7c07a80f7062e2f9c604815519810fb632880b9016e0abc2348529095a023c327843b07520e840bd82a70106017405d86930f161c8c1f69028883b023c328864f08760ea401284370caa0acc20e80d887db017438583ec855f0abc6764b6785823c52157c0b902f60abc5df845906ca117c20a8b6719f60b045f94b678c9e194c05b845906fe18743088717176219dc5b38c851ffe0c7c1a18a18855f197c157817b054e020c02e80bb0d261e2c35280b90dae2f745e08be38c9e23e25eec651016e1b5c29484ad00ba3e145b34bc18ca202e405b86d70a5212b40bd82a70106017405d86930f161a942868bb5175b24745b8d02118112d9e6748fff181924760418b668daf11b42388ce8855f197c05c864f055e1b5c678847111f11b5e48e82c119f50abe157817b054e020c02e80bb0d1e1e3c3728c810dae32ba48ec17b054e020c02e80bb0d261e2c39186910f221b5435780b919b6094a157c0b90c9e0abc678847117590abe0bd82a70106017405d86930f161c8c34887910daa1abc05c8cdb04a60adc67d4253816e0174328864f038a14a425683f10ada17cc67d41c588e233ea0bdc0b9010605ec0e28c9904423ee481441c58ca202dc2348529095a023c327843b07520e840188f3106fe01743298c99116e08841368715056202ec34786930f1e1e2c33e8723123a07145b88c7c838b01741f683f1080a15bc63d417b838a05ec22f8cec82f740540e282af017232640ba817b01720abc041805d01761a4c3c586a504a62ed605b805d0ca231f47ff846d17ea3e942944253811a0abc02e80bb0d261e2c352868f0f1e1b941bf80b70ca2193c3298253019e035c29484ad16e23ffc25f8bb504762f04163c26b04de0b1a5e0c6930f161b2c02e8031039e087c2b68f74976b0174831814117f12dc6046868f0f1e1b9433e864f0ca632a411d8b7104de09ac0ec868d18bd2dc615782c884a7023405b86510c9e194c134826f16e21a3c3c786e5055e32a411d82c682f70abc041805d01761a4c3c586cb0d1e1e3c33e83e302f631fc8138cab0476087c002807282f7020c64083a5011a017405d86930f161c8c05b86510c9e194c2b783f1095a14a406b826d195e073c0bd4175811a020c02e80bb017202dc327865305622f3c35f826904da09bc0e781751766094c6704bb38ca22dc623689958a522dc429242538d221e44335868f0f1e1a1c041805d18be2f0401d825282eb020c02e80bb0d221e44335868f0f1e1a1c4ca803b176631fc5da83a502e92ece02e856f046e11924cac6910f2219ac347878f0d0e020c02e8c6117660e9401b817582ea025a0e2c0b919f6193c23881c511f30b0447c41c5816e11c45de8995038a2f447ff8bc318de321c5fb823b17ab0c7c7d74bd199ca2efe22d8cec932b0a841558c72838b02dc5de84710106) (q (ReplayFast.packedGroup 6 0xea47bc8c1f18523054811803d080a118c1f8871f0e421c9c3c787910eb21c7433586cf078e0f14525800301c214e402e8f99182e07548059043002a08dc190831d08f6407a18bc1c50ca202dc12a8529095a14941f180b90e2a184430d83171f3a088a18bc3e30cee000c02e8c29182a308c163856f074a2f3c1f88c130e4e074411b87590d9e087a0c0c6510ca60602163c0031fd10a8e5fb8a0b186109ce0018c24838b095406b80cb0006038405b86510c9e194c0e28469184a33b40ce85a3005a09b464c42558172302a0e7c05d181a073c64241d38b462fda0e7c31f027503d63318c268173333c5d880f520ca000c05b86510c22194c30d80cb08b211ac238846f0172309452a8ced1f3a06740438c0909a603c425b8a75070a073a05cc00308de116406880cb20ca0adc05b805d0ca2194c05c8c21010a0a9c7ce819d0176300c07886930f161a9409d81d3063e31f20e7c3831fe906161558c6e81eb03d4667418181163f140ce802101fa061406c40f5a0ca2ec4001846f08b2034406580f5054e021405b805d0ca2194c05d86930f161a940c081d3184a29547ce819d039e30220e9c003016e0174328865318423e740ce8c03005a03c409d83151011073e0788c56830303d404282a708b2017405d86910f2219ac237846b0196073c0c08cec839f021400180e1016e01743288653184231f4670819d03aa105c07880fd002a00e45f040f5a02a03d20c2c0eb036d05ee398867c81eb2ec40c282b7019611ac237817b017203d41558180830b03741f64181810e116415b800300ba02ec349878b0e46309452a8bc11f3a402460440b9800602dc328864f0ca6308405c8c9282f7000c05b86510c9e194c60a80b918dd03d600180b70ca2193c3298c23192a02e6801819c801f31dc67d86510c321844327858b199215bc5a34003a0ca06040bd800301ea003c32784590172020c3288653195e2f8c640823b030a2464126894c801f003c65740f5830203d40018459017202dc328861d0c22193c3298ccf17c60d9464081cf19ca3cc4676845d16e2408418f83431425073e001845917c6116c2308ced062e33e207ac0f50301060e328864f1775060600186510c9e33ec231845f19ca3cc467640f58006326422c822117862f42001c17b0172177c00180f519f6002412b81810bba017403686510c3218443278653123225342eb824d0b4641344a541818006177c007cc990576003a07ac0030bbe02dc32982c3072603d414e8181062a020c640833517c6302412a8a5501ee30d20c0c5df01ea0a7405b80030ca60b0c1c9831500ba19a207ac0030586177c007c0b70ca60e4c18a805d0c9e326404688b71f5609b4640826f039e08ec14f8fde8007333c001800f02f602e41b286530ca219542fe8a8480074054001400f810601742ef817b000632c41c380bb0d221e4436a86af202a333c05c80830ca2194c1b288070306060400780f5033e0944137827304e22f9c5e38c6517c6014c06280ac8007177c041805d03a61c5405d868f0d221e3c3c8867d0d5e131c1518ccf01721944327865306ca2a0c8148003206a3212001c08301720d940c1800300ba08ec03942a39902020c02e81d30e2a177c0bd80b90476195464c85fd19f60b1c2b682a2858f023405d868f0f1e1b94327865308ca073c16344c783a605ec05c86110c320f8c2c586510caa32042fe8cfb0ade2d220e9c4c70bbe02e432886531902074c66744c78bbe193c3298c811932333c155808d057a09a413784c68bbf05ec65741d38476074a2eec23b206d131e041805d11fd0a8e328864f169a175c5a44257854633ea129cf2f054a31ca0e9c365123105ee05b817b0566074c22c825717e633ec22f825284af116422d8253883a33b20e9c17b056632c404180b700ba194c129825707260c5419a84c717e633ec0e98c98898f020c02e8c990bba074e15480bb0d261e2c352805d03a5095e129817b056632c405c808300ba177c5f9825701761a4c3c586a5199e1e9c26345df8e1609542ee8ccf0cc6177a2eeccfb04ab11bc672425382f60acc65880b9010602dc328865304a60e4c18a83350e5e0e0467d889101ee177412a8529202a12b41548ff48e5f094c0bd80b70566194c1c98335062a32c405c808300ba1cbc67d88910bba09542348c9919da0aa440545dd87c6184430d850d09a61772448c25302f602dc159865307260cd4604480b817622445fd86908bbb020c328864f01ee12dc58f85dd1fe91cbe1f180830ca21844327861b08e2295429784d3193230242ed80f7096e2c7c1278ff484a705ec1598cb10172020c05b805d12c60e0440580bb0d221a4c3c8878b0e5e1c8c6678bad19f2107480a8ced074a22441294bad82f60acc4b183810f4d258e0bd8cb1010601744b18a55101602ec34887910e5e05ec05c8083202a33e423481c5112233b252ac47119f1258e3308cce898f32c405c80b70ca2193c32985df0a522f7420e84c706ca2a0c2d18bb319c1131e256805d1926131c7c28bf68bbf1944327865319ce327467e8f3106ca177c6774891874a3faa12ac2551939176e328865314f905ee05b861d0c22194c0bd82b507260e5419f85db08b22ec4365ccfb20e2118c81045db82f6176c67d83950106330464080b7056a194c1c9831500ba0ab405d821d8d1e) (ReplayFast.packedGroup 6 0x333c0078cb101c233bc64a83650ce2000c5cf8cef0ca21844329861b028614bc53e850f14ee13240ad84d281c3003c6588cf901c232620a1c46f16cd04fe0468f0881e30194024807c817711b42c540b78b4633f2007c39b184a333c6768653001e034c32780c701e2003c30e8611016e0d0c0a180bb018203347f6813e82871764007413f8caa114c64c8365027e302418f8c80827f194432786531432284c2098a1081eb197c67d40bb80062e341b2819c816f003c06a8bb1038202ec05b400f8ca6003c327808d056203c613680b901da024a05dc159073102de0018ba90cc62e9a049c023003a01f201acfd90135003e7cc8651017606046128185001e00d46658cfb0b46024c4ca83e30dce05d2049c46d027d00d630e8611068602dc328864f0ca60d9401a8c7f180a33c403081d501ee0c7c50c86630bae33bc112846d0a521b3c25687590d52050a01ac61d0c220d0c05b83e306ca0674076821d06ca194432786530fe61fd45098a19082a13c40e285a3082e03dc6428cfd0dae075429484ad123a050c35386a50efa1e2c33986d90d620054128817d006a024c137819f015a2f2a007c1850302309430e861101760d0c00186190c9e186c2c580f1172a332c63b8cc919f62ff42b785a3001e294c278831b19a232dc0b284cf12f903c630881810c32162c0c28c250c3a02ec1a1865306ca03c463f8c0519e2409c18f8a1681e306140c08c250c3a184405d834301e2073c32886110c3603d20e7c3650ca2193c32981cf1506284c2d181d31909073e1b2819d039e08760e9865f1909074e18f8c08839f031406886550c9e194c50c841314223fb4229419d8006193c3298b8b16fe23e45d441858302323432f8c9e8303060460e8bbd0cc2309a0c0c0bb0302333c5de8bb106ca14bc2ed8ced09e229520c0c2b70c3a18441a180030ca219543278b8d191a32546378bf700ca03b418f818108de036404487ff0ff2114c20987f683032fdc32886110c362ef464984d3193a12dc2788a34817702ec61241758ca2193c2978b3881e30d9407885a30cc629e2078ccfd01c313c429780f0817702ec0708ccb0cbe33c2070c6110176186464c80e1027e3ffc2c5850d0c9e194c0ba8c77199233ec2b785a3001e2a540bc8fc711d105d609c8365055e2dc209fc13f199619c4677413f8a5e04fc2078cd0827f194432784f119f6168c59c40f18ca2194c60d40e18006194430c86110c9e194c5c58b95173e2ea41b285a315063f947ff858b11e62e7205dcbb1199e198452a40b980062e8a05bc0b7054e0a9463b40b7830a3232036c77d0d39000e05c806d20ca000c05b81d3001102de05c806d20ca000c05b8653057e0e4c19a83151962023c32882731f8a067405d8181033e03c423582a3055233ea001c06d011e02dc328864f0ca60384001819d005e10ec06b845908d6095c12a400380da038432786511e6202e4001805d0c32184460a8c21183208ec14f81cf19f6162c231856f18661f0c82240e18172000c05b861d0c22194c15a8393072a0cfc7ce8c2480db419405c813f016e194c15f8393066a0cac65881750ca6038405b80b9072601b451c40e18ca602e405b800301c2193c1638c17053a093c1258c19043a17bc33782d70f9d08765f686110ca6186c238846f184e134c2978ff1184105d605c813f016e194c15f8393065609cc1cf80bb8ca2194c04580b7033a03c40168fc5033e02e415f8393066a0c54658806900ba060415180c508b202147e580bb04462fba09fc0b90c3a184409f81751f3a290c0c1d02f072a0cfa0bac0e30006303a09fc0b9016e194430e86110c9e194c09f829b07260c54139808b1f3a3f140ce833f033e00b4078839504da094c151413f817202dc328864f0ca609cc045819d005a400409f800301c219e409f84590ca2194c139808b016e06740788fc5033e02e47ce821d0c9e0b0c2f98393062a0a8c0ba845b0dd2301209fc2730172095415d813f010a021c64a413f8006038410e80b904e6095415d82c3030633ec02e80bb0d1e1e3c33e813f0b461c2463f42558ca2194c04580b7033a03c40168fc5033e3e7405c805d0c9e0e4c13683150546021405d868f0d261e3c3c586bd0d4a071c09d8bee843b02e400180b700ba18743088653056a0e4c1ca8315067e04e47ce879318463054043821d017611641c086ca84470174349878b0d4a3f9a0e9c46b17c5073e00180b708d61a840178f79184907160e98c0c830732ac64385a3196904fe3288653011602dc0ce80fd190e2f647f08c6e81eb14a4111852481730e6c66780b9016e194432a864f038a03d465882b303020b1c0478437087623ac36440f5838a000c05b86510c9e194c12a80f5011e3cc421d8c21005e067207ac25501721c540e2800301c202dc02e86510ca603d40458f9d033a0604010802f01e20ac40c18529095a073c18b85a318fe338460281d5063e0c7409f4317862e32520e7c05d181a327c6428ce9063e07540e7831d8d4e1df436682250ada0fea0c1c2b119f60c5c3318182862f1944329808b016e06740788f9d0006038402e808708be168c6378bf7063e04ec353877d0d2a02ec0718c3081eb000c05b8c2118522ecc07a425581721c540e28003016e0174328864f0ca6095429484ad062e10340478437087610f4018802f0742))))) (q (q (q (ReplayFast.packedGroup 6 0xdc03945838062082a00ac58300291b5e01883da8dab189c32c46cf940e04f2366c2c30be11b2e13780b08d8f0c547fa46c5874e0fea361c4f10dd91aee2e2829283bb08140ee840e8d7315a41ee46638cc61412226cfd7012d0eb601c84a885230a4432c43ab875a0eac3124291809e0a4422680b08d630a4432c46af889a19621a0c6f90dd90ce619c8617068100d60408034800f018c00344cb89961332356c12d1e211aa615082cc8d4f194c79946a581021c9234ec0031fc90c2e029830a8a47000c291407780ba01da039c05d00e501e602e807880eb017403a409b8102026a1f7c06307dd025e04080968837021c20d43f180c60fc210fc061043d04f602f813c8283017c0a04419810e106204cc0810131107e043841e8d371e343a746958f1a1db2349c78d0e951a463c686fc8d1f1e343b046798f161c0a33bc78b0d3512ae3c784aa8ce71e3c39646718e361c4a337c71b0ded19ae38d86e28cd31c6c35d46678eb61d52331c75b0e9919363ad87448c0b1d6c39c45df8eb61ae22eec77f0eed176e3bf876e8bb31dfc39b45bd8efe1caa2ddc77f0ec513c63cb84f08b731e5c3b845b78f2e1da22dac7590e0d15ae3ac86c68a5b1df4382450b8efa1b0a263c791098d14263c886c48a0f1e2430245058f0e1812281c7850c0913c63c08604802b19cc00a44c78cd60052255c667002912a607181c180ba0702253c0f7113512960348808894702347a0447b811a3d0a219c08f086502d604480b48163022405843118c5a0c42114c069045110d604784348873023c21c44658c9e16da118c069046108b6034822c845701a4115422f80d208ba136c08d04d90996046826484cf02341334269811a09a221dc08d1e0d09ae046826a86f3194c1bc44378c56129220bc6510a09103e32785ba8803194428343ff8ca214221fec6510a050fee03583fa82a3019c0a840af811202ba056c089015902ce04480b287f318a42b543ed8c5612aa1f1c62b094d0f1e31584a2878b18ac25443878c9e16e21c2c64f0b790e0632785b4861f18b418743138c5a0c4a186c62d06190dee313864c86ef194c1bd43218ca60dda18ec08b1dd9065e0458196832b022c0ca419b8116066a18bc6510a150b1e03583fc855f01ac1ff42a980d60fe201fc40d007d0a9e3168f2885470ebc791429b80d23bfa139c003174d095e0018b9e84ab000c5ce425380062e62128c0031725093e0018b908497000c5c6422580062e2a111c003170d08760018b8283a7000c5bf41cf80062dea0e4c00316f107160018b8083832ebc03940b784de02da0cec54f006506162e1865883071bcc0c0c77f0dbd05fe0728fe082fb173432c41598ba20a4a0a1c04501d23c4a05bc2fb040901f60358400807f003c30e8611007e3e740c1403f801e050c7c68f91056a194c1c980b71f56031c0ac801d010e06fc0e18bcf0d7e09bc03e8003007e2dfa05bc143016e05f40bf800f072a0ad43298393037e19443278a41030201147c88f8d00f906060018b7f17260c6c5c5417f816e309400782b50ca6050c1c981bf03860e5400186090c22193c7f281c909e2320c662831b143205e445781b102c2193452c417d816e309400782b50ca6050c1c981c3072a194432781b302fa05fc46c810d02c214b459c417f801e194c1c981c3037e193c0e484f1190633140c2831b115d05f60018fe502fd02de00782b50ca6050c1c981c3016e060461240b7801e050c1ca82b50ca60e4c0df80b902fa070c32886110c3606740d88161099a070467d81c5016e168c6378c8b19360c6c2588a348383003c15a86530bb20e4a0cec395056a194c1c981bf017203547c686510c9e255454b82d70bde33ec0e285a318de322c626831b046a24420c0c4f10bb202da0becc250286003c0d9817d056a194c1c981c301aa193c64c85a319f617bc29782d70301061662181a31791060632885db049a266a0bec00f056a194c1c981c3037e0e5432a8413039213c46218c83198a2f2418d81a308a622aa0a1c6090c3a18443278181067e02e40a186bf0366054c0be810d02b619344778185082623220c2c65111b5050e05c86110c3a060419f8185028606cc3278153021a23bc0ad8f6c830b003c7de80ed1fd9050e00786110c3a060419f81bf0ca2186432a81b302863ffc5de858b19f630942d18c6f18622ee464981a30ade235c2098453118d050e612800f036602e415a86110c3a060419f8651028606140ce8c42830b06cc3288185033b13c43d0815302190616065864f193a02dc0c28bc88287310400780b90c2218740c0833f037e3ef40ce800f0c2218740c0833f037e0ad47de80b901da03640d980870ca2194c64c85a319f611bc0a1901302a60434459824f1f95067615a80ed010e13c46418c9d1792018415281a301be3f2a0c2c5ef03460b5c3cf879c83030e54007417f80062e0c61286510c9e06cc5bc81a311b100fe0018b8117063f945c38b7901ee00fc0d180df012e05fc343878f0d5905f632a8452801f003c1cd413b81e604ea05bc0b7193905663278653149503d60248f16801f003c1cc80b902b203d20bac5f905b905660768fee81eb02e40af80ed00ca022c3288653036e066c00d807c801f3094007839a81c3075c104400f999e03d4070800f0566193c2388ff28287310406f8bc681c3) (ReplayFast.packedGroup 6 0x14125f0c5c70cb12f766f58ddd034635c2367c6cf03992e9e5d386f4978717245e14bd98aae2f462dd86f2977b022404682d717792f3e1708300979702542098da6979313644594bc79bce068c6b64717858a1c5a5e1c08f0112114a5ddc1ef177314e42ab4b938a722e3612685a6970f104c2794805811e022c348472b8cde1d1a348c48107fd0c9e06480c717262e7c5dc8393004e031c0a8813901162eec5c587ad100a0b945c3872b06d21c343488b8d02a6349c3198327047a1f2a5e0c50d09e91cae01380c702a2023c0bc88510e5621a25c3c08901162e1c7254bbb86c21eb40aa8b8c97732e4c01380c702a22ee42718bba97732e4c0638027177205425dec5cb05292ee65dc8bbb870620125dcc36117292ed60f788349767032405e82dc97230d6c1cc4b8d81122e445c68ded034a36525c8c08901162e4471d45b58b6a1a125d6c0f5073d2ea63168658974f193424c4ba3890e0ffa5cfc089173b022c0d94b998112022c0d74b958c7a0dea5c9cb93018e009c0a88b8b10212e4e1b088109723377c0d38d86971b06840d18d72971718f4271837a970f36ec0d18e6097070ae40ef822a97030acc5bd493b80a202c2498c93b12620efc4914b7f83ca079c3124b7b83ae08aa20fc45b074a0fc4600841e96f3021c22e901096e301345b3c0eb050e02c25a3c1bb06ea065258fc46f055d2a5e1588285152b07641324a7980ce29e2546c4870fe52a0e29c855a94f301ac2684a55811a0aec06c4a538b861192525c4c70cfd19b63368a8c948707545464a4180ae00ca51ac54b1433190c3124a17818a030c2f74a1385aa1744051829494230fe42e685cf0169024e06b80c5012608aa503c1b9020605424a6c4bf10fb11b4157435f88ce0d7a43dc2b305b921e631f835306f521ae07580b090b70e241778320909b02ac0db4847856a0e4a41ac5370aad209e2db875c903314dc80f47e782520c3a3ebc13106b60c3a3e1c487082d1e9607e8194826b21f442d84eb02691e8624083c68ee316fc32c43e186c20dea1afc3af07f504d609a835f0fad04d609a887d0c4e0f8443585cf0cb2211c30d83c710690f8643e86270f8619642e5887a86bf206409a894d021e21f4503886b07c220d41e0835f0ee2209a1f0c3c70f421d4c0c087a486bf21f41e083e106be1f9a3e1c1351032186c43c83c7078220d209ac87d0c4e0eec09a87c30fae17444268835079e21ac32c88798c9e21e429c877712fb15543478774909b04d43e187d70ba2211e43e8627108e213448ec6510cb1211e0418087123a1dba3e1c819129a043c1dd81350f8620d442d887d0ee23cec24d884708f225f442648279e760dec31e88468f870eec08783cf10d60f8409887e68f4b0204042828103de1f0a1f0c081010a07cc14086dd0de21a3c18286010ab504d64a6882707c20eec43e8627010e020422187330e7616e4334866b14220f34435877710f2193c09a87d70b8a196209ac10f0106020404281a905021e940f981349423253402a8a0707b504d609a87e6940f21f42c9887a87c3209c4a68055077620640438081106a0f641d484430106021c39a87330e823d5479d876f108e2134395885a87af0f5c00f83e0929b253442d49638cde0bfa4a6c87d129a20d43138087010624743b7884d0ca2258c32c49958c420fe23b8c7710e8525f631e84870a221cac264842708460fea4b1c819129a20d40438083123a1dbc426808112c6209c1de84430e6a1d0479d88470a2214aa4b1c5c910f5253621b87a1123b1d4c3b8c77110f52466240843692230ba41be48ff8a1e13ea47cc481078923ce0ff831091d70d6c18948e9879e0f1246cc14b11af191426948c78c8a0cf245bc47f07c522ce23f8436915f16e436d4891879e0fe2405cf6320c12026322814b0679201e12f837c8fff135429547f98a860e023fbc42b07f91fd6322814b09ba13323f9c18f082d1e86041808708ea12043d047cf8a8e151401947a785a22faa3d0c4f910991e7e273852a8f3b09fc3cbc1810e1d1e4e08a81a88f2319ac140478f85ae0e6a3c6c25f08c91e2e0b181b08f13097c190478785ae17f23c2c2e306d91e060ec82668eef021c042877e8ee31dc4313887c8ee317743c087710eee1f5a3c0c087010a171c2df886b10f21dfe29c85aa8ee30214040818104fe0b142ee8087010a1dc23bec64f0cb11dde2e58087010a0b5c3b8c5fd0cb2175432785a910f11dbe23c84f88edb0aec1ba9054801b405c006821e88bf021c22f90108ed3006c10247639e8e036404481b28ec30144057417b97f219d41d4845680ef0fbc0bd80768eb715241c04759807a10141f7817b00e91d566e8856f1b911d3e28d848707f91d360dc810303291d2e27e831c8e8b031406186cd0a9217ba18cc31911351ce615a870305b91cde08482e903291cbe076872d80963c4a395c4870a220ff2373c5c10dcd1c9e0ca8fc302160ff20cec55103391c9677d84611de90ece1d983b10c491c8e1d583d88e431a6c38fc75109e51c760c0827a8e370b9c18647158b86103a0bac2b702e91c4e1c680d88e17070c37447098be217bc383c549081d1c162f180d88e07172432c46fd81f6054237bc3ab07b9046623886cc816f046405b8096866f0cdc19986248dd30b0c78f46e78a86103a371c5bf081d1b7e17183668db3)) (q (ReplayFast.packedGroup 6 0x1a0c1aa850b0f6a1e6c3dd83e507ce073425590110432396a505c2c500d208ec1a586b91d4d1b4e24886248d3f002c0878c3c8ad702fc012801707b602c413b855304de1a7c2b581f4895f3b9c76e85a31d790c7e033816c855712dc09e4277817e009400b80af07b2067c369411d802e008c35c85690416124c17d811c812f09dc04b41c1838201ac73341c185560c7c257800b01c600e403580691d563b4411d81c08da7124c08d431f855612bc005806b00d2019c76b8eab1c5a03cc1ca831f141519b60718bae855712bc00580e3019a02fc03580690042005c0cf81a703423aac6e58e4f015a06541378363055625541438e911d861a340e882a50cd90aae01080cd032a0d8c033806b1c5a01a47558ed1055605fc11d8bd50cfa3ba43698b4714863b0a5d2ccb30cb10aae0358021053e0aac1528ecd168e3ae25b5cc91001529e65b5817e8d13069c3444841817e005c14580ac83ab02140ea84c68d13037c04c44af80ca01ac6b044618c3e0f121f4c0651a5d002e00580651ab20fa40058163194d086e03380651a4100d628680d1019a01ac0338065004a008430d86110ca2074c3508f7909a612dc34e8840801700d4005821b1931002e005806b192900d6202800b07d201ac6558e1680170fa4012801700160f6425083db14f21a2403380650ad2139c26e80351982342201ac06900ce375c7028dff096e12ba005c00b07d2058c03281cf0d1229e4230800b19660fa465380350d5e35da01ac065039e32cc325843d006a383404dcc9b0cb100d606e803700d2381402d8017004608ec14f809b006a37fc1378569041129e60358e190016086e0b183e880231d1c337830680170fa400584a11c25002e032868900d2019c02d8a7908c235647148e9d096e1ae47418e63007608dc07180730cfa1cc44cf8141200e002c008821b07e12e6e271886494f301ac76b44af846e1eea1f4c6890a1a0fa45cd8bdf095e14ac66244af97be143453c84af17492f7e03580650a1a29e40338d631a3e12c45d2c52b10852e6e2868a7900d6019c65e8bdf174a38b476884b1173532f62868a7900d2019c2038eb51c623b4c25b8b9b84761eea1f4cb9b00d60fa476b84071dbd2e6e0358cbd19662e6c6718405080e3bc265ecc9f197a1962662c50d14f2019c0328d23198312dc4214cbd86c2326a65dcbd10ab92e960358ef68d131a242998ca887d301946ac421f8b96196204dc29f03a209dc01a809b07d21a2c81f821e973701ac0328ba51736100c5cb4cb780ca327c1274cb3804a005c315862907b91046208824a993f03440348065004a1a8401fc03f04ad1a263448cb300ca327a65acd65087e341a659c68919660eec0358caa9967000c6548689004a005c0b184e71daa0f746398caf8c521962655c163192932a603c8864863f0c7c7744bdf80d601a475546899932329c344840517be385c03281cf004a005c0118ca91bfe15a41048f1b07b532a60348e05046e1ef2344cca7080a101c0348e051c2e386c6f980e309ce1ae43448dfe994f019468b4ca398e61962650c61f0c26133a64fc1631ab132762cf859d0a820fe264dc0cf017e17ec2cf85cf05b932660358e1897bf009400b862b0c520f745ef4c959dae324e2028ed48d73009400b86b89923019c032810f02cd32366468e3f034a3662646c1a70342362a643c42b070132162568526990717440558456802703440128012990304dc0b34c7f98fe343467f81a31a1531fe63f8d05034a349263fc1a70342340a03bc1f30ab9004e2e485bf08690016009800500ed31f616b839e98e7009400b856507b9258e2e7865884371a3433e821b20210d4e31f835318e51f06033806502dd1d661d18758869701a40328d451ce2090474d431b9026135c4214079869601e418d45b592c620d218dc5b501a2033403580670a4e0c6c29247b785c207c429b88350c6e3eb22dac0d1019a18f4293434b80f23bf4033834b1c6512ce3fd8859042e1ef21a5c06b069612cc77c434b80ce01e403584d110850c6e24384ce80f3138c06880cd00d2149c75b8079019a0344293864b00d601947708d691df208f43db40798c960344066806b00d20194012801709d2138c293831b1dc235a475b8ef9047a1f041ee8ef3007a10141a585b500f10c6e0348067063531ee395906098ef08ec11b8e7898eb173c0ff8995932a0c32639c06900ce0b9c19f47b78f760fac3db4c6f87d60f0475146638c6a198c7b847c18b1e1f0218dceb71dc20c6c7194007800e087a636cf2707f531ae23783fa98cb161c5bd4c61818a030c2f94c5f875210ca62bc4fd1eed31460f08228863303cc18c474f88461d3a624c3d500a60fe2622c1b3036e03f47bb4c438bba1d4a620c5b90dd930f6033806502d130ee034822b0052036261bc5390a762bba61ac6530cb130ce23f8c318c8a1892617c3c1185b14e42aa4c1f86a23dba60ec3bf0aa9306e0d981b1009a02c260cc42b08a9304e3028764981f1914264497d92fa1692606c5390eba302e2dc85a4981317440558294980b014405a4707811e02343834c038a72155c4b1c9630ecd3006044808d0b9e07fc14b4bfd89d20dea5fdc7f1022a1eb25fbce7f1c3e0c6c7364bf383de15725f7cd7d087e38aa5f6c4eb06f52fae04780890b86114a5f4c50517cf193424b4be38c9a) (ReplayFast.packedGroup 6 0x214000806d91021a242e3886d03e60a04370860508860efc40d40018a1215ac34685ab0b8e1a7c03682070bf602140438e77010236d42e3856b0d1a10f475d800101d2352c12086a48003020404280871b6a000405980b1033e011472e8d4b075b0904254406d8d3e14242d5856b0d1a074435180c304ce00740ec85fb0b8e021c04083ad00da1acc6d343ad8b8e15ac21e8083010e03a405a85eb035a0eb2351c5090ad61a340e8869f0b56171c35185fb040e02040438da700da171c359cdb704661a92357c471057a0362351c1d10b8e15ac21e80b301620074022804f009a099c15883ac8bd7391472186a30d490eb60cf8087010202141d686a30f7e1ebc2f586a58f7e07cc3d746a38d4634dc11d8e7a8d4708cc11b8d52875b39bc7018e991cb2350c12083ac8d3f14242b5868d087a020c0428469086a2fe4018801f076e0ebc27f8e49010602040e8826b04ce030c15d82bd01620de46c68d8b1b02185c34cc56f0b1604d22d5c56b0d1a10f42e98087010a222434c87330b7216ac29d858f02691a6644480870102110c34c853310c11a6634c8837077a207234cc4e510c11a3604380810b9e172c43787770ef21a2e3028443077e2072344c8810b961f6233fc375073519de0f982808bdb063c10d456b8ad6171c2e6882a8ad715ac41285c910dd15ae04080850ad617b42e485c311021f6c336c77703e61e443bd45ed8ad60204042882b0fa216fc0f988290bd70a0445787768ad7172c2e8882a8a431a3c2ab450b85de0cea284c7eb0b961f342e387e50b7e1fa43bb87750d1e14e42ab81ef0f65131e159822e895700b400d820a8947075c116444d8c460cfa003c6fd02e100160028006888f11c420cc1c30a490fa6029813687cf0f0c54143e586fa0a1435343a387860f04490434b962a0f0c57a42ab8216315a148c06501d21ba213bc1d90411086e2408416843306f43d242138a9a00ca0fac37d072507562bf8c6a83a3077c25141c79f6e129a0e0c46909fe149209ec5c30a9e10a41c0413b827604f444c81f1113904f60f681ef114904ee446889503e6223a04dc5eb01ae17b204bc25f0525010e309860b0c32187c0f082b30455003602880ac8017019c0e0800d0016086c2038e308017003400580671c39002e0338065001a074c5b581c1001601a40218039080a04f404b843d027638946be864b01361a2453c8e268277025c202813d00ce01940e986af0275025e202813d01c600e4033806503a602fc0348025002e04ec71283db0c96154c2b4809b1c42389c11b81d10d1a19fc8128509012e07d43658d7c8087002c006806700ca071c68081a70086043c0db87a2838f0194006806716fa010c0e98b6b038204ec325809b1a3a1abc032806700d2346c012801707b615a468c82330f79025e0d38096827b019c6598bfe808700340e0813b1966019c03281d3008504ee033821b080a38aa08dc60d0c0e134a079c0d1019e17d42f740b788f2125a021c4e719450036006869f01e6139c5b580b718e6010c5d240f38d3e2e6c0e08843096e32a205bc00d0d3e009400b80b707b20f6c27384dd0382210c42f83eb0b1a216205bc00d004a03443508cb3088e196202dc20507f1010e06780cd11ee003a006c1c1001a02dc032811b1aaa0a7c5b583e901ce002c079805b1abe0e8c0218213027a04ec0e381d5098e067c0d38d4d03a2341c4208d388427019404280831a9a34a41aa876d073504ee351813b1f0d04f636086bd1fee404409dc3e70279047606f844c823701940068b6b0d3e192c64f8ba1013502de03480651a8901b604080871b5d00360e08405001600e4001869f16d602fc034850b043215ac071806d001a3a9c32580b700e6026c148834a816f10140348ea7007203cc06880cd0cfa19fc4cf86730d320aac80382771d6e12b41f283e7087a11242908eb109de1062006c0e3080a142c001805b001a02dc325811d0236026c767411d80061a34345411b880a142c01c800301e619fc34c86af04ed003607180f302fe08ec14f867d2072267c7ee900707d60f9c00640b781c61014285800301e6016c32580b701363b3c0bf823b053e19f481c879b202e267c1f39006816f10142858003017e0a42036c4050a1600e400180f300d2046c05b8dc31b620474325806d0d06026c0bf8db8816f10140798069016e19dc75340b7834e0204071803901e6016c00b80230cda01cc09d86a3204a1a6405b413b81c600e4079813b200e085410983e507ce1aca08dc0f30236038c06880cd00d236c46d4868d0cfa267c1559007190a374a08dc64b01c610142858039000603cc0d384ab0d4a01cc33e867f133e1a64803811b095a124c27646a581360d2a255c64b01c610142858039000603cc02d84ab0cda05fc345c09b1cf919b60d3866c89570204255456b880a142c01c80f300d2016c7328e5b0ad6366c04080dd0cee395c255c1d109561a341f28a4a8cef037401c8025002e008c2b4811d07b6082433b843d04de1a2c352456b800602fc2b582911cad15ae0348e5b0072000c11b81d10d5e15aa255c0dd0d1a19f44cf813c843313ac27384050432142c001806906b612ac04d8ecf1d361ae411b8e7c8a1732cc66b44ab8072000c3dc87b1022a12a461f809b1cbd086627084e7080a00e4079806900b6039450580730cfa))) (q (q (ReplayFast.packedGroup 6 0x171c4ba853912ee25f265ec5090d1915561e18554996f110c1de89ca996716444bc45218a7207cc2904ba788ee2e9a658c2e10c6e13c23f5c7eb0a5e194c36a8b0e99530b8417f47eb98521faa3d1c7a3184d30f60c784170c3e188c35383f9089206ca46fc5010c491fae3f5886f0a5e2ffc47248298a7216442ab88df0eba16e461347eb8fd62ffc2978b628d2b1a5418247eb905232a465887eb196607cc2978bff0a72045461e8a4e8fd704542068cb303e630d442d83890c0e09240e8877f0a161dd41a287ea99672ffc29789aa99632ffc62b45218b4a14843ba4cab8492216a654c6530daa14bc5004ca78bae27ea651c4431826156a64fc3c3012a1cea64dc7750de20c1264cc5d50bf9325602780b49923081c1eb8e8c990b11dc24c4c778b222d4a639c3c1153d315e2978b58987b0b845ec830498670d1c480473b822a110c39a873b0e8219a424d879308ea05cc20b4c298c5230d202dc031003e016a613c53b0bae169260bc095182d308e0f7890c984302542214c1788861cd434785548a1314240c781b2982b07cc04a828097ff189c61a4bdf82760f9a5eac66f060923f60f881f311f92ebe177838906f10ede0f983e680b70edc1d4805a96fb0f641fc4a79809e02ba414c82910de29e45be434186460d045e74ba597a20c125cdc7650ece19bc3268b6b06092df616b80cf05260a5421a804f006202bc06187870be616341054b6b8c06126a581c64d093929e641482d7019e10d41da841706ea1e3a538c7ff0939292e08a88e4948737946fa81a31af1282e2478193082d24860f8883491ff0f0c79c48cd8ca60bbc51a4899875e119c21a486f831e1ed2358c0210d6220a60108c350c5220a2358c65305ae0a4c14a80cf0d6219d4307802f06fa20de19081bb032d20a62118653011e196416b8a130c1a183c1498295082e0c84054819107160364011820a903b0dfc3c745a98c76162a0c6c3a9031915c63ba868f1859063627483c6804300840c680ab0ae2207444c8f77036515c632986590c4e21bc2978b64831b0634414881d1f8616a42b88b19119a29c458181790daa309c32e8c288ae316a40c68249081a15c450788f1153a20dc5a84571831a16a42978249081a27fc5b088ff0b1e15c247fcb570efe1dec3388a8f11c62cec0bc87848b5306344148786831b194c2d4818d0daa2c622d4c6530492063420688ff0daa283c5bb88f116a2045423c85a90ffe126247fc9ff16ca2d842068b3b11c611e408a85a909321a2c47bcb2909ae2afa2d4c7430e7a17747aa85a9115f19742794899805a00bc13680d70ce9207606980d5103922562eb8b3e911f17743bf488d803e082a440c02d1eed21ee244803290df1e1c23586750752320a436c4df0c7b18f426448419ec61b7a41bc1790ede3d643c2482b8c9a1d92414c46b057a2072412cc4309f1207613680310ce9206e19e87f98372040c0cb46958c0612622b8c7e516762d744718abf08f214ec31785ad022a1dd43a086950936126420185708fd71bc418347e98bae2b223f2c5d716b91f6626b89e88fa3122c31247b988f21dbc7ab84968d8f1bc43a842598c0e19620c6c25b05ae033c33a8025003e19fc0c6829905ae0974363820a831b0b5c0678653011e028c06c8659071a183c1bc40cf88d617f2010c0cf0041001e003816e819f1f442118427011e033c055884d031a06ca067c023019e09b20c6c18d03121f9412c82b10fb21ee23f2c26d01b207643edc2d505311f6602982988fab1e147b1905a8fa3063c78784168f9b0fac2b845ad8a76175c2d647bf87823cea010c0210f691eee154858a8f7309b406780328f6b105c306891c8f670f4c3d8c20107f11ebe478811516311e8e34d87748f3713ac2954791857a17f23a5c3d308ad1b2e1aa833885b30f04541401180221272010c2d90d960082374c1df057209b2365c01d003609b406981948043194465780208d8f17f415e858d0be500860108457084e0f7216cc0210846109c328808f0326097432c86cb0d8e00cc314862708ae015c14c82d90b3d1b2e65984568043108c14380a300411b1e12d819101b10086047839b05762d1c0dd802101b1071e07181c68523022414840978b8a025a35ec23d18ed1ae63158c328d5311f447f469981ce1aa20e0c1bd038108861b08bfc81ef03b443d40d18106193c328808718463cc46108085182e32c460a8221185218643088698819b1944329819b005e193c7e180d50cea06ec00740358ca6008c32780cf04da00840668f791f32019c03281d3038a03dc0358255004a1944068867504ae116c65b8069044a0a7c01a82730a5212b40078c5b0d8e0e4a359c2e906411a962e087f8855706f415540438af6010a351c129183d1a2e1b08b8a8b5706f43a5443b857210ea2b5c5cb0b7e1724284856b018a02cc058868d003e10e22b5c5cb0b7e17242848bf9086a1a3400f80b48a1316ac03680b0800300042df85c110de14242b58081010e02142e287db03e60a0434586e08d132fe421a848107520f12036c01d003e099c06b8434800b15bc00240018a12000429788610a5e01b43448081010a171c3ea866d10a91a7e0c784008d1b063c20b862306f91a26346856a80db15ac0438081010a01b22f5c083010a1e122d5c0c3018a099c0188434800314242b580870102) (ReplayFast.packedGroup 6 0x271623782a89387034c0e18f52935b18a42e68c348d1b13a44d645098d1a14242e68c3c931b3a1c25b8e1e8c7b0ea421c420d84ce216a0c6c04d01590086010879f031a27f4436898d17f211ac2b5886d131a10e41da801f00623cc40c6802100b6083459c8b63134e2d5431e859103e62c9c5ad8abd0a1e0fac74949ad82560fb2436c0210f3e008432989ad131a1b542e3886c935b06345b145ed8b9630d20c6c9ad004217b44858439076a06324d6c0210bda26342c9886d89d222ea31ec4db0c7917b6010879f140217b44c68bf908d615ac2f6898d08720ea41da802111c217b44c68439003e016c018820d17f20314058846b16b22bb447289ab012a07cc436498d921600824c1c6430a9a18924bec04d12ef03ac05649758a1e2caa4b6c1d10641232e30f8615119525ae48c86170b1620a40e882bf06ed24661be83790576099a485c62b11f7172461a48e182560f12466c1f311f5232e113858a918b143c59148c18c420c822f6c0210c5610342f68c350b96171c2e488c1140a22a44ed89790a72025446283bf139d23166118ca2918300842f688c511ca18ac61a85c70b922302462c021118a18ac61a85cb0b92171c45d84e71355231601088c503e614e43158c350b92171c20688bb1196025465183bf09ce2b02465c4e715d908c6378868f060a08c42ad48c58c5630d42e485c71176139c5ac48c189ce22ee24083c712320ea444ec05507b51cee320862484630eec08783c480db309c5af40218462008439d405b8b8e016a010c06d0b920082036c89d046201b42068bf908d616442c9856b0a5e2c2461387750d1e14bc457cb0713222ed449c48ab8c52171c61a47878b8e2fe421c846b0f0e016a451c38d06412276118852f161d21b66d5865d1b5915ae2e587868a4311dc281c3c1185e09d65f38764846314bc01085cb00da17245fc80d7087200c400f85c7041a0ea42358f3110da164413a89fd16aa2ba445283c3134e2d6c11881f31cda3a3c2b78e8684eb01b401085c908722fe4235886d0b22172c06b803104ce007c2e3820d075215ac20685030a421d744fc897313aa329c1e183e71d8209d46e3486d96c600842e5806d0b922fe406b84390062099c2e38a0110b62d6457689ab167a293c29c83c303e611e417086330fd520a6114858a8fd73eb4541402197fe14bc5b18bff00411a561a382fe8a07229434a85390a0607cc2ab875d0b721694613865d15ce0f0c746469595ca140c4a88b53157207b42eb83bd1d1d14862dc8694804330a4010852f0ca61964500840d0a42081c4d58b5903e619746344521935614845ac402185ae01b4067802117f11ac602b83dc80431ac40108c088a07266c4bd89a308f20b8431985390a061a6c2ee8751115e16923d1c3c115811e6e1be860f18691a5661389fa80db01b434a873b962e1e6c58546958fd6172c2e48cbd00da1a54467879b11951a5634a87eb00da103439d85390f4607cc414809519460efc553879b154920a62e48ad50f362b4a3d1c5cb13221e6c4c9473b8b8e2c4c3cd8b068d2b1fac2e585c9197a01b42e3856b081a25b44e889e31146278404a853907ae27141df84431b8a1ccc32e8c0a8a0309243bf406d8fd617242e5840d197a01b428088ef0f362382280c5c90a021a5439d8c9f15d21e6c57b473b8b92171c57880950e760ef456246958b9626cc3cd89a68a0328343cd89fc80db1fac2e585c9197a1034280806d0d2a1e8c0f983c30c0a21b43cd882890db14bc47247a38fd6172c2e48cbd0b8e1e8c46e879b11cd1e8e34a850100da1fac2e5840d022a025439d83bd0f4622942c885c710da07b4494486d8b8e2b0c44e8a228f47171c62b469580da14043f585cb0b9232f444c85c70d2a231429c81f31186232445288bb11560f04170863315061d74278847508ee21b446046958a0201b43f585cb0b92171c20681150f4607cc30283c10d2a1644551489f88ee13c234ac5c90b961a544528a1d154222761708c9b184d1a562e48af515da309c3ba852b0de21d0426a86948f4722642068ae515e6229451682e10c6622742c88c370f462bba44ec47508ee21b456b4605822a2e6c541406d8a021fac2e585c9197a1814036859111411ffe581876480db1ffc44e83c30fd6172c2e48cbd0a02181450580130cae01b42c881150b9626ac4bf8c33179e1bd43268a70913b1fac2e585c9197a14043028591131d1ffe3f585cb0b9232f428086050b8e16444d746058b9222642e385cb081a181444e87ff119a227a3ffc3c30b96103408a88a70eba1d942dc864d184e12743ff89a4914f0f0c61648a585de216c1c4863f06ae074419d489d8b92172c4c68c270eea1a3c61789828c0b17242e385cb131622744d68115184e1dd43a089af130a0ef479d849d0936265c26a84750c7914063f585cb0b9232f4206896b0a0218142c888a88c0b10343f585cb0b8e172465e896b0a02181445283c30a72305a452c40d0a0217242c889da8c0b164450245018b8e172c2808605114a229c466cc270eea1a3c5ef48a58786025422187350e661a3c2dc83e703de309c48546058a0217244ec8c270eea1a3c61789c28a0317242e389d71406229461380950ef2181465b406d8c86194c0478baf10b614040368b7f119a00ca4b5c7eb0b9617242e3840d12ea25ac1e18cb30b96)) (q (ReplayFast.packedGroup 6 0x25ec1db8b330a7218c42878b19136a1f9c50781f3134e296c42d8baf071209240b9839b09ea0b1438e8752934f336417087510a0a13d43268173186612624bdc65d16a125ae3188633147522661ae83988eeb3d740364735818a14a2344c4eb07c119760c7837907160e342d2cac500da063c48c8f470046036421185130d3d142e1e08aa28a130f045f943e7877e2fca1dbc47908fa2bf2036c06d0a120edc5ac41b5812206da036c3b700da2d8a099cce705fd01b61f385390a160bbc17482df0c460edc4d5886910ca280452781f304621cd43a8877516ca18cc485889915da1a2459e847d08262cac2d2806d0baa197409984f7078a05cc1dd8a2b03691a261db8b650a160ba4500862307ce26ac16f853903e608c43ba886510d2063c3f98aef07fe146c20686890b4a01b42ea8132913f07cc5d28a82911f3d2c1cf474f8b4a310c27b41338c1e30d417782f705ea1884099803307ea25ac1b985fb07351a261e281b508921a22285c50b076e2d8a285c3e71eca1d3c1db89ab03e60f9c2858b3d0a722cac23e888f149e18e444c488f876e0f9c2858b3d165611f442d8baf049205cc5b28975121613d457687530826223a44cc2e1113d152e32086250427152c109471f86aa0e62285c71f0a150f261e483c48e9f0edc3f38a008e3f2b140c786a712320df40e889a68a17120457743e7876e14245ac83b70e3e1a345b189ab140214e40f9850b0c46183c31082f505de293c5b288fb15a62bb457883e7031e0ffc3ae840d113216e403685a50baa25aa285c3b713561a3450081f316c614e438f8b650e9e2bc45698a4f175e05cc4bd83890a152b4e1708633113f141c33782ff068e25623a7c3b7135607cc5b1853910d2063c3a78baf06fa1a9c48c8aed149e07444d383e705c218cc595889f0eb928ae0488442934f063c1be81e700620de41c68a8d090e146c1ff8ad71e8e10d2285c6070a151d3e0c7837d1232079c0e88379071a1a9c5628f4711f62b5c306874f15dd266e162827a92f723ec5768be7187a0f9a436c5c908ad1fae244854b0e751c7e1db8b0e8ae315c4665450b86aa142a1dbc68b19a20edc45285090ca62d545238b2316ae2c1c23b8ccf15ca3da44fc886d166a104c28784f30ea2336429d8c76876f334434583b68dfb1cac24d46c398ae1bb233dc6c306090ede28486fd1ed22f8c28f83b715d2269c5858b2713fa2ce41e181f30a1e32421dbc8a50dfa3da45f183b70e3e28ac4bd89b7146e28c420983c303e6143c23e867b15051c7e45286fd1ed22f8c1db85390a3e1c7c01085090c66081c4cd82e111fa2b4c23c8c730fd52b4e5698afb082633a24cdc3d712e627544ef8ce519d90ede29c899b16362bfc51e89ef076e18e423b8cd28e3f27fc5b08b0d167614e423c8aeb16522934209871e8f333eb41f346fd914a194c6678b61161a14e437e8b3b08f23da44ff836107320e7c1bf82c513522ca452681f30c72143c66c86dd0ea21e6413d84f30b46199237ec653199e2c345b0818f198e3d1c23a86150c3e188c56283790d4e0df448c838d0492074456b84230d3e11b4238858b0fca332c3ba874106c20dec37e81b099df20ac1f34ced88f20f0c2098a830eba3d54279850d00420f0c20982071d1133a62878e9499cf2f445414ce583e607bc484471f8a1e1c7a639c3c318e533864158a828cf719ec3ae427584ea0f9a5f1c6270a1230d42e9868b10d925b65f1849a876f27bc1db8ada8a170bbc4b6850a8e3f336438f4cdf89e21d745dc4cdb814e06da64fc3c117d123360f888cc90db063c577862306f20e34329886d199e327c34f4cd985c218e434d4cd1844218546684cd385c23eb2668c12b09d210da667c5c90da9332e29c85a695df063c3f983ff13862bba664c1f300ee0a043358766998f063c1ff87f30846270c293444b889606ca2b9c2170ae5331662185a4998300c42484c2d893620ac6164691831e1a423dcc1f31951140620983c3016e1ee43a181730bba14041be4c3d9eaa1d72613c3c3016e2f7e415855c8a13142461e468d85d21f9a284c68d196e14240c78173114a26b41b0868b073e0e6450382b50b260d845b08b3b17be11e43a8874105ba03b40b3816f0dfb043c26a84988a1322944d6868d0a12164c5b08b0d167611e42c783610d160e7c1cc82b5071a0b7407680eb035e043c37e816f09aa12643a185dd184d32f626684cf08da14925efcb3b17be2baa65bc593161932ce31a847717d1329e06285268a13142461e868b031e270c64fc527018a306a3f3c35b0fcd326e2348bf898af3d5427a469585c207b434a4c2796762bac5ae8413184d30f64558b64986f11a421a4c33821e06c2611c3bd1e7514260c785090801278e0ec89e2982f0d544044c0b86aa2f825f3caed15e22cf47808b6297c30e241cc4bdf88f23c025adc01d00620f6250cc6290a8228625a9c3cb07f11d2e2e680a70e952c0e5198347127d2bc659e8479161d270e06389c290db21b4577c4690a4d2b9e505832095af008c0f4826101b12b0e5618b0e958b022c014891895872b0426b8b2a95430ac4538c0eb05b9288e1bc8377011a282a50ec08b011a0dda505c2f505ee00ca501c0d7018a0b724f1c2b104cd27863148be08d1b18a432986590b8e2d942b2868c93b304ac0db49d783da0bfa4e8c34505fd) (q (ReplayFast.packedGroup 6 0x26e604280831b05226e01783da857326e444d41df83be0ae411443af88ce0ebc03e4ded840e0384173834f00a60c3a6f5c04317020fe2419c5c1106537962e582929bbf10ac1ff42c1858208ba6eec115179d375e5f4803302420c3a6a8c62d1aa1374e32785c30da937461c783969b93033c2f183809a0b0e441ce4c6f8916133a4c6c355073921961a7871a90bf14e42dd85dd1b92155a42cc6511751214e02b8d0490870de43078377011a30d42e185d11ea51b162c386c483cf09a413281e7070120ce2a184648b6b07c42da47fb8a921e323f1c355067d1ef60c7878a8d97063c1bc44b380d2019c3654353806a196218dc6210c260cfa011c2e309e1005e413857480171ef400b800b1025005e432806b00d2008c3fd83470fc61a2c4098843002e185c31d87d710b212cc41983eb06361924756401790ca008c345884310be204c0358069004a005c11085910b2620cc1ee8859096631bc4294023868a219403c850d10be01ac0348067004a005c01183530b263db431f87e30416214c19f81f11026188c46b84e9108620cc1ee83c113191dce3af8773106a372666581eb04920a4a6e3c78d04be23023c6c5c50f1937162c48be29b770d44187445d8a1a1172693c5bf1a4d1ece2e887b291231734448429183860a4260cc5c3183133c63298cf097db18fc1ac8bec807b00f403a4db985aa0b3c06c4db7822a41826d8c05507b136be27384369b5b0a6414b82cf04d936ae42d8389050a0e6a3edc09f0fb536a606980d50bdd369e232843b0b151156044808f08a9366e045808f07fd36560a68d8b899e33642664d87829a0cfa6bec145067d03a607480b09af31884309833c9ae711e424d4485890212147bb45e78bc2179c1364d7192ea2cf26b6c51f08e5358e06a8bf9001d35562a38b7c9aa700cc0c58a2285a30a5c14c82d104d935461738a349a97179468e85fc9a831794232427b849a09ea69bc5110f85310602982048b4f093463b8c410b4d34d61e784569a530f3424183c49a4f17842324d0183b234023e8c6410fa13496045808d06f92df62e38b7c910322041324d05811e3412691c1c306f1303e3288be7181d1046127800f0822088a618c2b104d1303e2438c3094df196453781b291b323646074d1d85620adc2324d0b8562099267ec24d06cd0c2e67e85c70c52342c61a865906160b5c7e9839a9a370764135430b836606dc678820f06160e6268cc2e9061d345e0dd8f769a1b09343ea4769805a1da2225cb2108962cc2685ccfd0b8e18a461a86590c320fe4684c035036606dc0458cf101fa083c02a800f1a0b0ea40194d03887215141d483f896fb00740188b7c9a03035c1324cff9272085c584472585ae0a6222ec45d0e4933f62e381430c5202e432c4bc181d62f0267cc2bb04d933d662189788823193c7d1841099e300c401686511eee3ecc06a8ced8d42003a39ac0c10e6933a619d815d0685339e15f822a99cb06b40b84ce1858617ca66cc46d07f5334e2a185c70d4a103c0ec8c3c998f062420b4c91819e2fe2585c64317ce189235ecb0b1a6a1af47354c7783da416a62bc33f020e1892621c9c1049a283261ec40f0bca0992619c4e70a652fa617582ed00652f9e1788be6978331842fe47918f2209a2585cbc116152f9e179803297c70b041154bc1848208cc6a04ba58c8a122c179862496cf19147b94b558156114a593c14b0671236646c84ec96472bec2878afe91ef23dc5864b0b9d2e1af46a8414f829e235a07fc0ff02021892577c2e305c22852325c64b1da92ba64ac821716bd2b9604f81b295af18a4569471387161c4a569c5c50ef92b1604f82d505292a36229817b08423c82515c06d0026270e26a8532934f1e04359497b99760bfa3f9c18f07fd1dd64d881f314111d4e0f981f1120114161d382c68897104c56c4013802601b429984e700d906d6005881e814f1434297401380da194c053862305be183c17482ef0eea112c47d8659036a004c282875313662bdc5a78a5903e60f0c05b87470cde0bfc1a389648ea714e43a984790a1614045f481f30c6625fa285c3c30a151d4e4d08ae3148a07cc1e18133068e253a282c9db141a26ec4fb83c30a7211e43198be88027063c1ff80130a0906d6036899310762c5c56a89e503e614e42828b0508262a9c1df889f1946043c0da4505973e063c3f985150a2620a4447444b814e1dd4307865312f6112c58c8b7700da1d4c5a884790a062b42225c2ef0c1e0b7c31186530cb22c642258b7700da14e44b58b51076e13c4282873d0cce126408781b102e62f04297444b831e112c1ff497b8ba619623a9c5111519029e32e80a68e3b26d40f98a0e8cbb257c036450199c202da106c45b0eb1029e05387750ea619741068b3115ee2d3c23b83c30a1e125c39e8f5509ea05cc38e420d8a721f9c4bd850107862684590820d13ed25ee5718ad913b60edc2878631134e302c51748298f1614ca32ec06d014e063c32e4753814e1dd457e8b1715aa14e438e8173031e2c141db84131e021d443a985dd0efe092442d8a3319b21f9c4f2471d80da197648c837d036206cc00e8b6704eb24541cf420d88ee07cc13a40a780da1dd432e871d0b9214bc4bd852901ae11a4238846d089e114c2e488fb0c0e3d1405383dd0b3600c4106882892f7061c4e1471d96ee) (ReplayFast.packedGroup 6 0xe8e1d18929126924c61d982a8925324c41d183bd12513b7602a86f687470e8c4984011822a0042769c35b06193b461ad8d189d9f06cc02681b090f7040443d4ecd8b8a1b52761c5cb01d13b0607e8196815f01340574cc787660b1a28ac515198d321e2e18c86827b00c4132826b057a04f275bc1f11d6e0c1a75ec5511ced3aee016801b04112d062e2825f052d192e3258ef0912b22545a047718c9e1dc23fdc5e10ff51c162f287049d732fa41884eb797a2156275ac1f118053ac62e882989d5b0ea433a4e9b8c2a188c19e4e998c52258a74bc2d7072d16562a485430b293a5632a83f89d27193c6c28cfa9d230b8c0f98e49049a19dc0d283049d1f11fc6914e8d89ba22ca479c11518f61272092c2ed024a23ca0c1c27903060bfa744c5cf07f13a1e1268e1c9cfb070c2934e7b8b8a097c2074e7788561c52737c0ad01863cf41334b558ba22d52736c1bb035d398e04d85f108d6103a237c2e906210a762e385fc84e30a7413842b1856211ba164cb81033216346f641e183c208aa138c271059139862a183f89cbf0e9c0ea431f80ca0c7a465c2f11196260a136cb7f04d938160728e0488df0a1416e407d88de01f20a8c1bf02a1395e03280ed01b10a86150901094830eac5204e4f818603142f8441f896e107a705c80b20bd382604f81b69acf3bc42028d669b8b292c5874bdd9b022f72662cdfd1c1209c470548c797ce231a5bec64509990f7e23e8cc483c700c40f18b7d07bd16262378dc50b1200c403e4e4b809a04da224c0510c5218ac2244e4380aa04da224c3a9089138d60448d75052d37ce2028ce2821304240ca4de782f23d6a6ecc4eb09c6147a6c8c08f011a1b8a521c1151485363e2e683cf08a935d600c8029041533162098cc509e535262e28706978f2f1c6ec4d3d9b1e38d40d28de699bb31dc66ac18304f532960d28d90991b32346ba4c8f9a7a168c6a44c7989420f72488c08d0116244217cc031005e0be2230c3cf08c22242633c02f091a30e61ff8df307f9288e019819314452e662e88db90846114a5cbc08d011e1b9a3d8c5cf07aa1ec2590c25f012e2bf614b80eb015d1b362a381f9112113261538d1900a6390a24ac345073e1b3417e83450c4e18ac2648afd172e1252264c6cd0c4e2c84264895f1732304e1a38a4e9733257c313895896432e6436682fd068a001408786290c4e18b45cb8e57109206dc0d8839907120e44075817306fe0ad453d80d920be1c343a08e6318ce18a43138b2d0c562acc27683c10a5e144c05b8b20972f043c0a581671cba318a581c14302cd1b36313862d13da257c36649a3868a0e7a366c6270c5a2802340c46b0d99160e21283808a3718a4313859e899328ec1a38944892b189c315862d16062792233c0e5195905fe072823b02fe0a7c3404117921227e40f78972800b135429980048207015c2c183dc800b18b43138a011c9e125426a810f1cc205a4314862b022a045c6098e4b1cbe06dc0d88a070a66040c233884d013e029400284c9074e0f7a264c6290c5a316461c8b97051a082c65281d7095208ec63c400580ce135431486070c5a1834264851b18b230e45cb8cd51f1e0a3410580e3191e0e6c65281d7080e0a743858c79000a337228dc6290c560f5a233c6290c5a081c631410389aa05a40d88a070372040c0db8e4b02e2019c31489a3073623f4303860f0c1a36e414383211eee146c1fe84670991268e0f58657072a268c3b68292934718a447ec8fd134607b44a84e5f9c9e135472f4c13821e1354730835502e111162228c130ab9398e1468206800b08ec0024e4f9386393a730c4d51cc214cc7274e6189aa043c0a181b71cbf14cc313862d1497292c5004e5d8c5a18a4024820b03b2081c32b814301ea0a5272dc40919ad112622483de996314dc6584e578c4e18b472b4d418c16195c6a04e59822a22fa72bc9ed0c4e18ac57e811511a5393e313862b161d2fee4728115161d2e6608786270c5618b45cc8bfb107d392e3078e4a80d7181c306806700d6133a725cd25064d224e08a8892904b190c1a1474f8e9e104c78285ff10491d3e209874e9c930b8c722c24d06d9390e12f8263041115ce31b85729c7f18ac32c4e3d83e20d1c1708c029c77162c62883310c49314615f8c509c730dfc1b34e3384ba0df236bc01d0dad38c602680b486570afc1958c509a470f3c1e3469f88561a7a68fc1bd1a45104610b82e50645017e02e805e80c71954149841080bf017c0318d1e9c5311fc713c6450296133a074c62b1239011602280e89c4b33b41d4800e8feb11fc3fa4e219792136470fc055078d1d2679c84770e9138761c182e506cd37a623e8b8691bf194c46f837c9b0b11c42f74d278a92349a6c0cd811b0a069471c4ddb8bc21d6a6c0c1a71b09118e0d381a11b0108a615f8228800b118c0024d97857a09b26c9c24902e60d941bb8a729b1336240d281a11b2d36266c481a71c7935d66ed8d749adf364c6b74de39bc2068c6f74ddb9be2068c6f14d939bb6068c6f44d859b2606846c24e1b8c761a2270cc95d121a07cc4804e1783da07bc5024e05807638122f7c2c30bdd0cbe117822b065e07821edc02b07b5384e5bf82649c1b06ec1ba87269c0b09040394075819a071201bc03700e9380e08381509137006c44d4df585ca0da26f9c1bd0329)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f473941b5846a34ea033c233171101963b8806c804b380468982371bf1002e012800a806b10147334025836a0d147b587c7110e06d41a287c109aa3da47b5883b00ca019c0b3810f09c2212423b84990e8606042dd8813006a009463e87dd096620041a387ed0c5a04a4381839f0f5220b46d882c507ce0254439828303d6171c4ca44b3836a0d147b58c7d0fba1f0426a8f69107601940338167021e1384424847709321d1c33784b3071220347b787ed03da19027b7c1b5068a3dac63e87dd0f8213547b4883b00ca019c0b3810f09c2212423b84990e86060401a862d02521c6c381839f0f5207ac41682c5103f02541414813902606d41a2881f1ed713ac3e04f6989ce1f020dac1b506c2019c032800b09d605ba7b0c4ef08652dae5b583009bcf02ac7584d338b9e1b5211cc2391a6534f62e58ba8978f098c1be47d78eba1d9c816866b0cde3a42193c47d1bcd0c7e1ad813111d60c7c5c88f6f0fae1374082839f01ea059a18fc7d70c4604c41ad8f6f1ec20f8c18f8bc7064e0e7c397816c978f04c447587d70c460f8c02b82ed0c2e08845e38033079a34f278ec381081e0af4709426d857609b269ec8eb06b634f26bfc0d7072534f602b820918fa167a2f3c5e70b35111604a8444978f0bac3eb440b8a6e102a47ec4e10a61045e47e811693df34f45e348d191aa143c46842fd85fa27ba69ecd3d034e06846bf49ef9e3a27ba7b1c3811b593d661c883989eaf052c0b54f538cd609ea7a4c0951aed202640481151df104762e485fc808301040d1811c9b6b021404080871b693a4e77583c49aa33bcc1f14351811e35441a84e2f8ca21894247848d006535461da8d5097df2fbc7174bfd88e214a22dece93001d15d61f48e4307f1102e2dd85bd0bb6156420582370ae90d661ac863f17f91e3673d846b0f193d0e500864115213d0621d8fa306751abe04686ae9e7b06ec1b981089e3b143c4f44ca199423c720d7c11f035d3666289840081c706fc1cc40dd81c603746cc4f3984be20ca10cc2ab043210da79bc1bd08d23de401786a0801b114c006844e92db045423b83c312d93cce29b8c1c9e5b24c42c54d239a46187c4484f2988fe13741e34f23837a3f0a790c47f09ba0f1c71487f5074e336278fc47f1d1a13747148ef3074e0f1a2a8cbe70066154435c43db80320f6a78ac02f003e04da788c2491a4d328666c8ca09e130e9c7144e9b9d360afc2044f079e6e390a36cc0dd0db13c0623f83c698f731ec3c14eff8c4217da77ec2e31d693bee1e088f2893b127439586409df31cac18247c38a2214ba261c4c30e9a1f0a136c6170c1e1874311826c820b04140a84ef788fa143c25c4ef58b1a2d92779c123025e00ca4fec35313f9319e2138c6680c7194c0314dc98b7e3722684c6531a1128ae2a98a2a8027154c0094ee98c163ba2766c64f1d993bc62e8885895430a1c5504eef8b92113a01bc0dd006d379616b8de49c5313747144eed86aa3412392c5cb0e49376e2df8dda937302044dc4e2188fe38820dcc1b91f412fd67bc80fd019a00d4045802f19da06dc15a8bf498af0bcc62b4c3d8b7e30f2168c5cb05a11eee31d87ba9a9716fc6a5498385e2260a6b3c5c9019d35860298f6a889b13fc79044098c2a1132201c4091ace101c2018d5e88133bdc77784091ac13ba630986210c32331a773c2bf045d3a7e4158f389cc304c47464d978b9638fa4feca0d00d918e631c83eb0a6e085c2ba44118c6e10424c0c98113f931e60ec8d9680f3172c16b80790e492eae0c08282973b089c0f44b8b8c760f82506c5d1186926067ae8a0c913f085c74f4809822a12723f1c3d707ba014422947458aae2f44320473b96ea175c5bb435186a2375c0968f6e8be3103c1c082bd0be11ca602a8c788e131da41f446e38a821cea320c2e3060917de19e833f057e07822fac5650b3115f61ae84bd861a185c1bd4447808a059a1a9c5c318690ca61c482ef101109d62e08e60841f0e0c4c041c19cee187c6ef41758776043c44f40f386b22e2a03cc2070416172c394406b833a1b8a034c471038606cc04581b700d201ac447891508e20b0c0e181b300d201ac045888f1756063c828406b80d6195c0348b9d036601e4079895f0382114a079c735017f13fc229407980d618a4313862b0cae01a45ce82c3038606cc23883d7017e257c0e08bab0e12063c03c876c817f070c16184710e6a13fc0c78709072601e61aa839f152e3272035c069173a0b0c0e181b3036e03f4107808b08e201ac1c9818f06e614a42238745186a19042fb8625097a14ca035c069173a070c0d981b701fa083c045847107120aac0358e7d0e8a196432185f70c4a0ca44478d850b822fb42cf406b836606dc1078f49036606dc07e83891a2e14443458b6480d30b0c0e181b3036e083c238807900d62eac293818f072601a444385f506a501a6034860f06aa2d9a035c1b700d604642fc827480d70b0c0e181b300d2019c238857d017e183c0358529031e1f8c1c940bf836606dc10780791e92221a03cc0bf0a1a1b5403c80f30b8a05d47af839e9d5b14a40c783928e8b11c408c877119c101ae270806a8bef084c3a280470bee03ba5cecb9d0e1539be29b86350a0d25ee171897a983318a43d98c0e926b150c73b85cd1cc230640ec804f051639ba494c4691d59) (ReplayFast.packedGroup 6 0x1efa694c35b10ca307c17381fb02ae3ebc673833e877325341dc4c01873e0e6442382b51f352fa63288e988d9b1f3c5f386b8801711846c783cf0b9a34a422b804f00161b3405680c50cea3cfa51aca3504262c2a091cd8f08c22244091812f0f9d0c461888c0103fe31d4186812d17d13f1e29d802287c7187c1f14eb98bfe126a5a9c08d01120a5a188c1ff0ba20c4475c862116a53ae60ff8c0106223ae431087b28e6f1cdc7e345738a76175c2b94e358b96023471a4fdd82861cbc14c4fd9879e23e25f4c3cb17d13f5e27f81bd201d3dce0f88ca88583131c16085fc9def3e240ef86b2994315046504d938b923dca511c65103091f063188ef683c7075c0f142c985ae0b22241c64f0f8109b61b8826c820b0ccc08243c989060f221d6c37f1b2500ee01d83ac8543039c15041e3803a078a50eca1d14452c862e28b2095cf28745734b1d877a308c05b8b1c9e6302a402a845694530f0451444d39e6224a42694fd5814206da7e8c1b701fa06ca0c4c0c1031139161728e449f9f0ad45384fcb8de21a5271bc1c3108d21ae146886a9adf05bc0a8817101f605ba032c65300c932960c88ca50802188c68f4ca583220ffa53cc5cb14f23792400c2e910023462231cd6f08c6329471b4b8788f22e1a7b8c2a705d23dc27e4cf3d03763f1e3d2830e9f8b030c06080c507263baa7dec38d0d653eee2ff855a9df329e4149451d88fe0ff41ff8ef90a3a04227dcc173012206ca4d3c0d3071a269a7dbc2e310513ece17188089f630d6c1c6888e9f5f058c1cc4f9997063e627d6c0a308a53ea66dc839a820f041c19e4fa5809e014c0db4fa189163652739c3cd1ce536ee17381311b753e7e1c783389f3b034c7cdc0c105b93e6611582b3052539ce2a083d51ce53e5e314864f0a862e927cacb8317c611927c9c3550722051c19c4d958c8a365253cca79052905b6025816c9f2313747474ca18a8a3282733c6531ccd3dd600d80b09ea7231459a41898312306a0f3c1e7070d30e661c80fd07fd053e243851d029d241e4668906994f03046534ef98c56194424086249ce718ac7398b0a9cdf0a4c7ba82949c3f387c21b4d7d81fa066a40dc2ef0712206c5d745518c9e1542361c6c320c135061798d7c9a7b144c2974c7b84f61e5c36f496d828a00ca45dc39101b120a623b81151df21262400c6ad0619152e244854a8eb72b4451388291582298c5638c33117e0b941c18aa711762adc63d89cf10021d6c4c48f53060a1bb4816901b0dbe05cc124824d1a6e2b3c0e08d2712d91d6e3ad8cc1868a31f23adc8bb156e19442e586590c16181c3068c7b139e0b941c186331bba1bb433787950df240b4191901b0dbe08440b982491a6e105c6f28ab30a1a07ac23b8e6f0cca300c56585d50eb62b3a63dc8bb156e194431687031a7a1dc45518989159e093429c8e1d0e1a1a3c2aa48bb85ca18cc0bc847920361c34388869b0cce14dc29c88bb0edd20a64148ac091772b2c6608ace90532b445638829186631ea414ca63156a0d6c4e78345144e0e0c6a088bb02e620a26a0c65114c62ad41ad89cf068a289c172878f043e183428a8393057637946a081eb18062b3a63dcaa714c62ad41ad89cf068a2adc7c889c318f53e465688ac714c62ad41ad89cf068a289c1c1810f036205cc45d878f1a2e1db42558de49f0f11e437e90609e0313647804ab5873e0e6442381c30a5d134655a850f1551132e26884cb07ea0d7a7c2c0ab03651d6e6fc875a9eeb013c1054b7f96fe09aa7b9c2db0bf901966cb862b00c93dc67a586a68d8705e43614f6f8eba16e46654f6b830e36e24e5c1ed03de272a65accb51abd10fe6de8edb087e3b5247ac8f5120522ee5318f53209d1a4645d869091eb07cc47a4f6997ce0cfa7a9cf53139d0be617c89309e5b187c3118f2c9ea707cc4c44f4d837606c27a5c1971d823aec2374e9381d602ca005c00b1d251abe00586ae9c5f002c717435180160d426a8c00b1aa13c7e0058f1e8aa3002c2a84d6180163582779c00b1de501ae005806a9d73002c75c487b801621ea109c00b0425152e005854a9833002c60c4eeb80163d32382c00b0e0929060058a4090a7002c42948c78016231a5ccc00b17312c2e0058b0a9447002c51147cf80161f3a573c00b15cd36e60058db89baf002c6eb4d538016354a607c00b181d1c4e005871297d3002c5f44be780162f9a447c00b111d282e0058a0a94ab002c52a47a780161e9a3b1c00b0ec51c2e005870a9d4f002c7a546ad80161ab206cc00b01b100ce00580329ce7002c775476b8ed615ca733c21f0ee2004a72cc5d11751383650683531455380605980eb0bf937e6151858a92db2a8c5598acb117e18d429b896c9b4f18b43b847278e4e1002689c5d10da933062068dda989309243ea4b898a92369a4cac0d301820b747764887910e2ee2460cbed157d221e7a9876690e70dfc1b44849805a330241dc00b1bbe064c3fb842b0b7e0dd403583870e16027604e8452905b097c4608e7a878b0f5462483c4902702d4602804f04e9046608c83751bbd04662e1842b1cee0e1c2a48118901b1fdc34f861f085639dc70684008a172a9c2858ac6833b002c0ce48019cb22a9a0d7c18b035d1fb62e684568fbb101475344a9807612a23e3c1730f151f062e18ba88f53172471f44b38486)) (q (ReplayFast.packedGroup 6 0x11640da400380062ea2166c22517510a9601b85fb007e2ea20dac061036a341c06f8d2e848f03345d440df81be2f320dac2a5055a353a072c235047a34e2039c0e504760b347e6807283330d6c101403786b600dc0cc81b5006d09165988b1709ae2b3a0fec7dd1a8900de01b81fd06b621e40034037806e2dda0fec1fd06b60a9c4328c0103fa3b4c30e862d12c60912104c4eb157907f61ad824718ea00dc31685690b32167c1eb83dd006200bc10481fd1de2066c173861d1a990b9e1ee83a909d618ec37b8c251bb2148c59c4247806e2b3401b8b77048e0bec01b8d8f06b6163c647839e848f091c2cf85990c763aec1ad862d05ce3d9c48882e9134e1a9c0298faf1ee22d1c109839f11be24f461a42e786b6167c2cc863b056330041ad8c1f05ce37b40ab833e83fb18ec0fe835b0c5a194c7b3891105d204847d78801042618941cf838d091a0c741f2427b88ae2fe2123c1ff048b167c275803716c1080e0cc81b586b62eb2057c35b073d00f614289e2806f02bc1a28037007a0666189804701c33dfc789403d815e0d145d68037815e0d1401e803701c2167a01ec03d193d038e1d98f27126100f601b80af068a00f42cf81ff0ace16743168b651722041418480e3186a3002071c643067e055c299400782de038c003403d92aa167c101856703f607fc2b4859d0a820d1431682fb056616140cc81d105ba0c54173885b017a030406280db06921cdc71787010cf2267c3608b9108ae05ec19a8af917de07342538e40806f02bc1a28037175a30ba01bc037007a06d42cc41f7848a090c11e8e68836b02bc1a280e1861a1c6c153861d1d32300206ec243047a39c201ec0af068a00dc189857d054e1c6c7d7803d12b617ba01ec0af068a00dc189857d061a3ebc13684bd0b1e0d1418686170c5a1884311861d1c760a8c38d8c511e7a15f426a82a712860c5c06e892709a200f206ecd7f0a4200f625981b50db100de44c8c9f097a02bc1a28d430c760dec2c7862d056a04141848157024204b413d8817042600dc2c08a171b520cfc15882dd03ea07dc7178ec0806f0d140828121025a12f440b8213006e031416a80e1041200c43dd4037868a0414090812d097a205c10981eb125a0c2415a8955058a18ec31682b105ba07dc01b80d907223e242c582a3007e24c201bc345020a04b4090810f0c760dec26a856d0c5a0bec06580d508b23c9c1098e2f07420fcc0cb85a903ea084418a83490e0214b4398868307de095437b862508ea1cfc3688247006e037401e8dc084f702bc1a28c9f020a04b40908d430b1e09ec05e80c505aa084c07082090062285c3dd4311981a2ee213dc0af068a350c31d837b193e04140ab8309056a0ac416e81f703fa09ec2bb8581067e0c447fe8fc0862318b431285ef01960354717831d03e909ee64f82b505ba07f40fb80af068a04140908d430c760dec0ab8309021e163c17d8311062a36ac19f839106923f242bd8c650e02267c13d81c50d93129c0e9427b897a18ec1bd84d506a21d7c364883904f621c23afc62d019638bc6b6473f8ebe1cfc5dc849916210c4615a82dd03fa07dc158863b1f120c4430c8df9007d0c461a2863b06f6135431686f7062224c42d48213011e25dc3ee823d0a410c4631680cb1e4e084c1d98310820b0c3c08281669a9b39641eb4d43815e0d1464f88991a5334a443c8d6e9a5316640ff82b505ba03042b38d28991f16642b381ff0ad20d1444c82b505ba03040628c8f1a5319246948fc10da90d361a68cc3847a1f763ee8eaa993f268c0574c8f855e100a36ccc8f1a850d361a6852d0d061b646e584051b85324e2028e2c98eb015402b8312985f15f40b0831287730ee418b49779ad635942d18d4c927b174c4bb845091ef2cb42878b448fff3b5c6498d58895f24dc209894e84f70f043ff8c2e815f02bc25e84af15a22e441ad839f097a23c45998b191dbe11dc26b8631021e330c24c87430e7a16ec0c0902d04f5211e6c28530895f02bc26a84bd17220d6c1cf8ad111e22ccc58c8edf08ee043c0b0849904a21d0c39e85bb030240b4318827b895e2dbc1ad839f058a3a644da884710ca2f840f5827b1539211e4da835b14b63a1c54e82a70fcb159c5d444af878212bc54182df03d63b4a25ec35b073e2fb427584bd01ea3e6a057c0af16c912be29c8c9e815f0d6c0578b8b01361f9447b8ee4815f0d6c31684d5015e219460f82e70c7e05840ab839f04a20cfc5c0857b0b1e189423a8abf161a140c5ab40af91c622641ad80af0b1e18ec3168c75015e0d6c31d862d1f92250c4ad85ef127a04840968161073e094442380c704260c44151858712623cb413683171afe12ba49ec35b127935fe594850f167531d63298f6712220ba4153838d1dba04840968213073e18944aa83e50eda065c46f848d0d5a1b5422885d2862318b42c58e3b0332188c18640af86b602bc7b3891105d20a9c090812d1f5e0e7c1c683e5032e18b4324859903f6158c71740af813616641ad839f180224f463a85cf03fe0c4416a812d015e15841ec8b5b07523d8a4adc0d72055250e0e18d7f1cf924f644c8edf073d148649e895b0a42250a6c7c9811b1e2ddc26a835b0d163db42be8bad1f370d6c6b78b909b1f363c5bb4edf9a320c4c7e4895517b9363e1ad8edf09d62d825efc3c117be) (ReplayFast.packedGroup 6 0xb0c529478b973e3f1455a830d0f1606f4440838a902f00c4446480d958a1c4a131c2631aa5201e0de852e8673306c19c8f7690032f0c3fc426384c62b9a3c4c64f0ba22fac32c860f0c161e223fcc5d10856288c306860b07fa0ffc64381bd1f5a1c12164cbbd0ee215ac307860b0bca1e243c782c90a5d1e362f0859a84b7096c06c4119885639ec416861f02311e2612f87890f1a284c389443385d2097c4038433114600bc0cb47d78fae2ee23f4c50f07bd1f961e1849a8fbb07bc14047db8b7e034c15d838a8fa30efc4bd47bb82de0e7a3c0c1f3012a368a3b9c2350745136632784d8802f14dc00b454f868e3dca2a6c02f1f4104fe2a6813e85cf153c17347598c9e3c720cec0bd1f51062e16b8a78823320ec08c880c812f171404b8b410fb6022405287590e261e34310819d0316201a186cb9f1a7a0c32219ce7b0f1a10ca3b5c5d510bd1d7e3158ad28eb3097c41683771b8e11ac7b5474f9a4e166a0f2cc051c6202cc47c81e480ef2f4403b473f9bf638c46d047378116023c20045879c52161c5b347358296389c46b84e11e5512063148651100a12043d089831ce51cc6322814d091632f2383c14d0bed13665cb82751f2e1362262c4dd09891c0623f84dd1aa11bf623b80228def187c30c8efe84d7216c5d78b8304d51b361aa8e968d4f11fc1e68d9509b30f541e686cc898b11fc3fa8e2919b20f341e3444786aa04ac0d881b70372111a19ccf75188905be0a586a709c226fc0b7426b8ff20ce20f2c52f0a66136439a413f85e22e7206bc6431f4607441358269027e2dfc0f280d7119620942628f2c8db30c2c2ce451d8c8a11fc2618eff0a391b4e6198b648da3149c23885fc8d6711fc26e8645029632f2356c38919f11a9e2708f568d0705c4276814b02cd0a965ad82a48c9717043278cae8be3045437e8ddc8bdf2eac37945ab83da2f2a2bec42b190e39ec2f8847101aa1c9a2bdc42b190e393c00645778c8a1894267832d001d152e0598c611c0108562df82148a5b2b5404a8992875717341d54523965a2d145b68de915e514861de874883d31f3c0f48e2e856317141584519849a142a28ac4dd116d11be44b8937012a2402026c04d08dd0ebe5798b4508262db203ec3af00f9142e7b78bb880fb01f41c344c985d20df44518f4a825304a41ad88eb073e06dc25ec04f10d512960bc874e802f18dc10b80171769119620686e688bb14e43b9876a80173f64005442d9332025456c4429961e0f0c57643ab87560fe220fcc39086a30dc06a87a5082d0c4e189850a854b0bac06b82a48407080c57c432f865e2db21fdc99315aa025446743ef9b12378c6bb43e58ab62a0c29b8b72877300cc43d80fb09990136590804d16810eae1d586d2876b2f04056438b8e0a11921aec35d1b2101ae019843100d50d7630f8d9a8613170c184435186fa228c76040359a5e00d4732434d959e2a8c2098ab6861b145406c42ed86be0c3401882ec865f2a4c12689ae827b153c09e82e685db153c176431795fa0a4a189c313062e2c4a18ec6210c460a8c1dc82c6862f0ef41e08af286270efc1e08ad4830b193c0c2430d87f631ac1af80d703cd0c263278e3e85db16fc61e838085d7099406f42e788521c52101c3c31631000e1ad8002815f171c1fc4003840602bc4af8002815f02e4057427b8ca21954327800f1c4a09ea158c70705610b360bd8bdc8593070c1c940af80061a2c057417b98fe08f423140af96ca05ec05742bf8a32145c753420d841a31fa158c64f0a920a9a123c70b0bf9068e6468c7f080a36246bb824703463782153c7d10a9600ca152cc5f0be1091e6f784051be108ce68782331a2100de15f832e8007000c1ad8037175a0c4a001c129000500de0018129006d000e18f8002842b17845c4420d93de08dc23141ff9c56324c69041fb9f062e041cb4199856a0b72090c7e91599000e0cc800280bf349c419859a80070d6c001805f02423b4c47582a705da0bac09685bf18fa0e7c2fc8d0b048d04861ad85bf006e31f41cf839900a604842fc8247011a076454b82771bae3ec421686a480bf000c02f859f0c9e17045d4405f80be21941ad82a700063b3460041b5846a351a06fce6308c9017e001805f0c9e1f9202fc1fb05d2000c32785a10c5a0bec2cf859906ba15b42a4863b1a3213241bd862500a603fc76e86b31f7a0df442d84d51c0616ac0cb838b1f12203425e81b509de237c24680b503fe0e144e282dd01b6017c49380df196a2a7a06fc0df047a3b8422e864b0eb23b5a06fc0df1d523abc1068eb281bf117406f87591d55037e7518e23083e3a9202fcdb50ffe07f41a68cb51a0e34bc6b482a50746017c22e82a50562085406f42b1945228b2152ce2b1ab6107c6ae424788ca0e1c047819c83ff0d741cf41fb86b60e7c1ad80030c9e2a5c0ff82470b3e167437381fb06a2001a123c35b11322e2c69441ff952e0d6c001864f048e167c2ce86e703f607fc1a88c00848f2a5c1ad80030c9e18b444c8649006e34a418485490b1e189415881b58a9217146a486ad076a103a082c4a504520e6a02ac05507b901ce14f8072806f0d6c082839880070d6c101835b073e0d6c001830d0c3a00dc0bdc5fb1751000e1ad839f006e17ec123803705ae0b4c3c082c912aa17e42fd82a5059a000c42c89b902f6))) (q (q (ReplayFast.packedGroup 6 0x2c40d940e58d16333c6e9882519f63c4c44a88c504e503761a2863f0086164c7b680b70d1608845f081c707ae0e641cf83911d4e3a4c06e816102b6024c19f8f3d0275037605b89510c7e0d1446e81b51a8206541068f1501ba0b1c69c80e503fa0da20e3c3450086164c05b863f04423db45f0868b0c4e0e641cf839105b63a9c46e81c70ca21ce20e3c0b712a237647e181c70fa6058404989ef046a118a0e3c0b712a20d1411e81b599ce0cd400e802d1901010e1a28f6d09aa18fc31381c71eb21a2c1108be11fb61c7c2cc823914060e3c157852705ba395c07582430086194448e81b70aca043c4ab81b503c303940fe8abe836b078423a81b4854b0ef40f6849c836b27fc586849916ba2a3c5b0873d0c5e3f1a021c59912ae06d46738043048a2d6c74a41b59afe06d2121c5cd14dd08e631385c11ba609d42a1891d054907a611c8235048634b20e3c3451eda18fc31385990d1608844ca8be11346280c2938399071e0b7472b80eb084a194417581c70dee059c11f8f150aea173421a8726838f0d14345863f04423db45f089951346280c1cc86270b320e3c72b82dd01d610941758fa30666055c0a2833503d2071c02c42eb8a860baa212c527055e18fc31383451f8612cc37b8167084a3c544ab86750f4636c41fc8655048a06d406e84d11a7208d40fe47a38b9a114a259c157066a255c10688d103690bae2e0827514462d6c17544258c4e18fc37b864f0b82037c12284091c250da64e58984847b3d4c0dac23d096606d2122c245045504ee09d89ef11b9091642481e0838f0eec4ff8b0d157e2d745948a8f16c214ec171889883730f2c1e98be682db2d5c05bc003016d04ae2098dce816f02dc2a9812b0116006401380890f961fc46ba81f102da2e7c3d689ef186604da0b6c0b710d204ae09580b702da0d1463e8a0e825702dc0b6897902560d1448681ef139e30cc4f287bb17be27b20b7cb9b0ab905b609580b7068a05b463e8c33073e259c58c81f115a205bc5ef8b3282db04ac05b83450ea605b42a9820718160c540cf839f07323d6461982c506fe0da429782db111e1c2c289846d08d2311419c8eef02861724416886b0446196412c859b005e162c7bb8335038d05b63dd8c0b0372109432182150ea6302c619816d048a1e8a0b6cbb90ece05b440d87d7111a29ca3ebc5390e8a1f5c450481b91a6140c46747a3953623bc5988fb7162d10962a9859a864f2a6c4778b31169e079e171832683731d4c6058a9d12ce26d44788c331632045432086f30b762fcc1e08ad082db19c4337866b117e26245678e9114c504ae05b8a01127a02dc1a2816d1fb63d6463e8c0b05a60b6c753812b0ea60b144d58b0f12b22a444438b630b7e1c140f3840d085e109459e8af108522bb45f98c270eba2e6c26a8f55021e13cc7ab897482573f6c16d8c0b18fa04ac4ec81b903621724242893b11c105b649e80b7068a31f460589ab11ca25643a98a9102da2c3c08a86410de616ec3d18bf282db154c0b689ab11ca2a443eb8b630aa6206a4a1c8ef022a2c5a483cb15022a23b240dc9070b351216781848484d70e241358643103524f605b8b649223045449f48a19326045445049078c86085205bcbed016d22f62fd839e910307c40f78968816f000c05b8cc101e60d644ab8b0d165227fc55f879783e22f7a077c0a301dd1bf61f587bf08161d0a331c9e917be277a223c47f13063c7a1f7c907119a07bc4b840b78c7e189c7b684d50d1608840018fdb1816111c1f785910bf6247433188810a6e20d4317875d0eca193405b8aa913921bf452f40b787822f7c05b8b1a8cc729b45848afb13be2a9457f82e30a6e2c8c33143ef8d160fba3b9c8bd1552272452f8fb715490fbe00183ee888f000c2a9811687df111c586423f8c7e189c016822b18ad08f62598d3a83ef08fc0fb42399caa08f469541f783ee08e4698423f847e08d41218d3e82770f5c09d83ef0ee6118a331c47d0cc50da650789b5153a07cc17188eb0c82043c0db81b1012205cc141879706d123ae37986ed030240b41418fb920bd237e1798d8691af16fc06c8705019e079a272c4e51ed9232e67787e4916f15242f4858b08da14ba3ebc1f30fad226626b8cb28a0711dc26b8502911b2f7c53d444793522ca44ff8447157d220655d89fb164a2694223c1f317bd0f262e480d91ace0032131c42503cd06e660580e9088e04ac0d889d9104a0f240a1816703720e24131806c844f0bc41138b66842b376c1518214861b3114537860d061921e63218be719d20cf4113896c8dd3050c22b458781b236e46e8416d82961374714859b0b0e0fd41788be70e023bcc0b6433b99f21ba419d41c798222e1461581c717e1115600c802b07ba1152438c0d301aa17ca0a3c14702cd21ae1ee805519b51c562e1845307021c5405086ae8f1702ac2e88e591a12115a2c1c5830f1520ee0db81b3023e345a41ccfbf073120b62e48f4484b3184412c4825824e336a3fbc42b0fe5160e2e18f451b221fdc1c68583018a028416d80ef111e057c0db4583871a36442e187130e0a160a3fbc7710c1e0e6c1bc82db030e170c7a28d910e0a160c77540bf815606cc2e880be857702ac2e88f4503663f444268f0f173e1e243fb81bd05763ddc5cc839a8fef1fdc2958d171f5d0aee0e183930576) (ReplayFast.packedGroup 6 0x3dc00a83450b1e173c0898c9d175a163c09d8f150d0504ee10085410c5200cc05c8ba482273c1c2b4858f0b9e3f74341405b82260162004c059020e0d1400a80f70226089c0a58329022615043d98009079604ec0198c1900b6231a004c329022615043d9858f0b9e3274004848907ea3c5463387351e261a0a004c5cf0a82052c3d9862917ce231c5b382a70b0200241468456827715043d9856d0c8a12b43148315079606e40198c19118e0ac4153833b09160e442698f8104ae284c03a81d30b0e129c22c83f70d56095438c83a507e1044e345859c81b72d6c07c405980b203dc2c78b6480b3167402c80f7002a0d142e780db0732044c5d680b90da9044e00f80310b9e0c5c76686ac81b70d1400a80f70b9e01642a283cb07f20e7c07f828d0842114202cc59d058e041c00a834501ee18fc5f0805901b60074100813b1e0e044a09dc5cf1f3209d46d6814303c2255a089c34517c2006c2e7801d04023e647c9819500a2012c1a28957059a238a06dcbe707b2036a02cc3450c7e3db45f0801501ee02a402c81371f5e00b46738d408153173c00e820107a602a408940598c7e0d1400a8be700b2036e07c8033028a3504673833c80b3036c28f85cf068a15a47ee8059039e09cc17e822280b315842b4863f0c520eac02c838f047d044e13a8dac822319145f387070065041e1ac8b6481ff0e641cf83911b7103e62e7854703f20fe207bc16d068a31f400a40db8ca2344a049c64511bd01ee56584d7162901660838624806b0fac2904015822618a400a8345062a044401a819f0a660e7c1cc8f5917c213541c7852f00f60c2c2738a0305ba03dc29480eb0ca224740db81b3048601a42e0810f024e13f47d180591432260c198820512ce07a40e586c10cf20d244da8b1915a22a741528af880f7144428b8c4501d6036202cc87d0e7601ea01ac015068a1eec01a4043866e059a01ac0150226044404983450b1a30cc07f8fdb0276280c4ca8be1062a14cc29784d50a5203dc02c87091e2a055c13a82a9083e2b4474d803503fe259c16e80db039a0ae436080f91fee19e40a08349136a2c6402188f081ef03dc72b815b1f3d01662c689950a5205ec5f081670e9a01647be82a901af2b440d188f080b319445f085410c8618a402c827501ae0e6409f83331c5d04ee2c6834517c23c1c397817109aa0eec4b38a0f136a2c6454e88f103da3eca07fc345002a044c049858d186604442e68fdb01fe32744aa87ec81ff163450185cd132a150431483cb07a60aa407f8f17027503fe3218e4312fa350407f841d08a504ee321817102ce21e419a86591762162a049c015068a1eec0a78345002a044c2e38fdb028e0b4c619813b1f263a9c0888be101261c247838f151a7a0e641fc8275058e0dfc2fc831b0f0e054c0ab84730806143455988bf139e298c0f38ab68127053c00a811303fa3f6c0a382d3186604ec7c98111012506364a28937129e1fa44b2413b8b8e37ac0f1822a812714bc43e8533068a171c7ed8c3301662f84753846908e2144c0498fc30275024e078815b0e5a024c18d83f882770b4c2e3862902763554115803f0cb104ee35283450ad22dec09d82cd117e23246618cb48277240444b896112ca04ec257875508c5051e089814f0b8e00541a2852f03ae1f4c0fe800d036a063423481471d4d07f61a2814f0182031444741d78a5e171c314886d08a60f2c23486a10e0506d6682898d071e0f220bdce93073d053e088859c8277225c04a8936822700541a287bb0226190c05b8345022228144d7895d03da2f84549859f042a2db4197839f07320b141bf8c7a8227166c088cbed002903a64fb88a912f2276c4e0898118861292072cacb165e2c546118af480f72b444da8b3316ea2a745bb83eb01c9010e0f68828802b00540218ac080b70e443984015808602dc5ac862916ca171c4d58a01068a0c2c47280150c8a04445af80e90ca2256402d81ed161e05ec0a58329022a1bdc5488f43174a1bcc37a85750bba193403d849916c617fc2eb8b8c8223010c05b858d16b103a60218b3d016e2d6418588e5135628041a2895904d607b42628b0f02f604543c1872b1e8500560218b65016e2d6418588e5135628041a28b2b0b1a00544ac81ed01d22c3c561882905c62f8454840e98b8e03a200ac04316562cf423e8d7116ca02dc5ac830b0c62239450089ab10ce218c1a28b5f07d6256413581ed15220b8c0bc84f50ea21d5c37886930d3619c47a184bb0a7a14fc82f81110226005418c405b890e19142e386290ca204ec61a851d0986016c37b83c5181d01ee3228651090e052c2fb82f10dee0ca417687591f2a053c218842f164e3a9c607838f11ae01ec341417b8b8e13540a5858d194215342ba816a827719443d084810d4d03961268ec481bb075c7ca4043808616442c7816c8087010c06e8593040d037602182070ad2159c2b189950ed23df41a28f6d0c7e2f84110868b09aa189c06e8f83071e2a5406f80e5073e280c16e80eb08ae10d401f813b123a06dc2488d6082773df4163876903d606541f4895702f61dcc6618cb511850396024815b1ed103761a2839880873db431f8627016e010c2c980dd0d1608847ed871f05b60b4c2fd85f9123a3764072813b036a071e0a18161036d06d611e89508277339c122801d19e2)) (q (ReplayFast.packedGroup 6 0x2cbc3b4855083d325840048c0b153207b431487d502f2288c5a541e783f226c40f381e914122dcc1aa8c0b153200241cb8961058a04ea0fcc1e70d9a2dd20fbc1ed12c107a61a7839903cf2dd40f38b7318162a6400485c903d226c412681f71b2617f41ca8c8919161ce20fbcc6119c211ac00641e9872221fc1c7837f11da302c54c8009142637942b580d903d61c2c23581e9209e07820f4c17302f210045a541e796e6302c54c8009049200f45048b7503ce0dfc7d186df0e1a1c3c2b586f10bba17548308ccb021e241c0058b6883cf2dd41aa85c918163a5c6188790807b0d3c43281d9007a33e41ce41e3835202543c789b0839f073c0f0c0031411073e314818516e626b454c82e301be1c34378808b92c207b417f86950012022a06fc2e3049a39241b3817306fe073a03cc7251f4a01e205bc64f0b86120c0898f4514122da405b80ab0f1206cc15d8a9902e600244b081f1209e1f541bf824907361e3c68e80de816f120c327811316d21dd408780b7027a0c2458a8185159601541e0820718b102de2418a090c9e044c5b4877506122c5460580b714ae2d2c1708479060a1bd432689c30931075e5048399068a0e6c16281b7109a02444d881d70c9e044c5b4877505061b743788ca920b6022c6058a9883af26c45b981d3153209343ce8e4883a726b45158b68839f0e6c1cc81b1021e06cc0488345058a073c16b8961136207b40eb41cf87360e640d8815f021e06cc07580911d9e0d1416281cf136202c40e98b6903e6075e2f7830683a726b40898a99038a1afc1b2824a839f06cc05585970c523a645f48ad3001e326c29741cd8c520fe432a8624839715a41eb41c99162045451941b9822a05ba0dac34713d901a6385808900d1068e277851e832b22844bc417f82fe38620c6cfa5040905fe0be8e170ea625e20bec95d1c2e26ba0bdcc4f170a311c0bf8dfe82e3007c05c816d8ca6050c78980c51f1609ea0b3c00914420d1c493415b908241820a7cad101372afc04d84eb171616620a2c47d0a1e1c82090c35717c1026e4608121144a026c5308361000627342c78ac9029e0f84309892d028e1bec3778ca9179e31dc0f5810f130e05c42e7814482430484512409b944a026c090c003139a0d1c496409b81360b147a8409b8242289400189cd0136261c1b0858f159224b40f682171cf2131c735414f89d62afa090c68b06c22afc275839f01ea001a04dca2506c2163c564812115ae026c76584c7113e24b2090c5d51e7204820a0c1410006271a0a3c383082105065598ab10282164c5554141828207c449241418282053c52e8147155a054e29b8bd920b5053e0a38aad0a6e053c55785d7124a07c42ab850b0eba09242db857310b6287a0a7cab3156216fc5ff41479566386c55441459fba3a220a0c92500120d1c50f413b83da3372083c009144e24bc1a389ce8203193c4f040ff840207e401940f9841e25fa07bc1f70d79035e03682688197220447a40bf8616000c103408b817e022c1858a5a817f02fc2e880ab036614bc0de8c450f122a3205fc0cb017e14ba065c6510226022e5288a5b0b923c344168a4f0a6614bc0458d4b0b05022e4bf80d71466032c31689bb149e14cc0458a591456286c55a824d068a1f1c3ea40d79866293a065c08b030a38345278a5b14b2286c38185330a5e1724126865109aa2914546850101220eec140844f0db610342dc877e8177170c2be857a816f10ac3fb869f194a187c38a40a9822a05e432086c70edd022e0f7891680b70be4154403f88fe0f1c1dd8e8f11662d644ac810f1cc228040f8855d0ece19bc2a783070012293a01ac57f163d00ae23880ba8013000c00480a9005616342c7888a8057002404580cb0192031c05e808f068a30ec01a814b0d161eec5938409008200ac1ff8418806b00240548b9701162ebc0448019011a00a401a8bbd0b2608145cf8bc3106220443f888850f961eb43f08095049a07b46cf4035801202a45cb803517da2e7c619805a806b2d9400480a9017a023c04480191eda0d6426a8f13007e173c5a9856908a22fa401a40a9801202dc43b863f0d12215a02dc027003204dc06580c90be6022404587f1107e1cec52187ac8083031c40286b2805700ac0138019005231b446c403f817a032c06480c71876006401487c505ba08140fb401592c2259429d818c8013000c00a80f70b9e0024314891d068a0e641c8839f05aa0b3c60583150082067c186865915a6016c0a1828d043a340c51c81cb007e071436083351fee1b22020c345002a002407b83990722173c314891d18163f0c08380a90a82190c1cf82d501fe31f46198bed04de04ec07c8c9d040203d41468285028201040a2833500660fcc2c5884702ae035a020c5410c52059c78a857502022c2c03a821d04a601040e441418bd220ca09dc6430b9e15a45ad872f0ec23c1c6d68167066a22da054c39f05aa302c0548e991e2602e2083cc7d17da167207bc009068a005463e8bed016e2dba004c0f70012041c77a40098012041c36c80f6820f03cc0838345002a31f45b241138c5205f2083c345002a03dc31480090b1e164c7b684d517d23d64668805b006b2c345758d7f16ba2ca455f862f0069016e2e880ab14dd016663e8598801300541a28c7d002a03dc083800901b6016c0048059020e) (q (ReplayFast.packedGroup 6 0x28c123416b8232172432884ff0846079c32c860f05ae347c1bc837d14aa028c0b541e78232109c21184ff011e1724016801b05ee287468f837d14aa1e9c05182990ca2278477884aa82331cdc08c86510b923c2c1fe411982323bc4010416b8b920a5414c886d04ba214a09ec2950366097409e415983863ab20a8c3550f75036e08a88dc808f2e54789801b008e05440b5405980b22c1c65b8b0e80b3154c58780590b222c3202ccb0f01b6079c4c8835700b103de5c180f681b724e4518800313be0d1c17081fd1612036c2da8b0681b707dc5188939068e28c40fe8cff03ce264458781f906c23a74116829b098e056406d41fd961a164458741f9927228c467f84a3161e0d8474e834703ef000c4ef41e7961a2c3c0f3893904de000c4ef81f714620024090859114da2c2463b8bd1115d07de0f38b071272000c4ef81ef0d2a1bcc2dd8591106a2c220f3c593161d079648281ef12dd078e4808965123e05fc686890c83c3173c14b4199873e06641cc41d79402304c4ac41d38a662d920e7c02f004e00b46eb417588e2338209ec37519f103fe34c82a10dc903f627786748137164c04d40fb99aa416a072c2e303e62ee4126888718061d741628345205a38e41cb40cf9bce31e4604407d8b9e01f406785690516115a067c61d0c32184430d85cf039a3f7405c407d8c321ecc03e85cf019e0a5c50881590e5e02e2067c5cf0ad2115c054c143017101f603e8569190501f603e86290156173c4268f8501fa20943e783f91a12196203ec08f16a901ee26a8e6680eb01ec5ba856b16be01d454c80fb00fa0dd41248b750152178c5b9847100f6172c16b80cf0baa03940018a090ca638fc2988d99162a241c26a8b4b0f061d0c2ee885f1e0a2da40898af480fb2dd405485e316e603142ea807b00ea2a640018a0901ca01f452b85cb05ae0b843298de51df207ac4858907060a1bcc42f811316d102a643f807b00ea2a645ba80fb0baa000c504807d14ae18cc1bf85cb05ae194c3898ce104be1aec50981eb18fa0d1465486ed0dea1e5432686650a1a2d7c2988e3f015103ee03d878f16e901ae0c9806a80eb078403d859b0b9e18a403a891d169501d603e8a5716ea039403d859b12c20d1c1c188ed0b9e18a40bc904f03d61964392814300e903962cd830b16e901ee03d8b5e81bf2f240ba8f0080f701ec2cd40b78ab6022e3268eb880f718a406f8c3501ca2dcc2a180df00f62d2c4af8b2f08fa022c476807d14ae000c50489b1153205e405b8af51026025407d879f0a1a13d407f875081f72d2c4768a9902f211f45048b15120e1e4c6bb86b70d6a35f42ba87411eaa03ec3c184f5096235ea05bc08b01ca2dcc4af8b2f00fa295c0018a09016e07e2072c07b169601f452b80031412022c47689b101ca2a640bc8e4501fe1c32072c9b1011623b403d8b4b0006282403e8a570ca6044c57a80950826258434a86f30bb2110206fc5c716e902de1a3896080f730cc4d887c3165e01f452b800314120b8404588ed162a01ec0fb8828811707845af89b110fe0bec07281cf16d2022c37986ed030240b406f80b70b8606dc0d88f45012202840b9867703ae09247a6838b081e1a0452940df96be26c45b981d301be2a62045c07d14ae0b8404540e596be14cc09e81e3165e079458a8b6915ea01f452b89b109aa23fc3a3866f01c9078e17d813d16d21dd44d88b5f03c607f437985bb07ca2bd44d8813d16d20bec3ba8b5f03c6079458a81fd03ce1dc45ba41fd80fa039452b41e78de61bd42dd864d0ab617fc3f28005092d07966198b5e83c70eec780834a827b26c409e8b5f0c962dcc4d8870d01be2a6432989e116e904f603e8a5701ff1bc4072c69512c102a627080e480fb302c54c807d0d4628241aa800910fe1c7c7ac839f06fe0e3c1628b7505ae223c16d89b112c207b409d904f16e605cc2df870504c6306a03ecb7518162a64476807d15ea000c50482e301fe04f4376902d0dea177c0548179169605cc3268b5f1a6e30cc07240ff981623b40018a0900fa03fc004810f120e0d545af81e51b5e12146c0413d81fe26c46058a9900062824171800913ae258207fcb7501770b5c7ed40a990e6078a03ec1e70906302c54c88ed01762d2c0bc8a0901522da40f3800901fe1f5412482e700f902ee09e81e710fe1fe405d860b144504f66058a9914120b8c0548b6903ce23b4004813d0eea416c376902d00fa092421d87d506ce05cc0bc837f1696377c30a8623177d01f60f385c318162a64004807d16963af40e08e77085605cc3a686210c260e1c827837f17c60d0a03ecc0b1532002482d86ed1eaa079c2e188ed02f2413c03e840f081a198427b407d8012302c54c88ed02f2413c1bf905b0dda3d5433782e303ce170c29a862106aa305c6bc8b2f00fa1d3423e8e4d09ea12d428340ff83e22582054c1e70c9e23b46058a99001221fc31485430006282405481f9165e2e940fe8275126a07ac07f8b4b05ce05e462441fd801221fc1dd83cf07962c544838c191f0e2d2a0fcc8ed03f20eec1e78b1500f623ca0fcc8ed04ea24d40f58b4b20b605e423e86ed0faa3d540f4c24908ca13e2054c1e711da25840048c0b153226c45048c770dda3d540f6813d0a86170c43f81e904921b9c73b840d169605e405484f9162a11d423e83c51122) (ReplayFast.packedGroup 6 0x94408c811083b7076c0ec88371e69098e10b8eae80ef01dc3dc400786c2001a130c5550bfe1f9211fc3d707ba014475841e583e207b44c540b783e20f0c18186f30dea16ec05b41d583aa07944f541d583e208fa080c1d50ad503b626b8c84808f085c0804007972a3db47a78007073e03b402342478e9e167a122c6ed1eaa148a11fc1ed132d08f60068b768467418400f4025804a08cc120823b1bed08e611c8361172a0dec51b863b149208f4526806500b22f7c510423d803e08e429b88350e8a1d743b3810f0cde18bc82d8023068a11d45ca8437146e11dc02c4239944213a4271805917be28da11ac009147500a61708340803300a400c8204845f14dc2a781f117b108ae004835704a1089e08a808b83e20c1c75b808b0de908860d881b70286339458184e3140d08061008956841f0bec08340c981921f6a0e7c35b039d08361aa8328831b1824066865519e206341468a6f03761944165820b0322193c6b1419d8182067205ec0bd1f8908067ae896683ff24bc0ff84eb124d07fe0018903125e3db448782e10c660d843458b8b028224ac496859303f2249c63e80cb103211dc619892282cf053c006816683fb003456041f9958e2ae42758533157103de16b87251bca050c07b41f795d2293a0f3c1d70b261634527895900ea072431b82e1042e1e3c1bf83230dfe176c56b857316c5075e50080f393fe24244e481fd13f618bc34589e90b2627e40eb80f3044227543088cce83af01641e089e90fb21bf2079c537183a1d742db80890c7201641ac89b6802f27fc0ff89fb03ce28044b985bf0b2627e44e489090a6e2ed43ae85b7002e07e42078381057a17540fb81d701e627a20fcca010b2627e408b89c90c2607e200bc1ff14020d7c2c98207022e005c4e489fb06c21a2c74083eb13d107fe50081fd8b2227fa0fcc68b0442198a0f3c1e713fd005e00489b7140225cc484859113f61a2c4f489c907d6005c0fc41e79402079c2c889fa83cf28040f381f98b2627e20fbc6350f99079e2a98981140225cc2eb81e7136e229400f81170a31079e4c0897312122ed4413857283af26dc2a9856d1212045c103822f042e39c20e8c2e303e6416c37986ed0bba40b45c9865f19f9072600481d682eb3824572810f02e6382a084c009068e296a00fca91151e164c54881090c4e007c1b08f1882132a24084863f02e9062e1df81f11976153a084c91b000626f4548859102122a2a0bac01f07c1042650a8aef068e16d200fc68b14ee13542748a5f00b2042400f8a8b0e8618d41f5891b02ea2a242c98a8e82eb0f04205401f89aa016423b8499021e007a084c003137a297c02c81c91235007e48d83610d1605d40c58a7709d2297c0018059137a0724545801f142a3b9c021c347042e3a7200fc68b14ee05d452f891b06c213a402c8003137a072454583eb0c6a1354004801f0a1a329c4a687491c220eec1de83c1022a1ffc5338a89116a1d2c789401f83160e3c1c8863f00121a2c53b817514be246c1b084e900b2000c4de81c915160fac31381091fb6007c76c850f14fa24740db828f0bf629c200fc009055e0b1c77480c5003e0ec478982510085042653b8a5f15160fac45a811517b6384470a8505198e143c084831d14f9062e3458a7702ea297c48d84e900b2000c4de81c90e3e062a0e4c58f0f2e2a220c5c91b000626f450a834706c22a2c10b8e9d098e0e720bac36112363db41f08b8b142a185c545830f042e26f4080c3471d3a03a62638ee70739023621688d281131efc4158f3280d7077c7c48292802b171c48e400d8c52171c48e852f001a0054044800d17fa15aa00ac1c30f1d003603585c702ea00342fe83951dc600244558e36801b164c2c6807500d604040068089002a171c185854b02ea000c3148399068a30d42868f2301d2023429d818b0b4e263c4cc87e91341062e53d8a8707be29a20bac08902022ff42c688708113022415f858d0202171c1cd81750bf9023657b8b4f153623bc4d9809502f23632044c101001a326c2c9830b017a02340c58089003200a4001820510a220c444287cb0fe21eb42d587e080d701ac2c68593020221fc2eb888480d707442e386290cb200340808c9b0a1a194c00781c30b26163475380750616000c28b81c900d507462ea829c8393175c32f832680d7175c4c0400d861614bc08085c70c5201ac2c6891d0cb2096430d86190c3a01f40e68929001907060e489ba80d704042e386290cb201f4035419180fa3a620bdc54507f104de1c6839a823318a43714021823200842e48651175230a4103406b8b9215a42c6886d009e0ed2010c5c91852172409b806b02f619445d48021084e11343cd417b8b9204dc08c806b02f600342c886511752196404ec17f18c501ae2e4842b06ba070475e838700d6064404e8704801b17242298bc1001905ee0c7879a82d7183c1be41378ca21ea42e48ba902d610ac08c81e70cb2183c48c82610f6a347c2d28423199e109c3078d1f06f229546c9860f12320074016813703a217e41ee886d0fa605fc0bd41e78ca213fc32c862d004105ae2e48c350b92114c30687f307fe04641ba85c9001a03ac1cd41198b9204640b58ca505ae079c14c829301461abc2fe41e782d61724328865913c23bc408c81e70516114a0f3c2d70c1e38d42e482950642))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac03d8690847f06744c4823503f207cc17d813514c61d6c0e88acf0ee2081c1aa8c52846b19444f0423383fa22fc1198009033a26240fc81f3046a298c11cd05b03a21bcc56785bb0302020c0ff4235981608ce0ce898903f207cc513875b05c20084551820f19521bcc2dd8181182a09240ff8bb500ea349c75a8ace833b0674083892e833b06740f7c003139d06760ce819301761d6a0cec233159e064c0fc81ef1546172c0ce8ec310de2a9c18988bf114e04543b287670c9a19bc5b5423395ae1fec2cd41ef804220040c9875b14c6000c4e782e300122b3c0fc8eb5125d06760ce8511158106760ce860f15a2172c48e419d95a2000c4e7820f0042172c68f81411046064c16b8ec30da22a9c18983d70a26247423b8cb9033a0e2451385330be21ef445f419d8642067412d41e985ea2f1a0f3c117039f075c82d801e83871ac411f4123824613b20c9c2d71fb6064a0dac1430e49064e006800303cd061e5928f5d00e903c6078872d015d060e1e6817a82eb100c0b187fe81ff173469a4001800203fa0b4c0010d2d059e4198246829b14bc385811c82970a1c1cf4149878607c408380b70c02180c2ad882b0fc904f68168f5502f207a43c2413783da343209ac009139e059c3ad41078006041a092c4e9000d041e0838533020e001c0e4410780121354083868b09d213ac0928135148e075c02c8a21146e07c41e087bf04721d0c45685bb0ab218044144135820e13ac09a4125820e13ac0928135868e075a092c1070b2613ac0048a4c820f0724083820f068e002427384e11466029c092879714a104960068086820f280427080a709ce041c1a289e5024a003450741258b3e281463e817f17bd046600384eb03ad044600d81ce8213052441c40e193e228fc59f8043129103662d9845081a3244448640cf929e0024522834713ed032616d839c817f00244ed8937068e28ba043c087141d029e11a81b51289024e069838d030e04dc0d881b310862dc41bb40878212259a042c1b3100e3112041c5bf176a01d469385e10492266c2fe4081817e316203fc2d711f615ac3b880ce80fb276c454809512f101a60f68200809b394c723856f1ca100566d98dd50ade3732000c0011eba000409a807f002a220c3bb877b0ef219c402687df00fa01a4407883d0ca638fa026c7770ef619ac02687c880ff000409a87c9002a220c3bb877b0cd601343ef85cb1111013604080850fb9005600a85bf1111005600a87df0efa0204042862d0cae18ac31487ef107a21d403486e10ced005600a87ab010202143af85c5107a01a4388807d101e1e2412f804d123a18b40b58bb70fde064c725811517ad013641787ab0106021c040884f0ede1d5c33487930fde10cc02685350a8607ac43a83c3194501f600a8083010202141b185eb06d60db43f7837f05ca18b4401891d069e1c6c60f8d7d072e25541428d8280d300543d58083010e02042ef86670f261dbc3f78859109d005644480a700d2220c569860b002a1fbc049837f00fe31f416b83451b920344407807d02ea043c0648f4d01b103462e2825f101901a600a87ef014e024c00085a101a221d43bb877b0ce217ac40788890b960b5c09e809f0a5e01a42fe40d18232000200ac0a70126000404380810c5a0c7c3c58ad3107a20bc44180150e66110c1e1852f10ea070c74c81251ef20342053c0e111061f7c08880a6802b020c0438f550b721dbc3bb884f1112005443a41118002044409ac8750233003444441118102021433640e18f921f7c3258875012607bc070839f068a222404180851b4e1dc43f7820718961f546088375101d038632588750fbe07bc3278081010a0b1413e86dd0d1e03842df88211c7e142441e40e1810a02043ef81ef058a09f436d902d1eaa1b743478093056a0dfc0008083010e0b7407585570a5e06cc2ff86010a1a0dbc27d880f031e213a049c093014f000c3f7409381260384407800107320d141cd82c50106021c04080850fbe1f240f6827903061b6c30182df1eaa1b2c42780a709f503861cd82c5010202142f5870f0302024c13f87de81271e3c444407d901617aa000c00110ce212c345884508fa020c043800309f203cc3ab86710bd6007c09087fd00fa1a2c422407d8c66001c26a8083010e11f428786a90ea21d0434984e90972205402c83eb0f7e01f2000c8670126000c0008bfe8127024c43086270b7e2472049c003010e0214079801f10ba17ac38785dd0b5a1ddc03ec1350b1e215202bc38f1175012e11981d680830e9c44e402d8066282c7194027804e015c0168e2909ba1fd46dd846d1e420fd40208e2907ea191423f862b1e4a35d42558a410e01009e79480271c5213740a580570dae226c1ed83a71de600cc0258168804f13740a5847f0ba23ca421b83d116a600b4322847f0942133c5be83a708da336401380418ca20104676402788fe18ac0138a3480af00b402b86b902961374650405789ba18643d8807d0ca200b43af800908fe18ac1e3863d001e3c840178577065a0fdc5be80418a661062017c0e104a100b67948151005a0bc417980411e1200ca016c2f105de1d7c710805700a200b416884db16c900b623f8e1e804f0d54088814d012600bc00d802d004e191463783b908da1b12088c2f3005a009c017848b0036002439481610c52) (ReplayFast.packedGroup 6 0x88a040c00100aa27f456d403b80aa001401e808102420d5c7ac8113073e3114699803a810302042b68055000a00f400180170b32333c04489f113a60efc79987650c9a033c4ee8f3b0d16279a067c017000602244f88081000a015401e856d0b32333c4e98f330ece19bc090800909ca365c0f34089800a015401e80810ada16646678121019e29fc532808914d6139400f4089800a0484040801701121a2c53a40cf800a015401e80810ada1664667800709aa002400b80cf15ba03cc82d86f50c9a046c580868b1639046e00284e5166903ce4a480810ada00142cc835703d607b4079899c819f001402a803d010215b42cc8ccf06ae002400b80cf12660efc4bd81eb119a03ce6f2814b0e49033e040800903e2054a040c055000a00f40908003001202040678dd3199e2d345a189f5150a3bf410040cf800a020409080030012005c0798591167e27cc540894b019e2b7a079c005010204840018009002e2d0c4fa8a8504022b84067c1f10fa1020600285930b1e2d2201ec007038e08aa01dc0eb0671001600180cf007600145a2800313ee07c44a7403b800200ec00189f7007a2b8c0028b45002e0efc5a88081150e0b8c0998ad3169d02060008653043e00ee59e89a101022a1c5a88001000627dc0028b4501e6074401d40f38006033a040cb510002015400282471689019e1df8016800b00145a8403d96a202040008067150e00f452282e516a2172402a87711e1a2d3c29c807f13423a1c386868f002e000c4fb81f304620b64582407f800201fa01ec00116a2172402a8659007a268405582d71fa6263201ec00116a21dc45a785c90cb200240338a87049a03944fb803d069e322a033c00100aa38344d68b4480ab0154033409d8002283202ac003013a075c04e8125002e015400384d50242002446a80591676007c2c98efb166902765f6805480cf019c5a880bb00a902060028b4480f73bb42a183550192352c46b406796a2268400189f700aa00246058a87167a00345a281f320b61bcc2dd818100ce07445a74067801a2d144d08083129d015602a8b5100f6019c02a8081168a2cf402a88db160a02744d081f301df032c0dc409d80aa236c08a8a450006172c16b80cf1bba1bcc37a85bb0c9a098457182c9023a1dac5a7409b87863eec3f2408180f6019c02a8a45168a02045a2894f0ebe38f45a7408180aa291400189a103e6033c4a78ca90de616ec0c081f31776020c5a7407b80aa2d4402a800480cf000c4fb8055800e13ac092868b002e000c07988d5147a016458d82e1022a03b43a3866f0602041c4a3403b8ee22d3a002c00d16790006000809b0cae001404e81430531001672e80018a36005c0008ba1000a000400b8ba1080e338a002c09b0cae17f472f8e5a80032e8400080050a36026c32b85fd19e612fc01a4001802e00046f986290c560f5c66b4001802e00046f98cd68003338c314862b0cae115428d809b023a00ec3f18ceb00620e8422d80550002318a02ac6290c5a205a000cc3f013632b4233843d00ba00141208e05000219f43428ccd0ce61bac38582c3083609c407785a104ce325a01dcc3f013632b4314862b0752112402a86b1178a2f9463181a700750016033807b180e12b40028cf302ba055c65f849517c901ee00286270c5633cc29784ec80cf04e428d809b0cae17f4314862700ce046c2bf859a80cf146c04d86570bfa175431486270c5a019c0f58207095601ec05380810f1a189c3148b2d0c5a27b404d860f0cae18345988efd0622142c53d840d049205ac45183fd052a065c055844a8103189c4a2407b8136146c32b85fd0c5a18a40338817138a33dc25b8ce280cf146c04d86570bfa18a4313862d010201ec033858117061624149817f18d212dc62e407b8c5201ec04d86570bfa18a431385e1002e2574313862b127e140c4b240818a36026c32b85fd0c4e02042c080671289001630386270c56183426a852b000a04e42668ac2800b301c0a0800517c9050604d8fa680cf05040338b850476311a033c24100cd050604d8b8f189e08dc638409d8c52189c316809c81970f0400b409b8a3618a4313862d05ae081c04e40818c5201ee313859a802f01ec7ae807b002e164455f4017957601ec04d800300f6001c04080cb09d6005a065c1f9010205140ff80cb124208bc3b3866f20b601ec00384eb003e04845104081829e020416b81ef033a32640a041ef80f6189c3b8419d80f60824003414183f20b5c040807b03fe11740838007028203cc5108efd0242007a023c56d008d051608381fe828313ac03d40df820e31dc376902d1d0d020603d814f06c222f203dc14f0102302c0f781fd03f207fc0f88a2705c2037c2e586330102194c03d8ab71c7e2a9c23c87b700ea1fec567853919bd037e0fe81f91312289c319807b156e000c4e782e103e606745678539041e2a8c1a68145028208cc55380df158108ce29c84790f31083e0fe81f91312067456785390006273c0f98a2705c218cc040807b156e242c5158aa7117e11e408a867a833b07f40fc8003139e07cc51382e103fe083c4eb81358de616ec0c080828103020409a80bb131104d65318003139e04d40fe81f903e608e2040c1fd0eb501ee0f7819d131208cc11a81f903e608fc560802100f60c4c1eb8081048f270c733407b8042)) (q (ReplayFast.packedGroup 6 0x10ac00241c3886200120dac4270009069e2898004833b13fc002418f8a2200120c6c18f0009062e24680048313123c002417d890e00120bac651000905b600481ce82d3002448b40b7820e02da0afc1071df904de0838136828f041c0a3414d820e275a096c52717461492088c06b141d03be0f38f20817f276c05f8bce81db045c5fb40d5927606da05dc2e305c2286a051cb9b1ae6156c3a3860117a901ae16b8bbd00d602ec0a0878f1fa6028c0a640bb8f1e064c030831300d6015c2e581a700060b5c2fe82c301aa03041cf80bb1bca0a54027820b0956076c82840bb85ae172c2fe85d5032602ec00840d585ae172c2fe85d503260184189806b00ae004477c80bb849215c43c6809080d701ac030800305ae064c2e581c3006239bc2fe81330bcd01ae02480170326004403583c100c22c3a024c0030326172c02481b480d7172c12980e080c302ec7618d97029e04cc048878f02e2001416b85cb04de3f4c4ad806b028619d4127822504ae0a7c030841518b605a2048cb6301222ddc16b80031302035454d80ed000a015c47789a301de30cc4a140ef82f2207470540d58122035400189810122194c0a08af7025a259408880ef002104b632980911b2e2dda077c19316ed03b65bb81f90121035602b8b6281232d8c61989b300062604076801103e6024447780ef162d02465b1809116ee000c4c089b301da00440f980d515362214010905b209e1bcc47581730b760b140af8af7025a25920afc39b1e8e0532048cb77000626044d980ed002207cc06a8a9b06fe07bc004905b0de616ec0c08965040e0e6c1628283012206dc096839902be2bdc1118152825b0f9c00b40d580060352076c23d16c503565b1823d16ee03544778965002226044d9865302a62bdc04a80ed002d044658b8943029103b60c583bf14b232ac66440d580222d8c009c9c30025034e51589ad002101260a180f50092406205cc00d140102ae03c8140815323e400240a5834e001204fc3fd0009021610d800480ff0ef400b4079817201e40a186550c9e194c6d68cf1036501e630e87e700f20a340c681b280f31944327865300ae067c7ed839b12b63e2441d841901560a2c5fc8079043a093c112827304ae316c797806116f23ed203ccfdb1f4a05b202bcf5d186601e401d831300f230cc01d83d700063d7402b859e80f3173c74c8be9023a02a4042405782ea01e40a182528043008408380110a6613540cb896680430d140048ab48023027c5ac820916b203540088a93014a29441c1802100fe015c00282e308f203b47ad8b6f02e6053c0d8832f01a503b65ac80d500ae143447e88f681ab00840088a9311ce0354589811501da00140bc8479013e07f433086c281db2d6407687c3165903b604f88e700420354589811500222a4c6db80bd8dea193407680168043000c5024011802200843298877041a294405e82e90d1a0444768835b12ba3b4c1a8812d020e3bdc0ec8e9d0066085c0ce40bd804221dc5028b59043e23f45b7820f057e0e6a010c021029e2dba010c21f0042239c05e806c804303540108a05002223dc3298b13022a2dbc605809f02a629441228bce8277135c00b40d598662d62010c011043e0ba43468ed11da61324096827680232d64619821f16de027c0108b1300ae239c3e18b2d002e000c189817d09ae0044502405796b201fc32880bd1526015c5b740d3821e056a05ec68d140a01fc05289af14a2257434a86f50c9a07fc5b740a5814a00244d780bd023a038412c8a930c9e2db419780d3069e28140be820712ba04ec62682c51f560e6a069c61d0c9e00247a08c8a80af053c0a98056817b19545b7814f02a6015c6058a92814b02ec5b7409f820e257203fc07f03f22dba01dc78b007501fe0dc8b6f02ea172c3c782d71fa601fc052809f075e3244789825680af015c5b689af049a0d8c06980c101aa06241348c1b075e2fe40dd81bd1d7e1984763405786c6015c16d8fdb0179015e4d7836310ee306c19c81730a5e144c775805706fe29446fa870d0de2000c4ae8695140906760ce8074843f04cc5b7420f871229444d78b5912ba1a5437a864d03fd08266198b1283ff194c0a98af318662c4c00b8c2312be2cb20fec1151c1507e62e581a683df29641c18a9a80b707cc18340018002016a0f3c001088d074600082428373000456941ad800215e20d3c001123906160008184806f000401b40e38002038a0cec0010fd5065e0008e6682eb000410f416b800235820aec00106a5055e000893082a70004381414f80021dc20a5c0011c750516000832a8283000478d413980021c8a099c0010bd904760008c34823700041d940f380023c92070c0010cb1033e0008624811300044fe4081879e3ca400b8f3f054605d202ac403002d00ee0008ad30ba202744268f1b01563e147988cf1041636b2002c005020e0222002c081000a00ec0928058807700ec02a80898102251a01dc081007628f202ac055002e0ef4249843d0006001401d8361073e02241eb80cf05ae164410380e901c20fbc73f40cf81022cea044c081000a00ec2c780e91d3a085c59b40819eba001202ac0051eba02040448adb000a015401d83611e9e088441d8c01035a3e12044c003000a164c003805500760d847a78c7d0b223b9c10380e107de2b6c1108ccf02c2) (ReplayFast.packedGroup 6 0x33e5b2801100022be458c89670292000c507409f9c3a01d47888090800b05f4002809f0e9a132a05fc10b03f1014624c872b009500ae0158009020e0144063402ba0b600ac18340b782ba034a058c07f1f0d0196032810d00d9028e0588e0e813701ac2ce4077805e06e404886531d32004400081410266009c47e818f040611e4616402f805e019432e402f816e00bc2e4811c805f02dc067800d0022083403b82fb004e0004031809b145e2b5405f84790de61bb42dd8cb1005e01d204dc001001a0044013809b13260524480409b8002004401381f301360b8451983c30145026e00881f30002009c256809b060a233c519852d0de61bb437a863303021be42ef8c15103e06ac0d482c501ce0eb40bb89a30d9e0c9204dc3c3060a2e6c37a864d0135033e06780270ca601dc10680b705f62c3c4f0801102fe2fec06386f30dea16ec326809b15d9033e3298153016f083452d8b650c66009c58c806308f201dc17088f10f5e0bec32980b70122021c5e785f10dda13c429c8011022601fc57c40b7804e2c645b2806308f2083452d8077030a2be417088f116321ebc17d8087040217c405b83bb002209d440980d080ef000c329802712f222a44f28a0f14020034000815300c6276c1058d730e8616ec0c085d91842104c1048090805f1634008817f01961572013c0eb004e00bc18f8206807f293c03381d700ee26aa017c02f019e137401f40f3940202ec60140ef80d626aa067c02f004e00447b280cf1e021454098812f01d602d447289ab14022bb4033878081d7009c01780610b3d033e00183bb005e3d9401380111866239406789ab14022bb40f98444819f00bc0308b64808303ac4584027805e033c0208003004e033c5e485c70b1a0b040c9802f01de15a44d58a4f12b201d410b8a0103da39c2077c515019f033c2b48f28819f03bc06784dd0b8e11fc0c1858d04b2362a077c02f09ba074a067c0cf1e52159408e40cf82aa009c08440c7860e0c1408382e1122d01065e48b64805f136c00340279e52137402081510fea38a42368f65041a08641aa8f9107aa0f340138c37005e031c09640278082000c322802708fe193c26c80f30409005e76a8d59002e3b5a020c359008100be004802f01dd01067468f2909ba38a4020803f8a6600fa049ce490121023e0c5809e80cb004c2e0811c805722e408a8a728027004c0448013002204dc04782fb1816293c01580650852072403b408f80261a34500402b96ca004e4af8013011e053c0498c0b0b2e1524067861705ea0414297802b03f9033e086811d02b2004c0a785970a92023c04980cf0a5e053c0fe8fd708e2280c33f838482cf07fc3e0412988d63d82067c65301c214bc692837d0ca60434009808f03d216bc68f81b11d9e306c29980c503fa21ec26080ce811f063408e812903d2023c692837d0b62076c0c48166811f06340f481290c460bdc0ed808f02cf3b3c0194013802204340094159821a170c0694137821a26d409b865301c204342e3814f0026004209bc10d135504a60c581c303b5043602b806b16c903463848d7701a223c2075c97f012a28ba072c0bb060103464da809515f10336065816e8163345400b8e1080372e1c048400198663d7400080b1022a006c58c40b180063d7400d8a0e800300047ae801b11e1018e0c788fc803730cc00080031eba014400d853280a3034444b401b89c21354001800d1eba01ac1038001186606540bf80110036041c0a983d7062639fc02883550381014603b855d13ca3a7c4f6401b80a2006c00080cd0c22043c344810d11e10146001800d0036000406686111866043c344806b0022043402881948037184400d800d0006050c344806b040e05fc11140518c9e024432988b901ca22a200dc143000203340e28611043a068434488f0800314bc08781b7000203ac1cd80c5018614cc0d884e11fb60562000c10f003614cc0d881b7186600047ae817300ae050c0288199072a13847ed876d00ae2e7c38581670006143403181a7076e283c4da8a5b09ea1d447e5896680c702440018713141e26d454e813712cd014632790531e6e16f412582570b460242000cf5d0036043c0d881b70a66015c1cd82dd037a280c5fa82b715420b141cc834509c20d6c38f805103fa06740008613070a018c50789b503da259a031c091141e26d407d8a9c8003015c16e82b70566280c00080630b161672031c0e100c6044c2cf406380ae16542af85d280a306f40fe818c8037003402b810f036e06c4297801b073e0e6c0318153186614cc05880511f4a3d7c094831302fe3a2a058c10f036e015c0d8852f00360e6c03181530162031410d84d5037a00340cb818d0022137c0fe421b821e06dc02b81b10a5e006c1cf839b00c6054c05883551f15018e0de800d0caa3de48298f371d76018c14885fc803706c40de8b9f1d4e11a410d86531ef2003c00d839512b60024017421b836214cc26a81bd173e3a9c0d382db001a015c0db81530162006c0f3819709d600420ccc39f01c203ac1478198822300440f8811102fd083e00689588417276c0068067002108260088979121a05fc0414017880a005a037c06f002d01c6038801683ff0fac00b41fd89de14a20fcc4ef092107be277843883cf13bc7bb419b89de066a002c4170009076e1ff8004839f))) (q (q (ReplayFast.packedGroup 6 0x3c2cd8013001a001400a801900160c2c00e85c7188204740ec80530ed21f3c0138f7d058e009407880f5018603040628ca70bfa1e942f9808500420772012c56900a9007600a800f0b36001400980271efa0b1c2e383cf0dd201542cd8005079e004c2e38015001e006400586e90ed2009c7be82c700ea127c00e81ff04aa05ac3238009010100760078005004e029c04040158b36004c0068005004e00540918d22802b004c2cd80050616009c2e38183058e002c00680751c622cac0ff800f1356256450081ed00363692005c59b0026171c052800b0026166c0028015003a0f8c057401d800a009c2cd8013001a068c4ba85c70016060c1638461061601d46028959020e00741aa8075058200946d98217149d00960028027011a01040ff8262802b0014013859b002600340d189750b8e002c0c182c708c20c2c03a8015180a2564083801d02ca09cc070401d800a009c76c8dbf03fe023200ac0050b36004c00685c70016060c230830b04ea07bc2a5801c8017004c2cd85c7023a002c00280270b36004c00685690152068c4ba800f1efa0b1c2b1876903d60c2c2e380750336334c206802111d20fb437484750c46135427987510de21a4c012801514a6179407f804f015a00a40048355002d00a606081f50176274406440158b36004c2e3856301ba0014013800f1efa0b1c2b4801903d60c2c03a8f8f03b20364685847b002a013403d8ea101f202ec063814d034a225a012c005004e059c4f64023800a009c4ba84f30ea21bc405d814d12b100860948f611a02017a005c0050b36004c00685690152003c7be830b001607bc64a801d8122001401381a312ea006c0958aec80271b4c002400f863e00160108013003a019400783550176001403589ab12b207b40a686f30b76060401180910616020c008402380ca293c06f801e803b004c0078003000a01ac00e810f06aa1c2401089ab161e008c4ac8e3115da006c0f68149002235542c6822d03ee3672010c0030026280200ec0030026371400e80210047000c002806b001e0d140098a010b92047407286ed205a1be44d5895900260014527801f028e037c04f402186aa003a00ec0230042000c002806b0026003c1a28a01003600746bb80451d2632541cd837f071225ac5278029042200944ac40238006004c6e2800500d600bc00ec013000a01ac4d58b0f15da006c6bb8c051d2602d40598c95003a030c132807f1989008600980031b89006e4d588e5012a2bb2009c005001a0084009801a80430014006800300d6003c103817f0002008400d8005029e0034001806b001e081c0bf8001068a008c5e981b703620384022817303c617ec297839b004a0aac0a28585006d008e48a800e80370014006800300d6003c103817f0002006c010c5c9122a2f4c070401b800a0034001806b001e081c0bf801100020d1418983d71bfa38c46d183fb00fa022c237400f800600140358021040e003c002806b004600bc00d800d1816293c023858d00e9003e0108003000a01ac02d8709001a008c0f5802b0dda26ac587895914962394083800f19a6007c01d81cf10263d24576400f9356024468d800f1c0d016e0108003000a01ac18582068047001400180b9000a000c010806b040d008600180231402008c010800500d6016c0f689aa80b70084083800518aa054c0118021020e000c002806b00b626ac5878aed11ca292c04a873e80b70014185800500462bb45878021020e01ac00881490786043c1cf8e7f05b60352011c95f0042041c0018005001a044462a8023012216fc07040238046000c0108005001a0444083800100b627b423b806b12f200442d088cb13b6172408e89c119ea221c73a82c51f460e7202dc003000a0034088800d0022000406640238042000c002800d0222041c000806b002227944c9805b0de616ec0118bbb0121008e006801100d6264c0008107026a016a010c0050042083c4ac800500d6000c0bf8011003600bc48f893f121a0004065849c8043135429989588037000c486800500d624fc4a28959001a00040bf80210276006a010c00d00d624041cf80130042053c162891f01f6024200dc477121a225c24c88290e8e0b843378169060d003e126801e800b2d9400d8b190002000c5078005032217344da811d153a192c089852f1e8a3c3404882590c3a05d4126808700463e1c0ad8b3307760dfc28b81cd001e3df407e403ba05a11e40bc813d0125008e00080bd20c1001600d8003141e2c640088005004623c401d8a9d023a02742e1871d0122032c302403b96660044507808708ee000483086f50c9a032c24d40238022283c000803b016e00840c289b50e3a2a74048824d01f61c5c0ad40058022000c5078001163201dc54e80050a5e00840c780cb1f0d00160018a0f163201dc54e82e3002223c40118175031e050406580050e3a13544044023963201dc54e800308f2008c28688fc804723c45078001010e1b0a00dc003019e2d940008b1915f2283c00d80570b9e23c404380a508f201fc05885f10045006e00d86010bfe26d45078b6500022c6457c8967029a1bd4326807f0935006e4da8a0f00d2283c00d82e305c2008e54e8c0b14b5006e57c8b19141e033c5b28001060a1bb47aa80d1166600bc0318a9d08f2008c32d864b0035034623b863109e1) (ReplayFast.packedGroup 5 0x341008005073e002c07a8d5900de01c402e8013097a36f41cc82b5033e1a2c00a8017054610fc76d8c65006a026474e8ee30d0e0ab422f40158026002c00781ca8017003400a8079033206dc087800b001a005402b839906fe00440d9820102e6041c705801e801700141cc8015003a06dc08f868b001a004c03c800f003207840d983d7031a0dcc1008107002e002c2cc4019800a005404b800f0242001c1cc801d036e047c00c868b00262e7c1cf8079033e0a24136876d04ba00b4324813901c605ec00b81070746006a00ec005038e001a00ac399073e0ad40068f7b000a003c009801d07ae0e7c00683991f9e0044001868b1eba00840048017002a0a8c1d1843f03ca3a0a010c005001a0e641cf80131f9e00647ae868b14060ad416e801d0042003c1eb8bb31f1a3e2c0d7806d0426008c01a8017004b041c1004023800a18ec011815705460dc41c24023800a18ec2d4814b03be08a4311837d006202fc0c64021801a166200ec00d07320e7c7e7801d000a163c684800d0bea038200ec0050b1e0e7c0068a03003a002400b868b055d007613a8005001a3d740368c008037357c73284a91d15006609381b6802700141cc839f056a02ac6e98f5d01ae0224412868b001a000c50182dd1f3a2ecc3b18fd50142047c0e881e7040e004c2cc8527027e00cc0da808e80270014055839f001a3e747ae8089107100360028013199e00f47a78825001a0e7a009c013000a1a2c7ae839f0bf6006408389408033001463e868b1eba164c0528003040e003c1eb81a3002a0e8c0ea8e8500b231cc462401398fa0e7c2fd811d000a0e7c2fd8013007a038200ac207022e39fa009c005073e3d3c15a8f5d095a164c00783d70b22001c074839312b606fc1578013020e005c0a181611cd9004e0078003040e0f5c1d180ed122500460028003023100360028361000e19540b88f810019003e0928004801b00145ff86d512b638dc00681750d421a72006c1bb1071002e002863b023607e40d64005800a30cc5b2800b001e0014013806100261634485800d0c860854048801112b228040af801e801b03bc00580050026003c48580150122376c20681cf001a11f40118a00802b0014030800f0016004c2c6817f0022242c4ac810701e5004e0078013000a018400c8065002a053c0bf809100222ee43b3866f02d9006657680130022003c002806102fe005407780670aba1d9c500801b0cde3324655816c802b003c0028061002600444ac8107007e2bb2009c58d0015003600280271655002e04d859b001e00140138013001a002c00a8f7d058e256408380190942058c0b080168033)) (q (ReplayFast.packedGroup 3 0x126423b8b288017005400080050b263d740054015800a00042c9800f1eba004408a8b0c8017002c4714001802a041c00985990002005c00c80011d0500660028f5d0006045a000c0130b32003c0058003040e12ac081881700920fa4080800101450056083801300160044001800f03e2166400a8019040e12ac081804905ae0fa47078d5703f63b2401c80731d390066083801103e23a0a00ac3bb002a3a0a00bc01301ed005600985990006081c40b80490202005a009c0050016004400785910b1e08040838f5d00b2238c5ab80cb044d00060008011001e036c02c400d8002002c008800f11260162005c00d004a) (q (ReplayFast.packedGroup 2 0x3d7400384d50006002c0068059122611dc004812100a1002e00280011eba1a2c4a04001800a002c00a80010b263d74526400b800a005c0058107001e3d7434580130022001c26a8043030e01645d38bce802f005400980e8802b002c00080050b260484083800f1eba1a2c00384d50006016402586f50c9a) (ReplayFast.packedGroup 1 0x506c20014000868b1eba250400280030002003c7ae80130022001c26a8953001a016423b84990e7a32c44a885930401000e0028001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32015 : (runProg 6 (evenMask 217) (s32015,get4 s32015 0) p32015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h94 h96 h100 h104 h110 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s32015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4362 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5401 u48 48) u60 60),Z909,Z909⟩,⟨Z1817,Z6204,Z1817,Z1817⟩,⟨(R u57 Z2946 57),Z7096,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4711 u56 56),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5561,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R (R Z6432 u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7524,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u60 60) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5762,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2339,Z6714,Z2339,Z2339⟩,Z3581⟩,⟨⟨(R Z623 u15 15),(R Z5233 u60 60),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1564,Z5968,Z1564,Z1564⟩,⟨(R u116 Z2646 116),Z6919,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4507 u60 60) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R Z5447 u48 48) u100 100),Z941,Z941⟩,⟨Z1898,Z6268,Z1898,Z1898⟩,⟨(R u121 Z2962 121),(R (R Z7210 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,(R Z4935 u60 60),Z288,Z288⟩,⟨(R u7 Z1137 7),(R Z5658 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6496,Z2177,Z2177⟩,⟨Z3422,Z7602,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5127 u84 84) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1359,(R Z5794 u60 60),Z1359,Z1359⟩,⟨Z2449,(R (R Z6759 u40 40) u104 104),Z2449,Z2449⟩,Z3644⟩,⟨⟨Z653,(R Z5290 u60 60),Z653,Z653⟩,⟨Z1659,(R (R Z6010 u40 40) u104 104),Z1659,Z1659⟩,⟨Z2719,Z6949,Z2719,Z2719⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4590,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,Z5484,Z982,Z982⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z6332 u40 40) u80 80) u104 104),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5003,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5691 u48 48) u60 60) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2221,(R (R Z6552 u40 40) u104 104),Z2221,Z2221⟩,⟨Z3471,Z7666,Z3471,Z3471⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R Z5158 u48 48) u84 84),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1392,Z5824,Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z6808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u71 Z749 71),(R Z5338 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,Z6076,Z1726,Z1726⟩,⟨(R u126 Z2803 126),Z7009,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4663 u48 48) u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z5529 u56 56) u100 100),Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z6380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z7444 u80 80),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5038 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z5729 u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2275 76),Z6632,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3533,(R (R Z7760 u40 40) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5185 u60 60) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z5847 u48 48) u56 56),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u116 Z2589 116),(R (R Z6864 u40 40) u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3778⟩,⟨⟨(R u65 Z851 65),Z5376,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u100 100),Z6144,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2852,Z7060,Z2852,Z2852⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4406,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z913 u84 84),(R Z5410 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,(R (R Z6216 u40 40) u104 104),Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z7110,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4723 u56 56) u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z5566 u48 48),Z1106,Z1106⟩,⟨(R u121 Z2123 121),Z6454,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7540,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5081 u48 48) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5769 u48 48),Z1322,Z1322⟩,⟨(R Z2346 u110 110),Z6731,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3589⟩,⟨⟨Z629,(R (R Z5256 u60 60) u100 100),Z629,Z629⟩,⟨(R u96 Z1580 96),Z5978,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4539,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z5454,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z6292,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7252 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z4950 u60 60),Z292,Z292⟩,⟨(R u7 Z1145 7),(R (R Z5673 u48 48) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u110 110),Z6508,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3428,Z7609,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5132 u84 84) u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1368,(R (R Z5799 u48 48) u56 56),Z1368,Z1368⟩,⟨(R Z2453 u127 127),(R (R Z6774 u40 40) u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3651⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5295 u48 48) u56 56),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6954 u40 40) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4614 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z5489 u48 48),Z1023,Z1023⟩,⟨Z1957,Z6352,Z1957,Z1957⟩,⟨(R u116 Z3105 116),(R (R Z7338 u40 40) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5010 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R (R Z5699 u56 56) u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨Z3498,Z7689,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z526 76),(R Z5166 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R Z5829 u56 56),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u121 Z2544 121),Z6817,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R (R Z5356 u48 48) u100 100),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨Z1743,Z6092,Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z7016,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4183 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4668 u48 48) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z5540 u60 60),Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),Z5047,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R Z5734 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2284 76),Z6652,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3548,(R (R Z7777 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5196 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5855 u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2602 116),(R (R Z6875 u40 40) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3784⟩,⟨⟨Z859,(R Z5383 u48 48),Z859,Z859⟩,⟨Z1771,Z6160,Z1771,Z1771⟩,⟨Z2863,(R Z7069 u80 80),Z2863,Z2863⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,Z5420,Z917,Z917⟩,⟨Z1877,Z6238,Z1877,Z1877⟩,⟨(R u121 Z2954 121),Z7130,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z247,(R Z4913 u84 84),Z247,Z247⟩,⟨Z1121,(R (R Z5570 u48 48) u60 60),Z1121,Z1121⟩,⟨Z2131,Z6464,Z2131,Z2131⟩,⟨Z3384,(R (R Z7547 u40 40) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z446,(R Z5094 u84 84),Z446,Z446⟩,⟨(R Z1339 u94 94),(R Z5776 u56 56),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2428,Z6735,Z2428,Z2428⟩,Z3595⟩,⟨⟨Z641,(R Z5270 u48 48),Z641,Z641⟩,⟨(R u96 Z1585 96),Z5988,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 Z2697 116),(R Z6933 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5466 u48 48),Z969,Z969⟩,⟨Z1914,(R Z6304 u80 80),Z1914,Z1914⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7283 u40 40) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z296,(R Z4964 u60 60),Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5677 u56 56) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6520,Z2196,Z2196⟩,⟨Z3445,(R (R Z7618 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z482 76),(R Z5138 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1378,(R Z5812 u60 60),Z1378,Z1378⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6793,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3666⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5305 u60 60),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z6044 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2755,(R (R Z6966 u40 40) u104 104),Z2755,Z2755⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4644 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5497 u60 60),Z1044,Z1044⟩,⟨(R (R Z1972 u104 104) u110 110),Z6360,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7380,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5022 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R (R Z5705 u56 56) u60 60) u100 100),Z1212,Z1212⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,⟨Z3509,(R (R Z7713 u40 40) u104 104),Z3509,Z3509⟩⟩,⟨⟨Z545,(R (R Z5172 u48 48) u84 84),Z545,Z545⟩,⟨(R u76 Z1423 76),(R (R Z5835 u56 56) u60 60),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2551 121),Z6829,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),Z5363,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z6112 u80 80),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z7026,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4211⟩⟩,⟨⟨⟨Z160,(R Z4684 u56 56),Z160,Z160⟩,⟨Z1077,(R Z5548 u56 56),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6406,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R (R Z7496 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z5054 u56 56) u60 60),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5739,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6672,Z2310,Z2310⟩,⟨Z3566,(R (R Z7808 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5200,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1484,(R Z5863 u56 56),Z1484,Z1484⟩,⟨(R Z2634 u52 52),Z6891,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3801⟩,⟨⟨Z879,Z5391,Z879,Z879⟩,⟨Z1791,Z6178,Z1791,Z1791⟩,⟨(R Z2876 u127 127),(R Z7075 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4495 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,Z5427,Z928,Z928⟩,⟨Z1893,Z6252,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R (R Z7153 u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z269,Z4921,Z269,Z269⟩,⟨(R Z1128 u94 94),(R Z5579 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6476 u40 40) u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3413,Z7582,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u12 12),(R Z5107 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1347,(R (R Z5786 u56 56) u60 60),Z1347,Z1347⟩,⟨Z2434,Z6750,Z2434,Z2434⟩,Z3613⟩,⟨⟨Z649,(R Z5283 u60 60),Z649,Z649⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6000,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6939 u80 80),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4580 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z975,Z5477,Z975,Z975⟩,⟨Z1922,(R Z6318 u80 80),Z1922,Z1922⟩,⟨(R u57 Z3034 57),(R Z7297 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4977 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z5687 u48 48) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,Z6538,Z2210,Z2210⟩,⟨Z3456,Z7636,Z3456,Z3456⟩⟩,⟨⟨Z493,(R (R Z5150 u48 48) u84 84),Z493,Z493⟩,⟨Z1388,(R Z5819 u48 48),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R (R Z6801 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3677⟩,⟨⟨(R u71 Z742 71),Z5323,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z6056,Z1706,Z1706⟩,⟨Z2769,(R (R Z6987 u40 40) u104 104),Z2769,Z2769⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4654 u48 48),Z87,Z87⟩,⟨Z1050,(R Z5504 u60 60),Z1050,Z1050⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7417 u80 80),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z5032,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,(R Z5723 u60 60),Z1224,Z1224⟩,⟨Z2269,(R (R Z6612 u40 40) u104 104),Z2269,Z2269⟩,⟨Z3522,Z7751,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R (R Z5841 u48 48) u60 60),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6843 u40 40) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3756⟩,⟨⟨(R u65 Z843 65),Z5368,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z6124,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2837,Z7054,Z2837,Z2837⟩,Z4239⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4695,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1097 u30 30),Z5555,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),Z6418,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,Z7512,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z401 1),(R Z5064 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1282,(R (R Z5750 u56 56) u60 60),Z1282,Z1282⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6680 u40 40) u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7824 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z609,(R Z5206 u60 60),Z609,Z609⟩,⟨(R Z1496 u94 94),Z5956,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 Z2642 116),Z6900,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3808⟩,⟨⟨Z897,(R Z5397 u48 48),Z897,Z897⟩,⟨(R Z1813 u100 100),Z6192,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2911 116),Z7084,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4363 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5403,Z910,Z910⟩,⟨Z1820,Z6208,Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z7101,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4715 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5562,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6440,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,(R (R Z7526 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5076 u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u58 58),(R Z5765 u56 56),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2342 u110 110),Z6715,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3583⟩,⟨⟨(R Z625 u15 15),(R Z5247 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u63 Z1566 63),(R Z5972 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2647 116),Z6920,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4508 u60 60) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,(R Z5448 u100 100),Z942,Z942⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7219,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4942,Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5661 u60 60) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u110 110),Z6500,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3424,Z7605,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5128 u84 84) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1363,(R Z5796 u48 48),Z1363,Z1363⟩,⟨(R Z2450 u127 127),Z6760,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3645⟩,⟨⟨Z654,(R Z5292 u48 48),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z6012 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6951,Z2735,Z2735⟩,(R Z4094 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4594 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z5485 u56 56),Z984,Z984⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6340 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z7314,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5005 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5693 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,Z6556,Z2222,Z2222⟩,⟨Z3472,(R (R Z7668 u40 40) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5162 u56 56) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1393,(R Z5825 u56 56),Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z6812,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3712⟩,⟨⟨(R u71 Z751 71),(R Z5352 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z6080,Z1729,Z1729⟩,⟨(R u126 Z2806 126),(R (R Z7011 u40 40) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4665 u48 48) u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R (R Z5530 u60 60) u100 100),Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R (R Z6382 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3231 63),(R (R (R Z7448 u40 40) u80 80) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5039 u48 48) u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5730 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2278 76),(R (R Z6634 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3534,(R (R Z7762 u40 40) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5187 u56 56) u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,(R (R Z5848 u48 48) u60 60),Z1447,Z1447⟩,⟨(R u116 Z2590 116),Z6865,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3780⟩,⟨⟨(R u65 Z853 65),Z5378,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z6148,Z1765,Z1765⟩,⟨Z2854,Z7061,Z2854,Z2854⟩,(R Z4286 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4408,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R Z5412 u56 56),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u52 52),Z6224,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2951 121),Z7120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4724 u56 56) u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5567 u48 48),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6456,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,(R (R Z7541 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R Z5083 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5770 u48 48),Z1328,Z1328⟩,⟨Z2347,Z6732,Z2347,Z2347⟩,Z3591⟩,⟨⟨Z631,Z5262,Z631,Z631⟩,⟨(R u96 Z1581 96),Z5980,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2665,Z6925,Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4543 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5457 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z6294 u80 80),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7267 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,Z4955,Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5674 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u110 110),Z6512,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3430,(R (R Z7613 u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5133 u84 84) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1372,(R (R Z5800 u48 48) u60 60),Z1372,Z1372⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6779 u80 80),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3656⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5296 u48 48) u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6956,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4623 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R Z5490 u48 48),Z1027,Z1027⟩,⟨Z1960,Z6354,Z1960,Z1960⟩,⟨(R u116 Z3117 116),Z7353,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5014 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5700 u60 60) u100 100),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨Z3501,Z7696,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z529 76),(R Z5167 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),(R Z5830 u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩,⟨⟨(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R Z5357 u100 100),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z1744,Z6100,Z1744,Z1744⟩,⟨(R u126 Z2813 126),(R (R Z7017 u40 40) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4184 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1074,Z5543,Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z6392,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z5048 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z5735 u48 48) u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2287 76),(R (R Z6654 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,Z7779,Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5197,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5857 u56 56),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2611,(R (R Z6877 u40 40) u104 104),Z2611,Z2611⟩,Z3786⟩,⟨⟨Z864,Z5384,Z864,Z864⟩,⟨Z1773,Z6168,Z1773,Z1773⟩,⟨(R Z2872 u127 127),(R Z7072 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4303 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4486 u48 48) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z5423,Z919,Z919⟩,⟨Z1879,Z6240,Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R (R Z7132 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z259,(R (R Z4914 u48 48) u84 84),Z259,Z259⟩,⟨(R Z1124 u94 94),(R Z5575 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z6468,Z2136,Z2136⟩,⟨Z3385,Z7549,Z3385,Z3385⟩⟩,⟨⟨Z457,(R (R Z5095 u48 48) u84 84),Z457,Z457⟩,⟨(R Z1340 u94 94),(R Z5777 u60 60),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2429,Z6737,Z2429,Z2429⟩,Z3596⟩,⟨⟨Z644,(R Z5275 u60 60),Z644,Z644⟩,⟨(R Z1605 u127 127),Z5992,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2703 116),(R Z6936 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4562 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R Z5471 u60 60),Z971,Z971⟩,⟨Z1919,(R Z6308 u80 80),Z1919,Z1919⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7284 u40 40) u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z297,Z4971,Z297,Z297⟩,⟨(R u71 Z1161 71),(R (R Z5678 u60 60) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z3446,Z7620,Z3446,Z3446⟩⟩,⟨⟨Z484,(R Z5140 u84 84),Z484,Z484⟩,⟨Z1379,(R (R Z5814 u56 56) u60 60),Z1379,Z1379⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6795,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3671⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5308 u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,Z6968,Z2761,Z2761⟩,(R Z4127 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4650 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,Z5499,Z1046,Z1046⟩,⟨(R (R Z1974 u104 104) u110 110),Z6362,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7396,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5027 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1217 96),(R Z5710 u48 48),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2241,Z6600,Z2241,Z2241⟩,⟨Z3517,(R (R Z7723 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5173 u48 48) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1424,(R Z5838 u48 48),Z1424,Z1424⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u1 Z817 1),Z5365,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z6116,Z1757,Z1757⟩,⟨Z2821,(R (R Z7028 u40 40) u104 104),Z2821,Z2821⟩,Z4221⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4686 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,(R Z5549 u60 60),Z1079,Z1079⟩,⟨(R Z2024 u104 104),Z6408,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3323,Z7498,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z5057 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5741 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6674 u40 40) u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3568,(R (R Z7809 u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z5201 u48 48),Z599,Z599⟩,⟨Z1485,(R Z5864 u60 60),Z1485,Z1485⟩,⟨(R Z2635 u52 52),Z6892,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩,⟨⟨Z882,Z5392,Z882,Z882⟩,⟨Z1803,Z6180,Z1803,Z1803⟩,⟨(R Z2877 u127 127),(R (R (R Z7077 u40 40) u80 80) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4499 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z5429 u60 60),Z935,Z935⟩,⟨Z1894,Z6256,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R (R Z7163 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,Z4929,Z270,Z270⟩,⟨Z1129,(R Z5582 u60 60),Z1129,Z1129⟩,⟨(R (R Z2161 u46 46) u58 58),Z6480,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3415,(R (R Z7583 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5108 u48 48) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1349,(R Z5789 u48 48),Z1349,Z1349⟩,⟨Z2438,Z6751,Z2438,Z2438⟩,Z3620⟩,⟨⟨Z650,(R Z5285 u48 48),Z650,Z650⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z6002,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4582 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5479 u60 60),Z976,Z976⟩,⟨Z1923,(R Z6324 u80 80),Z1923,Z1923⟩,⟨(R u121 Z3046 121),(R Z7298 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4991 u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u71 Z1169 71),(R (R Z5688 u48 48) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2215,Z6544,Z2215,Z2215⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5151 u84 84),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1389,(R (R Z5820 u48 48) u56 56),Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z6803,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3679⟩,⟨⟨(R u71 Z745 71),(R Z5325 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨Z2770,Z6992,Z2770,Z2770⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4655 u48 48),Z88,Z88⟩,⟨Z1051,(R (R Z5506 u56 56) u60 60),Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6372,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 (R u63 Z3217 63) 64),(R (R (R Z7418 u40 40) u80 80) u104 104),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨Z334,(R Z5034 u60 60),Z334,Z334⟩,⟨(R u96 Z1228 96),(R Z5725 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2271,Z6620,Z2271,Z2271⟩,⟨Z3527,(R (R Z7754 u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5180 u56 56) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5843 u48 48),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5371 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),Z6132,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2839 63),Z7055,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4243 u56 56)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4699 u56 56),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5557 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),Z6420,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R Z5065 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5754 u48 48),Z1288,Z1288⟩,⟨(R Z2321 u61 61),(R (R Z6688 u40 40) u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,(R (R Z7834 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z618,(R Z5215 u48 48),Z618,Z618⟩,⟨(R Z1497 u94 94),Z5960,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 Z2643 116),Z6901,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3809⟩,⟨⟨Z899,(R Z5398 u48 48),Z899,Z899⟩,⟨(R Z1814 u100 100),Z6196,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2917 116),Z7085,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4342 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4364 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R Z5406 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1822,Z6212,Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7102 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4716 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5563 u56 56),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6448,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7528,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z427 65),(R Z5079 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5766 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R Z6716 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3585⟩,⟨⟨Z626,(R Z5252 u100 100),Z626,Z626⟩,⟨(R u63 Z1568 63),Z5974,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u116 Z2648 116),Z6922,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R Z5451 u56 56) u100 100),Z943,Z943⟩,⟨Z1900,(R (R Z6276 u40 40) u104 104),Z1900,Z1900⟩,⟨(R u121 Z2964 121),(R (R Z7222 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,Z4946,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5665 u48 48) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u110 110),Z6502,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3425,Z7606,Z3425,Z3425⟩⟩,⟨⟨Z472,(R (R Z5129 u84 84) u100 100),Z472,Z472⟩,⟨Z1364,(R Z5797 u48 48),Z1364,Z1364⟩,⟨(R Z2451 u127 127),(R Z6764 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩,⟨⟨Z657,(R Z5293 u48 48),Z657,Z657⟩,⟨(R u1 Z1672 1),Z6014,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6952,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4595 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z987,(R Z5486 u60 60),Z987,Z987⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6348 u80 80),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z7326,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),Z5006,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5694 u100 100),Z1182,Z1182⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,⟨Z3489,Z7672,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5163 u60 60) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1394,(R Z5826 u60 60),Z1394,Z1394⟩,⟨(R u121 Z2541 121),(R (R Z6813 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R Z754 u80 80),(R Z5353 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1734,(R (R Z6082 u40 40) u104 104),Z1734,Z1734⟩,⟨(R u126 Z2807 126),Z7013,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4180 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4666 u48 48) u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z5534,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R (R Z6384 u40 40) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5040 u48 48) u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5732 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R (R Z6636 u40 40) u104 104),Z2280,Z2280⟩,⟨Z3545,Z7765,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5188 u60 60) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1461,Z1461⟩,⟨(R u116 Z2598 116),(R (R Z6869 u40 40) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),(R Z5380 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R (R Z6150 u40 40) u104 104),Z1767,Z1767⟩,⟨Z2855,Z7067,Z2855,Z2855⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4414 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z5413 u60 60),Z915,Z915⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R (R Z7123 u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4904 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R Z5568 u48 48),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7543,Z3376,Z3376⟩⟩,⟨⟨Z436,(R (R Z5086 u60 60) u84 84),Z436,Z436⟩,⟨(R Z1336 u94 94),(R (R Z5771 u48 48) u56 56),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2401,(R Z6733 u80 80),Z2401,Z2401⟩,Z3593⟩,⟨⟨Z632,Z5263,Z632,Z632⟩,⟨(R u96 Z1582 96),Z5984,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u116 Z2693 116),Z6931,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4546 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z5458,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1909,(R Z6296 u80 80),Z1909,Z1909⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7273 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z294,(R Z4959 u48 48),Z294,Z294⟩,⟨(R u7 Z1148 7),(R Z5675 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R (R Z6514 u40 40) u104 104),Z2189,Z2189⟩,⟨Z3441,Z7614,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1373,(R Z5805 u60 60),Z1373,Z1373⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6780 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3661⟩,⟨⟨Z683,Z5298,Z683,Z683⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2745 u61 61),Z6958,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4631,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z5491 u48 48) u56 56),Z1032,Z1032⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,⟨(R Z3120 u128 128),Z7355,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5018 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5702 u56 56) u100 100),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2238,(R (R Z6582 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3503,Z7698,Z3503,Z3503⟩⟩,⟨⟨Z535,(R Z5168 u84 84),Z535,Z535⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R Z5832 u56 56),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨(R u121 Z2548 121),(R (R Z6824 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R Z5360 u56 56) u100 100),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z1746,Z6104,Z1746,Z1746⟩,⟨(R u126 Z2815 126),Z7019,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4191⟩⟩,⟨⟨⟨Z141,Z4679,Z141,Z141⟩,⟨Z1075,(R Z5544 u48 48),Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z6400,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3320,Z7493,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z5049 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R (R Z5736 u48 48) u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2289 u100 100),(R (R Z6656 u40 40) u104 104),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3563,Z7795,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z596 76),Z5198,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5858 u60 60),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,Z3787⟩,⟨⟨Z875,(R Z5388 u60 60),Z875,Z875⟩,⟨Z1787,Z6172,Z1787,Z1787⟩,⟨(R Z2873 u127 127),(R Z7073 u80 80),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4306 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4487 u48 48) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5424 u48 48),Z922,Z922⟩,⟨Z1885,Z6244,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z7134,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z267,(R Z4915 u84 84),Z267,Z267⟩,⟨(R Z1126 u94 94),Z5577,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨Z3386,Z7554,Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z5098 u84 84),Z459,Z459⟩,⟨Z1341,(R Z5781 u60 60),Z1341,Z1341⟩,⟨Z2431,Z6738,Z2431,Z2431⟩,Z3609⟩,⟨⟨Z646,(R Z5278 u48 48),Z646,Z646⟩,⟨(R u96 Z1637 96),Z5996,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6937 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4571,Z35,Z35⟩,⟨Z972,Z5473,Z972,Z972⟩,⟨Z1920,(R Z6312 u80 80),Z1920,Z1920⟩,⟨(R u57 Z3032 57),(R Z7293 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z298,(R Z4972 u48 48),Z298,Z298⟩,⟨(R u71 Z1163 71),(R (R Z5680 u48 48) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2206,Z6532,Z2206,Z2206⟩,⟨Z3451,(R (R Z7623 u40 40) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z485,(R Z5142 u84 84),Z485,Z485⟩,⟨Z1384,(R Z5817 u48 48),Z1384,Z1384⟩,⟨Z2507,Z6796,Z2507,Z2507⟩,Z3674⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5310 u56 56) u60 60),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2766,Z6976,Z2766,Z2766⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4651 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R Z5500 u56 56),Z1047,Z1047⟩,⟨(R Z1975 u110 110),Z6364,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z7398 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5029 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),(R Z5715 u60 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z3519,(R (R Z7743 u40 40) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5174 u48 48) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5839 u48 48),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6834 u40 40) u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),(R Z5366 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6120,Z1758,Z1758⟩,⟨Z2825,Z7035,Z2825,Z2825⟩,(R Z4227 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4687 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1082,Z5551,Z1082,Z1082⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨Z3324,Z7502,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5061 u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5745 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6676 u40 40) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,(R (R Z7818 u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨Z605,Z5202,Z605,Z605⟩,⟨Z1487,(R (R Z5866 u56 56) u60 60),Z1487,Z1487⟩,⟨(R Z2637 u52 52),Z6894,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3805⟩,⟨⟨Z887,(R Z5394 u56 56),Z887,Z887⟩,⟨Z1805,Z6184,Z1805,Z1805⟩,⟨(R u116 Z2905 116),(R Z7081 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4503 u56 56) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z5443 u100 100),Z938,Z938⟩,⟨Z1895,Z6260,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z286,Z4931,Z286,Z286⟩,⟨(R u7 Z1132 7),(R (R Z5584 u56 56) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6484,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3417,(R (R Z7592 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z464 u12 12),(R Z5111 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1352,Z5790,Z1352,Z1352⟩,⟨Z2440,Z6753,Z2440,Z2440⟩,Z3632⟩,⟨⟨Z651,Z5286,Z651,Z651⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6004,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6946,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4583 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,(R Z5481 u48 48),Z978,Z978⟩,⟨Z1924,(R Z6328 u80 80),Z1924,Z1924⟩,⟨(R u121 Z3047 121),(R Z7299 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4995 u48 48) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R (R Z5689 u48 48) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,Z6548,Z2216,Z2216⟩,⟨Z3469,Z7649,Z3469,Z3469⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5154 u56 56) u84 84),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1390,(R (R Z5821 u48 48) u60 60),Z1390,Z1390⟩,⟨(R u57 Z2521 57),Z6806,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩,⟨⟨(R u71 Z746 71),(R Z5333 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z6064,Z1723,Z1723⟩,⟨Z2771,(R (R Z6996 u40 40) u104 104),Z2771,Z2771⟩,(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4659 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5523 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z7428 u80 80),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5036 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1231 u84 84),Z5726,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2272 76),Z6626,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3530,Z7756,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5181 u60 60) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u96 Z1433 96),(R (R Z5844 u48 48) u56 56),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6857,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R u65 Z847 65),Z5374,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1762 u100 100),Z6136,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2840 63),Z7058,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4246 u60 60)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4703 u60 60),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1099 u54 54),(R Z5559 u48 48),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R (R Z7517 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5066 u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1302,(R Z5759 u60 60),Z1302,Z1302⟩,⟨Z2334,Z6708,Z2334,Z2334⟩,⟨Z3575,(R (R Z7843 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z620 u15 15),Z5218,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1498 u94 94),Z5962,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u116 Z2644 116),(R (R Z6912 u40 40) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3823⟩,⟨⟨Z907,(R Z5399 u48 48),Z907,Z907⟩,⟨(R Z1815 u100 100),Z6200,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7087,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4343 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4392,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u84 84),Z5408,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1827,(R (R Z6214 u40 40) u104 104),Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z7108,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4722 u56 56) u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5564 u60 60),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z6452,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,Z7539,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R Z5080 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5768 u48 48),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R (R Z6726 u40 40) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3586⟩,⟨⟨Z628,(R (R Z5255 u56 56) u100 100),Z628,Z628⟩,⟨(R (R Z1574 u15 15) u32 32),Z5976,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u116 Z2649 116),Z6923,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4535,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z5452 u60 60) u100 100),Z958,Z958⟩,⟨Z1902,Z6284,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7243 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,Z4947,Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R Z5670 u60 60) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z6504,Z2186,Z2186⟩,⟨Z3427,(R (R Z7607 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5131 u48 48) u84 84) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1367,(R Z5798 u48 48),Z1367,Z1367⟩,⟨(R Z2452 u127 127),Z6770,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3649⟩,⟨⟨Z663,(R Z5294 u48 48),Z663,Z663⟩,⟨(R u65 Z1689 65),Z6020,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6953,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4603,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z993 u52 52),(R Z5488 u48 48),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1956,Z6350,Z1956,Z1956⟩,⟨(R Z3069 u127 127),Z7329,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z5007,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u32 32),(R (R Z5696 u60 60) u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,Z6572,Z2233,Z2233⟩,⟨Z3495,Z7675,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5165 u48 48) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1396,Z5828,Z1396,Z1396⟩,⟨(R u121 Z2542 121),Z6815,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5354 u100 100),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1735,(R (R Z6084 u40 40) u104 104),Z1735,Z1735⟩,⟨(R u126 Z2809 126),Z7015,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4182 u60 60) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4667 u48 48) u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z5535 u48 48),Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6386,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,(R (R (R Z7469 u40 40) u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z5045 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R Z5733 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2281 76),Z6644,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3547,Z7767,Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5190 u56 56) u60 60) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5853,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2599 116),(R (R Z6874 u40 40) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),Z5382,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R (R Z6152 u40 40) u104 104),Z1770,Z1770⟩,⟨Z2858,(R Z7068 u80 80),Z2858,Z2858⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4415 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u84 84),(R (R Z5415 u56 56) u60 60),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1876,(R Z6236 u80 80),Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z7129,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4905 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z5569 u48 48) u56 56),Z1118,Z1118⟩,⟨(R u121 Z2128 121),Z6462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7545,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z5090 u84 84) u100 100),Z440,Z440⟩,⟨(R Z1337 u94 94),(R (R Z5772 u48 48) u60 60),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 Z2413 63),Z6734,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3594⟩,⟨⟨Z635,(R Z5266 u60 60),Z635,Z635⟩,⟨(R u96 Z1584 96),Z5986,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2694 116),(R Z6932 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4547 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5462 u60 60),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,(R Z6300 u80 80),Z1911,Z1911⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7278 u40 40) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z295,Z4962,Z295,Z295⟩,⟨(R u7 Z1149 7),(R Z5676 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R (R Z6516 u40 40) u104 104),Z2194,Z2194⟩,⟨Z3443,Z7615,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5136 u60 60) u84 84) u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,(R Z5809 u60 60),Z1376,Z1376⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R Z6788 u40 40) u80 80) u104 104),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3663⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5301 u60 60),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2752,Z6965,Z2752,Z2752⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4643 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R Z5492 u48 48) u60 60),Z1038,Z1038⟩,⟨(R (R Z1971 u104 104) u110 110),Z6358,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7378 u40 40) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5019 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1210 96),(R (R Z5703 u60 60) u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2239,(R (R Z6584 u40 40) u104 104),Z2239,Z2239⟩,⟨Z3505,(R (R Z7707 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z538,(R (R Z5170 u60 60) u84 84),Z538,Z538⟩,⟨(R u96 Z1421 96),(R Z5833 u60 60),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u121 Z2550 121),Z6828,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨Z811,(R (R Z5361 u60 60) u100 100),Z811,Z811⟩,⟨Z1755,Z6108,Z1755,Z1755⟩,⟨(R u126 Z2816 126),Z7024,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4200⟩⟩,⟨⟨⟨Z157,(R Z4683 u56 56),Z157,Z157⟩,⟨Z1076,Z5547,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6404,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5052 u60 60),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1274 121),Z5738,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨Z3564,(R (R Z7798 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5199,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1473 u61 61),(R (R Z5860 u56 56) u60 60),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,Z3789⟩,⟨⟨Z877,(R Z5390 u48 48),Z877,Z877⟩,⟨Z1788,(R Z6176 u80 80),Z1788,Z1788⟩,⟨(R Z2875 u127 127),(R Z7074 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4307 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4488 u48 48) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,Z5426,Z926,Z926⟩,⟨Z1888,Z6248,Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R (R Z4919 u60 60) u84 84),Z268,Z268⟩,⟨(R Z1127 u94 94),(R Z5578 u56 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6474 u40 40) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3388,Z7578,Z3388,Z3388⟩⟩,⟨⟨Z460,(R (R Z5100 u60 60) u84 84),Z460,Z460⟩,⟨Z1346,(R Z5784 u60 60),Z1346,Z1346⟩,⟨Z2432,(R (R Z6743 u40 40) u104 104),Z2432,Z2432⟩,Z3610⟩,⟨⟨Z647,Z5279,Z647,Z647⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5998,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6938 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4579 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5474 u48 48),Z973,Z973⟩,⟨Z1921,(R Z6316 u80 80),Z1921,Z1921⟩,⟨(R u57 Z3033 57),(R Z7294 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4975,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R (R Z5685 u60 60) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6536,Z2207,Z2207⟩,⟨Z3454,(R (R Z7624 u40 40) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z491,(R (R Z5146 u60 60) u84 84),Z491,Z491⟩,⟨Z1386,(R Z5818 u48 48),Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z6800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3675⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5320 u48 48),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z6054,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2767,Z6986,Z2767,Z2767⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4652 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R Z5501 u60 60),Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u110 110),Z6368,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R (R (R Z7406 u40 40) u80 80) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),Z5031,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1223 96),Z5719,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2244,(R (R Z6610 u40 40) u104 104),Z2244,Z2244⟩,⟨Z3521,(R (R Z7749 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5175 u48 48) u56 56) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u96 Z1427 96),(R (R Z5840 u48 48) u56 56),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6840,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3741⟩,⟨⟨(R u65 Z840 65),Z5367,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z6122,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2836 63),(R (R Z7048 u40 40) u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4235⟩⟩,⟨⟨⟨Z164,(R Z4688 u60 60),Z164,Z164⟩,⟨Z1088,(R Z5552 u48 48),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6416,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,Z7506,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R Z5063 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5748 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6678 u40 40) u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,(R (R Z7823 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z606,Z5203,Z606,Z606⟩,⟨(R Z1495 u94 94),(R (R Z5869 u56 56) u60 60),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u116 Z2640 116),(R (R Z6896 u40 40) u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3806⟩,⟨⟨Z895,(R Z5395 u60 60),Z895,Z895⟩,⟨Z1808,Z6188,Z1808,Z1808⟩,⟨Z2908,Z7082,Z2908,Z2908⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4506 u60 60) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5445 u100 100),Z940,Z940⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z7207,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,Z4932,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5656 u48 48) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z6492,Z2166,Z2166⟩,⟨Z3418,Z7596,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5113 u60 60) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,Z5792,Z1358,Z1358⟩,⟨(R Z2448 u127 127),Z6757,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3642⟩,⟨⟨Z652,Z5288,Z652,Z652⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6008,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6947,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4584 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z981,Z5482,Z981,Z981⟩,⟨Z1931,(R (R (R Z6330 u40 40) u80 80) u104 104),Z1931,Z1931⟩,⟨(R u121 Z3048 121),(R Z7300 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5000 u60 60) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5690 u48 48) u56 56) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,(R (R Z6550 u40 40) u104 104),Z2220,Z2220⟩,⟨Z3470,Z7654,Z3470,Z3470⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5155 u60 60) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1391,Z5823,Z1391,Z1391⟩,⟨(R u57 Z2522 57),Z6807,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3708⟩,⟨⟨(R u71 Z748 71),Z5336,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,Z6068,Z1724,Z1724⟩,⟨(R u126 Z2800 126),Z6998,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4662 u48 48) u56 56),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,(R (R Z5525 u48 48) u100 100),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z6376,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (R (R Z7439 u40 40) u80 80) u104 104),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5037 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5727,Z1235,Z1235⟩,⟨Z2274,Z6628,Z2274,Z2274⟩,⟨Z3531,(R (R Z7759 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5184 u56 56) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1436 76),(R (R Z5845 u48 48) u60 60),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u116 Z2587 116),(R (R Z6858 u40 40) u104 104),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3776⟩,⟨⟨(R u65 Z849 65),(R Z5375 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨(R u63 Z2842 63),Z7059,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4247 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z4704 u60 60),Z194,Z194⟩,⟨(R (R Z1100 u30 30) u54 54),Z5560,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z6428,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,Z7523,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),(R Z5069 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5761 u48 48),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,Z3577⟩,⟨⟨(R Z621 u15 15),(R Z5220 u60 60),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,Z5964,Z1553,Z1553⟩,⟨(R u116 Z2645 116),Z6918,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3830⟩,⟨⟨Z908,(R (R Z5400 u48 48) u56 56),Z908,Z908⟩,⟨(R Z1816 u100 100),Z6202,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2945 57),(R (R Z7090 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4356⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32015 ok32015)
