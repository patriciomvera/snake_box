import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s13318 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1044936278015803404) (lf 155653) (lf 155653)) (lf 1153027619828400288) (lf 2105565) (lf 9150620983040286703660)) (node (lf 1220741) (lf 48934106488855) (lf 3211615) (lf 6443040826)) (node (lf 12886220956) (lf 15504007331) (lf 8043600157037493141532) (lf 1117010363385823304)) (node (lf 385067) (lf 1941739) (lf 954868679756480552) (lf 137998642298900))) (node (node (node (lf 4630683653) (lf 7969741127546529169444) (lf 4630683653) (lf 4630683653)) (lf 1026937276495052932) (lf 3244301) (lf 7896071254737473241142)) (node (lf 14563860629) (lf 66526426865737) (lf 3375473) (lf 954868679756546112)) (node (lf 11611185285) (lf 65428391780391) (lf 8043645193033766928412) (lf 136347495825480)) (node (lf 1466419) (lf 679987) (lf 119854284357672) (lf 137999447474208))) (node (node (node (lf 79791760605864921497911300) (lf 101166479032362) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1486246156182241290) (lf 3178785) (lf 954863183003811894)) (node (lf 50031738724379) (lf 1810525) (lf 3375485) (lf 963875879816708160)) (node (lf 26940786663433) (lf 57731273269289) (lf 8486457122796149047324) (lf 9150639019429028773972)) (node (lf 11437512780695877238806) (lf 991351) (lf 8412535047308448284716) (lf 138000521347120))) (node (node (node (lf 3288473609) (lf 1044953873154637912) (lf 3288473609) (lf 3288473609)) (lf 14430134419) (lf 3211591) (lf 1026920778115612726)) (node (lf 88521223397517) (lf 53332690001951) (lf 954848888546983964) (lf 8634112159970596012096)) (node (lf 1417261) (lf 16644907236) (lf 94565516541992) (lf 1035953266137808996)) (node (lf 4094124061) (lf 1693419988264583256) (lf 8412580083304722071596) (lf 7969786148149640167432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044936278552674324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 14161584323) (lf 17249018049) (lf 100060390441014)) (node (lf 14295474325) (lf 118761685926038) (lf 3490145) (lf 136347495497786)) (node (lf 11476967587) (lf 107598678076773038304280644) (lf 864776894657544220) (lf 126450683084872)) (node (lf 35737416622121) (lf 1941677) (lf 1053947873035026472) (lf 137998776516630))) (node (node (node (lf 13221568645) (lf 1044936279626416164) (lf 13221568645) (lf 13221568645)) (lf 48933166964805) (lf 3260687) (lf 8486367065097252634678)) (node (lf 10805747849) (lf 136903762043093) (lf 3482023) (lf 1026926274868215872)) (node (lf 1026915284114751620) (lf 135255501365474) (lf 8633941003393546321948) (lf 8486466160781729382484)) (node (lf 1466515) (lf 2023635) (lf 1117018059967332392) (lf 137999716040740))) (node (node (node (lf 352267) (lf 972878686393663536) (lf 352267) (lf 352267)) (lf 1613965) (lf 3309863) (lf 9150539923744552026166)) (node (lf 10470252690) (lf 6510321749) (lf 3473789) (lf 981890278326222912)) (node (lf 57727112224777) (lf 66527500738633) (lf 981870487116922908) (lf 9150621006130030886998)) (node (lf 1107986675685179542) (lf 974903) (lf 864785690750566444) (lf 138001863524420))) (node (node (node (lf 1812111379) (lf 127555697754216) (lf 1812111379) (lf 1812111379)) (lf 48933972254741) (lf 3195211) (lf 954868679756480570)) (node (lf 990879889489035404) (lf 1585320401457348696) (lf 774704901707366428) (lf 1116998268758130752)) (node (lf 33538124898341) (lf 137454793089250) (lf 954863182198259752) (lf 1117018059967430756)) (node (lf 4362559543) (lf 1153058410315186360) (lf 954857684640268332) (lf 1044936277747367944)))) (node (node (node (node (lf 1597587) (lf 1044936278686892054) (lf 1597587) (lf 1597587)) (lf 55531042054213) (lf 3482023) (lf 100062001053750)) (node (lf 10256777031044682629126) (lf 53332287348821) (lf 3457381) (lf 116555749425210)) (node (lf 12013854883) (lf 130307766132901) (lf 981870486714007580) (lf 1053967664244621384)) (node (lf 62126769446953) (lf 7584211047) (lf 126450682888232) (lf 138001058578458))) (node (node (node (lf 13221798021) (lf 7969786164642314584102) (lf 13221798021) (lf 13221798021)) (lf 48933166964745) (lf 3211543) (lf 954863182198407222)) (node (lf 14564139157) (lf 136354006221012) (lf 3375481) (lf 7896161332227578953792)) (node (lf 88859811120685952352403462) (lf 62129454243941) (lf 981870486714122268) (lf 981901273442500692)) (node (lf 12349489316) (lf 1859795) (lf 1117021358502264872) (lf 137999850127398))) (node (node (node (lf 9887652990688889487364) (lf 972885284000301124) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 6107603027) (lf 3457325) (lf 981884780768084022)) (node (lf 1286173) (lf 1810651) (lf 864785690750451719) (lf 981890279399964736)) (node (lf 90067113590792198824411146) (lf 66528037642281) (lf 85769423945756) (lf 8634112174264247173210)) (node (lf 16711622839) (lf 16712130775) (lf 1026915279751823404) (lf 16845094986))) (node (node (node (lf 12013756563) (lf 1044953867785797702) (lf 12013756563) (lf 12013756563)) (lf 102762974726248130400518164) (lf 3473749) (lf 1026926274868150330)) (node (lf 253979) (lf 6913040483) (lf 774704904257503260) (lf 1026937269984591944)) (node (lf 90673421238059478307651620) (lf 1941613) (lf 1053942375476805672) (lf 16845283422)) (node (lf 1581121) (lf 2056427) (lf 94565516771372) (lf 8560172030501967134728)))) (node (node (node (node (lf 1409359877) (lf 1044936278955327514) (lf 1409359877) (lf 1409359877)) (lf 125908377182403) (lf 3227913) (lf 100063074795574)) (node (lf 117659959222418) (lf 66526963769431) (lf 3391851) (lf 119854284357690)) (node (lf 10773096719422698307588) (lf 1062975421309026468) (lf 85769423634460) (lf 126451354222664)) (node (lf 12886352044) (lf 13577312605488510992432) (lf 1053958868151468072) (lf 137999044952090))) (node (node (node (lf 581639) (lf 972878685722574886) (lf 581639) (lf 581639)) (lf 57729259970569) (lf 3162395) (lf 1026920777310076982)) (node (lf 972878685320429716) (lf 50033349713947) (lf 3473785) (lf 8634031095177303195712)) (node (lf 126456052375714) (lf 62129454243913) (lf 1116978477548503068) (lf 116555749523540)) (node (lf 12349374612) (lf 991349) (lf 819749695013699628) (lf 138000118562858))) (node (node (node (lf 9961448981879765155846) (lf 12348932166) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 14295916739) (lf 3350935) (lf 1026920777310273590)) (node (lf 33537051025429) (lf 1810589) (lf 963875879145439243) (lf 105560633245760)) (node (lf 128654404575394) (lf 136355080093924) (lf 1053928082228723740) (lf 126451354222688)) (node (lf 2039993) (lf 16577650871) (lf 7822284272944942678060) (lf 7969732104954111623176))) (node (node (lf 14295408787) (lf 990910679573102740) (lf 3277145) (lf 1116998268757737530)) (node (lf 1318945) (lf 15369789635) (lf 819740897981153308) (lf 981902372551442504)) (node (lf 97318390243469) (lf 7584194661) (lf 4832313384) (lf 1130500272888872972)) (node (lf 106115221553312) (lf 761917) (lf 9150539918246993887276) (lf 828743704692031500))))) (node (node (node (node (node (lf 286739) (lf 828747003763834900) (lf 286739) (lf 286739)) (lf 4765294659) (lf 140754267504860) (lf 9150638997438796218412)) (node (lf 14295408773) (lf 52232641372183) (lf 3375457) (lf 125351037042746)) (node (lf 1335331) (lf 15772442819) (lf 819740900531290140) (lf 119853210615880)) (node (lf 385063) (lf 15906726061) (lf 981890277923356712) (lf 1130496975025029142))) (node (node (node (lf 9463472261) (lf 828759099465662500) (lf 9463472261) (lf 9463472261)) (lf 56630687899719) (lf 3162383) (lf 8043645207327418089526)) (node (lf 10805764233) (lf 66526963769417) (lf 3408241) (lf 963875879145504832)) (node (lf 15369347237) (lf 61029808136231) (lf 864776896805077020) (lf 8043744303011894837332)) (node (lf 3959873587) (lf 13651122103079349665842) (lf 7516979240) (lf 137999447605280))) (node (node (node (lf 1122436) (lf 1044936280029069354) (lf 1122436) (lf 1122436)) (lf 12175328519691862294538) (lf 3244321) (lf 8412670160794827784246)) (node (lf 85232590831888008332066826) (lf 6510321755) (lf 3391869) (lf 8412679173491640680512)) (node (lf 57727649128487) (lf 66528037642341) (lf 8634031075386093895708) (lf 1053959967663194198)) (node (lf 828762948696850582) (lf 8121147479) (lf 8633895976193365557292) (lf 16845832286))) (node (node (node (lf 3288604689) (lf 118759604731992) (lf 3288604689) (lf 3288604689)) (lf 14698569923) (lf 3227975) (lf 9150620988537844842550)) (node (lf 88521223348365) (lf 6376087639) (lf 85768349745180) (lf 9150620994035402981440)) (node (lf 26941055131685) (lf 1925227) (lf 100059450884136) (lf 9150621013826612281444)) (node (lf 4362575917) (lf 1693419988130267224) (lf 8486367059599694495788) (lf 882806691161735176)))) (node (node (node (node (lf 1204357) (lf 8560262109091584475156) (lf 1204357) (lf 1204357)) (lf 15235326147) (lf 17249009856) (lf 954863182198292534)) (node (lf 14295408773) (lf 135254427492502) (lf 3514795) (lf 963886874261880890)) (node (lf 12013838499) (lf 107598678076773038304280612) (lf 85766739279900) (lf 128649974775880)) (node (lf 35737416605737) (lf 62129856929895) (lf 105560632983592) (lf 1130493676758532122))) (node (node (node (lf 11074117765) (lf 101166076510244) (lf 11074117765) (lf 11074117765)) (lf 57729259987013) (lf 3293455) (lf 8633941017687197483062)) (node (lf 12416458901) (lf 14564384981) (lf 3359091) (lf 1053947873035092032)) (node (lf 56628540153895) (lf 1108013067185963174) (lf 864776897878818844) (lf 8634040113371674230868)) (node (lf 12282388643) (lf 2023603) (lf 126451354222632) (lf 1130496976098770982))) (node (node (node (lf 614411) (lf 101166881685552) (lf 614411) (lf 614411)) (lf 129757137633420) (lf 3195179) (lf 963870382258569270)) (node (lf 14631010459) (lf 6510321693) (lf 3506557) (lf 8412697187890150195264)) (node (lf 57727649128457) (lf 66527500738601) (lf 1026906483659112476) (lf 1117010363386036310)) (node (lf 1107986125593821334) (lf 7986798679) (lf 94562832302124) (lf 16844931142))) (node (node (node (lf 10134659219) (lf 972885277557702724) (lf 10134659219) (lf 10134659219)) (lf 102762974726248130400632900) (lf 3375445) (lf 963875879145439290)) (node (lf 2214846491) (lf 12986944728738600517664) (lf 7084324429206577840156) (lf 963886874261880904)) (node (lf 33538393350181) (lf 137454793089194) (lf 981884780365135912) (lf 9150639029324633423974)) (node (lf 532539) (lf 1153058410315055288) (lf 963864884029227052) (lf 101164197462024)))) (node (node (node (node (lf 1597603) (lf 8560262110191096102934) (lf 1597603) (lf 1597603)) (lf 11953868501719538221060) (lf 3514795) (lf 1026920777309962294)) (node (lf 14429642899) (lf 48934106603593) (lf 3539301) (lf 1026940568519524410)) (node (lf 15235080355) (lf 128108474179749) (lf 85768349892636) (lf 125351842578504)) (node (lf 91880723694654925561987088) (lf 7449960551) (lf 7516782632) (lf 137999044624410))) (node (node (node (lf 73735) (lf 882806693175001126) (lf 73735) (lf 73735)) (lf 57729259986953) (lf 3227927) (lf 963870381587365942)) (node (lf 14563942537) (lf 1794139) (lf 3408249) (lf 8043735284817523802176)) (node (lf 127005875298467) (lf 66527500755045) (lf 85768350007324) (lf 1026937269984690260)) (node (lf 12349489300) (lf 1859763) (lf 136347495825448) (lf 137999850258470))) (node (node (node (lf 10537246853) (lf 1044942878038360132) (lf 10537246853) (lf 10537246853)) (lf 6107619411) (lf 3522861) (lf 8412697182392592056374)) (node (lf 18143888236565) (lf 14832853149) (lf 864785690750451723) (lf 9150566950839874437184)) (node (lf 90068884532267569981440010) (lf 62129453998121) (lf 1116978477548699676) (lf 1035947768579670106)) (node (lf 16711622839) (lf 16712130743) (lf 94565516656684) (lf 16845226058))) (node (node (lf 1220629) (lf 990910679573217476) (lf 3490133) (lf 1035933474257109050)) (node (lf 253975) (lf 7181475939) (lf 8486276978811053899804) (lf 1053958868151468104)) (node (lf 97318390292645) (lf 7584194667) (lf 100063074762792) (lf 138001058430984)) (node (lf 4362575921) (lf 2056411) (lf 1116987273641525292) (lf 972852292208869384)))) (node (node (node (node (lf 2483101701) (lf 828753601639006240) (lf 2483101701) (lf 2483101701)) (lf 15369674949) (lf 3326217) (lf 1116992771199549494)) (node (lf 10805764245) (lf 66526426882121) (lf 3441003) (lf 7516979258)) (node (lf 11611185315) (lf 1062977070777794724) (lf 864776895194464284) (lf 1117019159478976584)) (node (lf 1450156) (lf 1657386792527921200) (lf 116555749425192) (lf 1130496975696117792))) (node (node (node (lf 40134926016521) (lf 101166210596902) (lf 40134926016521) (lf 40134926016521)) (lf 57730333745161) (lf 3195163) (lf 1053942375476953142)) (node (lf 972878684649324680) (lf 12765570287955625000986) (lf 3506553) (lf 954868681635692608)) (node (lf 26940786663461) (lf 62129454243881) (lf 8043735265026314502172) (lf 1117009263874277460)) (node (lf 1499191) (lf 958565) (lf 7822239236948668891180) (lf 138000118693930))) (node (node (node (lf 1140957193) (lf 12348801098) (lf 1140957193) (lf 1140957193)) (lf 14295916691) (lf 3547567) (lf 100063075106870)) (node (lf 18143888187405) (lf 53332690034775) (lf 774704900767809564) (lf 1116998268757999680)) (node (lf 15704883371) (lf 15638249700) (lf 9150638988642703196188) (lf 1117019159478976608)) (node (lf 3959775259) (lf 2039929) (lf 7896071249239915102252) (lf 828753600028393480))) (node (node (lf 14295408787) (lf 1761367) (lf 3342681) (lf 116553870278714)) (node (lf 53330676293661) (lf 15369789603) (lf 7084369465202851627036) (lf 117654187327560)) (node (lf 1062946280693907620) (lf 7584194605) (lf 119852807700520) (lf 137998105133068)) (node (lf 140750441873584) (lf 1711431637323710524) (lf 9150548925446248644652) (lf 828747003226963980))))) (node (node (node (node (node (lf 548883) (lf 828750302298767380) (lf 548883) (lf 548883)) (lf 5033730115) (lf 909407) (lf 1116987273641852972)) (node (lf 1745045) (lf 103367511432038939215151174) (lf 3408225) (lf 128649974579258)) (node (lf 2886000675) (lf 15772442787) (lf 8412535038512355262492) (lf 1026940568519524424)) (node (lf 909359) (lf 1941733) (lf 105559559241768) (lf 137998776221718))) (node (node (node (lf 10000343173) (lf 7969786163542802956324) (lf 10000343173) (lf 10000343173)) (lf 12027664485213765386246) (lf 3211535) (lf 864791190456238134)) (node (lf 14563942551) (lf 12691792317210438565960) (lf 3441009) (lf 981890277923422272)) (node (lf 125905692565637) (lf 108203214782563847118798886) (lf 8412580074508629049372) (lf 963886874932985940)) (node (lf 1499315) (lf 2056439) (lf 1035953265466703912) (lf 1130494776941264932))) (node (node (node (lf 106507) (lf 101166479163434) (lf 106507) (lf 106507)) (lf 1810629) (lf 3178789) (lf 8634031089679745056822)) (node (lf 85232590957989897477251082) (lf 6241869909) (lf 3416479) (lf 8634040102376557953088)) (node (lf 57727112241161) (lf 62129454227529) (lf 954848890426392604) (lf 117655261151318)) (node (lf 1107986675685277862) (lf 8121147447) (lf 819749697698054188) (lf 138004280049768))) (node (node (node (lf 1204243) (lf 127555697705054) (lf 1204243) (lf 1204243)) (lf 14698569875) (lf 3260743) (lf 1053942375879884854)) (node (lf 990879889489084564) (lf 12913153249393756520478) (lf 1053928081825529884) (lf 1053947873438023744)) (node (lf 33538393350187) (lf 61030076604459) (lf 864791188308672552) (lf 1053967664647323748)) (node (lf 4362575901) (lf 136905775456473) (lf 8633941012189639344172) (lf 101164197134344)))) (node (node (node (node (lf 1597573) (lf 8560009908611962896406) (lf 1597573) (lf 1597573)) (lf 124258908405955) (lf 3260675) (lf 963870381587251254)) (node (lf 1237015) (lf 135254360342678) (lf 3391845) (lf 116554675683386)) (node (lf 15235063971) (lf 107598678076773038304034852) (lf 954848888547131420) (lf 7516979272)) (node (lf 62125695672361) (lf 7584211051) (lf 116553870278696) (lf 1130494776270176282))) (node (node (node (lf 11074183301) (lf 828755801064947750) (lf 11074183301) (lf 11074183301)) (lf 40136939708425) (lf 3227925) (lf 864791191529979958)) (node (lf 14563942549) (lf 16711885015) (lf 3391859) (lf 105560633049152)) (node (lf 88858040197222780681601030) (lf 135255434215590) (lf 954848888547246108) (lf 963886876006727764)) (node (lf 12282388627) (lf 2056419) (lf 1117019159478976552) (lf 138001058676774))) (node (node (node (lf 80999653353768227677749252) (lf 1044936280431722544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1728595) (lf 3391789) (lf 8412679167994082541622)) (node (lf 119857237680274) (lf 6241820701) (lf 3359103) (lf 8486484164185122619456)) (node (lf 1400875) (lf 57731139051561) (lf 1035913683048071196) (lf 1026940568519573594)) (node (lf 12953526455) (lf 7986798647) (lf 954857684640153644) (lf 16845094982))) (node (node (node (lf 14161191059) (lf 1044942872669372484) (lf 14161191059) (lf 14161191059)) (lf 102762974726248130400632852) (lf 3391829) (lf 981890277923356730)) (node (lf 2214846487) (lf 1585320401323098144) (lf 774704902646890524) (lf 981901273039798344)) (node (lf 26941055082509) (lf 1126029664987136170) (lf 100062001020968) (lf 1117019159479058534)) (node (lf 532535) (lf 1121531562716496056) (lf 94564443029548) (lf 882780298453483528)))) (node (node (node (node (lf 106663500726404) (lf 828750302701420570) (lf 106663500726404) (lf 106663500726404)) (lf 14295802051) (lf 3178761) (lf 1035927976698921014)) (node (lf 14429905047) (lf 66526426882133) (lf 3457383) (lf 1035947767908483130)) (node (lf 1351717) (lf 1062977070778040516) (lf 1026906483658801180) (lf 1117018059967332424)) (node (lf 91882494582086001678942224) (lf 61030076833839) (lf 136347495497768) (lf 137999044657178))) (node (node (node (lf 188423) (lf 101166210400294) (lf 188423) (lf 188423)) (lf 57730333745221) (lf 3277079) (lf 981884780365283382)) (node (lf 14564139169) (lf 51133398212635) (lf 3424633) (lf 954868680561950784)) (node (lf 12215181474) (lf 57731273498665) (lf 1026906483658915868) (lf 1035944469373648980)) (node (lf 101167016476820) (lf 1728691) (lf 819749694074175532) (lf 138000118366250))) (node (node (node (lf 11611119757) (lf 118759604551750) (lf 11611119757) (lf 11611119757)) (lf 14430150867) (lf 3178801) (lf 981884781841825846)) (node (lf 18143888236557) (lf 1810645) (lf 954868679756480519) (lf 1026926274868412480)) (node (lf 129204227498147) (lf 66527500509225) (lf 8634103132980131954716) (lf 1053962167089184858)) (node (lf 1581241) (lf 16577781975) (lf 1116987273641410604) (lf 16845226078))) (node (node (lf 10182981046450943836164) (lf 990910679573217428) (lf 3359063) (lf 1053947873035026490)) (node (lf 6375596055) (lf 15504023779) (lf 8633850931400998748188) (lf 116555749425224)) (node (lf 97318390292621) (lf 7315742821) (lf 1116992771199516712) (lf 1130488178260787212)) (node (lf 106115288670369) (lf 893021) (lf 7896161321232462676012) (lf 1044909887320539144)))) (node (node (node (node (lf 4630585349) (lf 1044936279357980704) (lf 4630585349) (lf 4630585349)) (lf 14295801989) (lf 3178765) (lf 864791188845625398)) (node (lf 10134659209) (lf 53332287332425) (lf 3457387) (lf 1117019159478976570)) (node (lf 125905692565667) (lf 1892455) (lf 7822284264148849655836) (lf 128650377510984)) (node (lf 1573041) (lf 974931) (lf 1053959967663112232) (lf 1130500274231050272))) (node (node (node (lf 9740061023700435124228) (lf 1044936279760633894) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 58829979607107) (lf 3244315) (lf 100063074910262)) (node (lf 972878685320429704) (lf 137453719216338) (lf 3187075) (lf 9150539929242110165056)) (node (lf 22542605918217) (lf 66527500755017) (lf 954848889352650780) (lf 1026937270790029396)) (node (lf 3691405351) (lf 958549) (lf 8043600165833586163756) (lf 138001058758704))) (node (node (node (lf 2214731789) (lf 127555697705034) (lf 2214731789) (lf 2214731789)) (lf 14698602707) (lf 3195205) (lf 1116992771199860790)) (node (lf 33537319477269) (lf 6510338139) (lf 819740897712603164) (lf 8634103152771341254720)) (node (lf 128654404575394) (lf 136355080093924) (lf 864785690750451752) (lf 1117021358502264928)) (node (lf 4362575931) (lf 13872496543863466164312) (lf 8043645201829859950636) (lf 7969741112153366380552))) (node (node (lf 1286293) (lf 52232775721031) (lf 3359067) (lf 117653516124218)) (node (lf 10625612834976808796176) (lf 15772475619) (lf 819740898920677404) (lf 1053959967663112264)) (node (lf 1062946280693858444) (lf 7315693613) (lf 7516667944) (lf 137998105296908)) (node (lf 140750441873568) (lf 2105595) (lf 981879284283686956) (lf 828750301761896460))))) (node (node (node (node (node (lf 548899) (lf 828753600833699860) (lf 548899) (lf 548899)) (lf 5033746499) (lf 210014640652382) (lf 864791188308705334)) (node (lf 10537312389) (lf 135254427492562) (lf 3440993) (lf 7516782650)) (node (lf 11208532131) (lf 1876069) (lf 819740901605031964) (lf 125351037239368)) (node (lf 1450033) (lf 15906676909) (lf 1026926274868150312) (lf 137998776385558))) (node (node (node (lf 11074084997) (lf 101166076182564) (lf 11074084997) (lf 11074084997)) (lf 12027736550504384708614) (lf 3244303) (lf 8412580088802280210486)) (node (lf 14563860617) (lf 12691900407449987498056) (lf 3457393) (lf 105559559307328)) (node (lf 15369281669) (lf 128108608643239) (lf 8486367050803601473564) (lf 8412679184486756958292)) (node (lf 1466531) (lf 2023651) (lf 125351842578472) (lf 137999715909668))) (node (node (node (lf 221195) (lf 101166881488944) (lf 221195) (lf 221195)) (lf 1941701) (lf 3227943) (lf 954863184077553718)) (node (lf 85232590957989897410068490) (lf 6241869853) (lf 3441021) (lf 963875880890449984)) (node (lf 26940786647049) (lf 62129454227497) (lf 9150539909450900865052) (lf 1117010363385905238)) (node (lf 1107986675685277846) (lf 974935) (lf 9150404810258172526636) (lf 12348989550))) (node (node (node (lf 1543675923) (lf 12348932190) (lf 1543675923) (lf 1543675923)) (lf 51133264076869) (lf 3342663) (lf 105557948629050)) (node (lf 990878240020267148) (lf 53332690018337) (lf 6715389547731715719196) (lf 9150639008433912496192)) (node (lf 26941055131661) (lf 13355938164705535475754) (lf 100060390408232) (lf 9150639028225121796196)) (node (lf 4094009373) (lf 141303956185305) (lf 864785693971841068) (lf 972878683709308936)))) (node (node (node (node (lf 1335443) (lf 828753600967917590) (lf 1335443) (lf 1335443)) (lf 1613893) (lf 3318163) (lf 981884780365168694)) (node (lf 10256632915856606773254) (lf 1777753) (lf 3424613) (lf 1053958868151468090)) (node (lf 11476983971) (lf 128108474425509) (lf 963856087936090140) (lf 136347495694408)) (node (lf 62126769446957) (lf 62129856929839) (lf 125351037042728) (lf 1130496975293464602))) (node (node (node (lf 13221666949) (lf 828759099599880230) (lf 13221666949) (lf 13221666949)) (lf 57730333745223) (lf 3162391) (lf 9150449851752004452406)) (node (lf 14563844233) (lf 16711885013) (lf 3252619) (lf 1116998268757803072)) (node (lf 88859811084653856798556166) (lf 1908841) (lf 963856087936204828) (lf 9150548947436481200212)) (node (lf 12013838485) (lf 2056371) (lf 128650377510952) (lf 137999849963558))) (node (node (node (lf 9887580933094851559428) (lf 107764488126532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 5839167571) (lf 3440941) (lf 963870383332311094)) (node (lf 14631002258) (lf 14832853205) (lf 3383707) (lf 8634058116775067467840)) (node (lf 58827831877675) (lf 66528037642313) (lf 1053928081825988636) (lf 119854284406874)) (node (lf 1515703) (lf 16712130791) (lf 94564442914860) (lf 16845226054))) (node (node (node (lf 10403111059) (lf 8560262135479863541828) (lf 10403111059) (lf 10403111059)) (lf 102762974726246480931749908) (lf 3424597) (lf 105559559241786)) (node (lf 6375612447) (lf 1859683) (lf 7822194192156302082076) (lf 116554675683400)) (node (lf 59926672416805) (lf 137454725906602) (lf 1026920777309929512) (lf 1117021358502314090)) (node (lf 483383) (lf 1153058409375531192) (lf 1026915279751938092) (lf 7969876220142187741192)))) (node (node (node (node (lf 872488965) (lf 828753601236353050) (lf 872488965) (lf 872488965)) (lf 15369543875) (lf 3211529) (lf 1053942375476838454)) (node (lf 118209782145171) (lf 53332287348809) (lf 3359083) (lf 1053962166686400570)) (node (lf 55528357437477) (lf 1062977070778040484) (lf 1053928081825677340) (lf 1053968763756265544)) (node (lf 91882494649641645491159056) (lf 1657386792662171752) (lf 116554675683368) (lf 137999044821018))) (node (node (node (lf 319495) (lf 101166210433062) (lf 319495) (lf 319495)) (lf 48933166948361) (lf 3326231) (lf 100062001168438)) (node (lf 828750302433935496) (lf 52232909840411) (lf 3449251) (lf 8412670166292385923136)) (node (lf 15436406946) (lf 66528037642343) (lf 85769423749148) (lf 1053958868151566420)) (node (lf 11946721428) (lf 1126035161941164210) (lf 7084369473998944649260) (lf 138000118399018))) (node (node (node (lf 94568470126724) (lf 127555697705030) (lf 94568470126724) (lf 94568470126724)) (lf 14698586323) (lf 3359031) (lf 9150566945342316298294)) (node (lf 15944730714125) (lf 14832803997) (lf 954868679756480523) (lf 1053947873035288640)) (node (lf 11544125602) (lf 136904835916005) (lf 9150620974244193681436) (lf 9150639022727563657306)) (node (lf 16711688377) (lf 16577781943) (lf 864785691287486508) (lf 828752500516749320))) (node (node (lf 1220755) (lf 990909030104334484) (lf 3178841) (lf 105560632983610)) (node (lf 778271) (lf 15772459235) (lf 774704905331245084) (lf 1117009263874179144)) (node (lf 95119232770189) (lf 7315742765) (lf 105557411708968) (lf 1130494775330652172)) (node (lf 141300197630113) (lf 892989) (lf 954857685445673004) (lf 8560262102494514708488)))) (node (node (node (node (lf 1409392645) (lf 828753601907441700) (lf 1409392645) (lf 1409392645)) (lf 15369543813) (lf 3195149) (lf 7822284278442500816950)) (node (lf 12416376981) (lf 66526963769429) (lf 3285391) (lf 1117021358502264890)) (node (lf 15369281699) (lf 61029808365607) (lf 7896071240443822080028) (lf 1117021358502264904)) (node (lf 12886352044) (lf 811091) (lf 119853210615848) (lf 137999447310368))) (node (node (node (lf 9740205138888510980100) (lf 101166210727974) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1486237360089219082) (lf 3277083) (lf 1116992771199664182)) (node (lf 972878685320413320) (lf 1126020867820241050) (lf 3219847) (lf 8043744292016778559552)) (node (lf 57727112241189) (lf 66527500754985) (lf 8412670146501176623132) (lf 9150621005030519259220)) (node (lf 3691307031) (lf 2023543) (lf 819749696624312364) (lf 138000521216048))) (node (node (node (lf 2214731785) (lf 118759604600920) (lf 2214731785) (lf 2214731785)) (lf 14430134467) (lf 3162439) (lf 8634103147273783115830)) (node (lf 33537319477261) (lf 6510338135) (lf 864776894657396764) (lf 1026926275673751616)) (node (lf 15704875170) (lf 16644907238) (lf 981879282806915112) (lf 136347495825504)) (node (lf 4094124077) (lf 1693419988264583272) (lf 864785692898099244) (lf 828759097586614280))) (node (node (lf 14295474325) (lf 52232775720983) (lf 3391835) (lf 119852807815226)) (node (lf 12953329821) (lf 15504007363) (lf 7822239228152575868956) (lf 117655261069384)) (node (lf 401455) (lf 15906726117) (lf 105557948629032) (lf 137998105427980)) (node (lf 140750441808032) (lf 2105581) (lf 1116987273641721900) (lf 828753600296828940))))))
set_option maxRecDepth 524288 in
private def p13318 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f340824001803603c40238033032600040bc817f00b2109425f8469089610ec00381db018e0314002800300d203440a8816102ce058c02041058f021dfc3d4802d00ad01060238243119e101402b8781005a1ea200dc8dd000205e43dd80f1008e00cc0c9817f00b2109425f8469080a090a000c0f10326011c019818300b2108c21284bd097e105421d801b000e0fcc1f881db0d2e000425387b2800303c4023800703b6031c0008033028200f200dc19701e2060c020801b0f9a1eea020c19307e204b200dc0f1008e00cc0c18059084a12fc225843b084612f420a81930036076c1d283ad065a0414003804707e60fc434b80c7018a1a54001806901a20e4c0a88781008205840b3802f00ae1dfa00dc0f1008e00cc0c180590326056c00d87aa82b703c40c183a5075a0cb400383f307e2056c1918131857204c20adc007008e00cc02c8425097e11a40f987d2825b057c0ad810302c204b20c9c105056904b6023803300b2109c2578447000e05040c9812d0376233215cc38d0ea10ad646b87c082630fcc1f8875507261d4a082c0f111ba04c40bc8047006604140c08059084a12fc234813102f2090a082c13102f20604023803300b2109425f84690876001c08281db018e001411f88e282df01640b784248487001c02387d50f721f441038242847b0a0c04841f3840e08fa082c405020904c60c188dd075a0e94196819701e2011c0198059084e12bc223800707e60fc40f983230d2a076c0f784050f7222cc09841f381e2011c0198059084a12fc234844b0876001c3ea810511c608f411f41bd897e11a20cbc7b1080a1eca0cac7ab11921dda0b7c4bf08d208fa0aec059115a02420a9c79f0f221e1208cc7bb11921dfa00dc423097a11141f8815b02be058408181090f4a006c0a38118825f00cc191813d025d041621184bd082a1eec0bc87b311a62342003c8e5000e017c03087a10f7e07d43e1400791ca1f4447287d5008e00cc078818500b2109425f843b089611a4003817911b21ee2003c8e50faa011c0788033030a016421284bf08961ec400387b906ca076c0828152800f23943d887d5008e03c4019818500b20ad415c841d0f7e05040ae8059084a12fc234838d07220904003812e82bb061402c8427095e111c21184bd08aa1dc41f88197032a07cc0b0815d02060424097812d0f4e0c8418f81bd02de220220ec423097a1074472804707e223240ad877d02c20142020c0330f661f3c3e087c902820074116804080a3005c02848e5856e238e20287d28ef3018402d877891c305e420748df8faa0a0c3c448dd8f9e1f3620287cc91b308f446c440f881e1eea46dc0cb0f1e1e62467c77b0efe0adc121c365048506060c088ce91b30d94120423d8302076c0028007018e08f40a948d7880a1efa46ac2170631103e20287b8830706140c187b2825f103c09744ad898a12b41d1456383d6158a306c1ed0c1923360f688cc91a700cc09e801b007923463dd88c70f51233e0c287ba919b0fcc465c1eb0c1d06660f881610331231e08488c688cf116423348c987e205d40ad48c787e205cc0ae42bb88321082129c2c304a60b6c15d48c1877223020bcc3f11179032e0658179039e225c1d783a5038d1e46019805f01da03f404788af088505e606581cf0f2100ae0bc802a918b04540db48bd821e057a45cc3df07fb0fec25984c5098507fe14680a5050d02ae0fd80ab03fd032e45c88bd03aa0fcc1fe8791019607f21e5c3cb08e5230e24382ea91830f041ef48bf83aa06c223fc4c508fd032e07f80ca896b12dc25a446d898a11b245dc07d036522e60f883f1117622e245ec3f10cea22ee0f783f103d618aa45cc1ed0c2d1e3e3c783650f2922de0478782883312bc20c44a786ca1eba20fc4bf083d0656253819491030e8c1fd8881095500ae0158056916b109c02c4463895e118a459c10302bd22c6007815e8f3b03843ce4027804e010a457c4af086522b621984af084d10be25e842e887f127c21f40e181c21122455c4bf0875117e25e845e8933018c209c0fd00b2104c220444987e6032a215c4c50931103e2248059081e10aa44bc3f300df01bc06741938326129e02c8455082712f421144118822129a014c0290085044e151834f112d04460888113076d0f2e20984ba850b0f2c1118284915306940d9410b82160052450c109005604a2154c2550552228222bc4cf08ad229e0ec81b2914b0ba423684c50909228e12a82ab05ae228603f8274913f075404281b287c30ee41f0489d85a2100a44dc3d1055a226620484cd83ae0faa237c4b708dd11f6267847c88eb133c23a44a1880e0e5c26684cf0941225e1ee889585d2121e25a84b7090d224e1de8293049e09aa448c465086b127c21a488f87760c34446c3fb091e12dc263410b821604341db43ef88120fba445c389080507d60fa819c911301dc145c11b00290a2614583a90511221e12f8261076a06c4442c127023e0052441c2d90805220626784c090ff0ee41ef830b10fb12cc246c4c5091911460b883fb08a212a4264487b85860aea43cc4cf099921de0f281e70bcd13de29581e309ed21d612c825b002916be43a83770b5d21d609185608c97192c14c829b0d4d192e35182a30d8118ce43a86330546192a43ac299053618da439c18f06f605c21eec3b907b9) (q (ReplayFast.packedGroup 6 0x131a3c3c335022e0df42434785820e04e23c1c2f706fe0c5a3c0c39b08360afa035c06b017d122624481dd03c214723bfc1dd03c2147a1b2c85d10d20d94421477d868a1df238bc391071a1c5a2c8c77f066e0d442c8477f8b2a0cec38d458f8efa1c541a8858e8efb0d4c1a785a8847b08f41cc477b821204a2180c30100291de61c0830301951dde16c80e8809b036c026477585aa09da3b9c2c504a209aa3b8c249100110f6433885b06ca21020b6c0f505060242026c16d0099072e1ec81ca83e707cc21e4755876209da3a9c2d904ed1d4617a8314847708ec3f28237109d08ee11882290fc508d61e183e0845f08bc11a87ec847308e4435823b10d908e611b823910e11a5e1168233046221ba34ac7f504521fc2253c2c5094d18b617983750485183e17a83168af70d841af82f5063113de16a825482df012c103816e896f0df425b4483849e09aa09dc13b027a1f8223ac4bd075610240fe80ad114d114e1c3812308a606c2207c4c5081d0a16127828505d211d42414135840608a41124111822204d21b6c2d106d9133e1ec83b689970844264c2f30551131e0e788a8898b0de4164829d068a130e1088444898307ec0c38398897f1f6c419822d10691296416883706ca20fa11ec23d094912f620483e8896f045c15a449d83aa102424e426f873e06e4039826e817303e405c44af82b612cc15f44ab900a200c06a87f887470e8c09844a985e6090a253c25104d9127e0a8818305510aee00b803f0576011224ec0ff03f90f2e1e5826c889b0f441f543ad889a09aa09bc3b90759043e08781368937041c09b4497810206e224ac1730212055a248c343056a123e43e830889170e6420dc411097105fe153817f083501d6010807482bb00d40ae447b85b20154074440787f211ec16f846b10f2101a244c50d03ca19a2243c2f1048511ee127829104d911e60ec88ba88e7102420144698756229a22dc40908b5117616f82e888b7075c0fe4459847a126a22ac15108220e6a229c3b3063111360cb815e88970f44266444985ba0ba2223c2c305d5095e167825704e91116236848d05520e7c135443b84ae09da21cc123036d10ce0ea81b884ab095413a442d84360c62214c3d9012a071a213c4a3072d109617b80ca88470b4407b441d88da0b7c207c48505d1103624383e0880b0bec00a43fd87820f821fdc2fb05f200521f1c29f04da01cc07480f905d90f7e04481b6875b0ff41ee43a3896a0f821b7c0db00990bf617e80ca86db097407b436b8712092a064c07101910da609481a703650c2e1bf830a818f0c140634321834a06c218fc2d5080501ae0358098861b0724110430b85ee0462004c091086a002203ac26900e9082e1c084028393082c10483b68387057c0df82e88187070c1d581c880a302044444045808a014201ec033007900fe019803e808f011c061404d808a0132120c04b0481089601c8224844f00e41134091806a024211fc04b047d013e022804e84e30ef4138426f877a09ba136c3bd04d90c261dc83de857f0ee41f1426b877a09aa15ec87709ed0ae60f18872856b0eec18642a987760c22121c3bb061508f625b848e82b713140ad41f5898a11320f9c4af0859076e22d8452837f122c2444197891611ca0cac4a90939064e2548494830712a4248412f899e04ba0c0c4cf092d05fe22c847a82f3127c23c4167897e11720afc4cb07f5056e26183fa82a713041fd415189920fea098c4c707f504be25583a280131034004412d85ae0aa208cc3f106d904161f982be81ef0fcc15e40f187e20daa070c3f106dd032e1f88368818f0c0c00a40c5880207ea047c60f03d6188a032c09d0365016625e8438800300043b94049820e04a2020c67703de18b201dc1eb0c31008e0118042800f10a402c400389f207b42844001800e1f2c00180070002032c0bc87cf06ca1ed2003c0410002032c0018179011e225c07080c70302023c1f980cf00ca225c00080cb0066001c0258059084e12bc219803b00920d9446f8090809300cc11e87b8807703143c4400780661edc3c287d100920a0c0ae40038002000c020818300760fcc0678065001e225c07083f102be001a01dc0010f32000401d40e180be01843ce8778808301040bc808f112e0fcc067800f00ca112406883af074a04d40dd81c70002032c0fa819d03e20384078836502a503c63c487910f4503863c187910f35023e00088da8083000406583f307e201043e78793019e003c0af87b506ca1f2a020c0010006060c06583f307e2023c44b80cf001e01940af800700be016c207804106ca1e7c070877a811f000406583f10f321e343ca878f0096231c464815f0f161dd4081805b025d001e00080cb0066001c0248059084e12bc21980f106ca1ebc047878481e300cc3c4808f0f65001e01980070f561e0c02581bf00b222b445b40c781e61e243c280c586ca1e0a047c1bf011d01063d180e10efd00ee20287968037117c20a400780020fcc1f887950f6e22c4067400381e603dc3c388970f2d00061f980070006000403082b511c2000402d81950232001c1d683a5065a237419183f307e204c2001c1db0af6000400383f3007619fa000c193000e011c01980f102fe016421284bf0876112c00d800102fe03c402381db018e0314001806901a205440b0816702c6) (ReplayFast.packedGroup 6 0x1432346c2cb059a1a3207bc26301ed1da635a82cb0a39154e3d884c8866f0d2419b45478a8e0b242a9453f85960b2429f47618f760b2c16386c88ce70dcc1d1449183ce0b2c0ad447786f204da1e6c379092103ce22f84768037006c075409181e60242109c021042504ae1e6812a82f7061c0bd417183be05c232ec1a7036118a61c381230c1d16b61c3831684c3098400a433789960a843d840d78b5a035c19b431b870a0c6a2d6c0db066d16a61d4865c8b4b19cc0f7862886770ef4166815a866f1ff406987fa81af035c40a433386660cec2d485b3066216b20d0c1a107350cce3b083330b4e0cdc2d2433386660d0c2d54761867e0d2c1a8876086771f2c3b4833b0ec51f2e19a83470ed91ee61a687688f6f0f6c1b045ef802e00fa0e0c37b06f217ba01bc1a5039a00b40d94035806a00dc0e0444785b6111a2a4c1ad002a01dc0d943fd834a0ff2243c391090e1234260c4a30981090e0e688a8832b0734190417b85e6060c0ca817b048510a61f9889c87fb073c214404d852a01341fe441b81ea09fc04840eb840e0892023c06901d6011a109c203045209a4109432586f20c92060c0c104a50f2e164829f0f71068620d8308825f06840974367859a093c1e583dc82f70d9c08a814d02f50136259846d0905007e00f804c86d701541b5436786ea0d9a29dc5490a7504961c4812489930dd4264442d870a10b23c5c3810f150dbe02e836e8f6b0e1c3da40ed81da02423cdc3bb0f6d0bae04c81a9036503ee07d82cb05d519263cd86f305461cda115c2390fde08ac3fb441d85921072130c1ab04c1105e45584168c5f18bc32447b585f6047418b478184be08323b2c3d90f0105c60a781708e8b1d9414a82a10d45086610c825904ed199e33381ef0c391bde0f681eb0b69133e16482ec84bb097426745ff8bfe1a04150868c8bff0a7c2ff409180ce0242317c6f7054618ba31fc63f04c21f2a392c7e71092050441c44af877212ba31fc1a5099d08ae11587f28c5f18c431b829f0c7d186e30d862e8e4718fc0f786888cf307b430bc1eb0c1115960f586168ac719e42b185648bff0a8c33d426187b209820d6c1a7035200520d5c1ab0359033e2f985ff053a17e2049c0cf012602da0a5c25d029506b60d680148cf307b40f785768c5f19e40f7862e8e031c8c39246db8fd221340a0883c81cf033c07346bd80fa06e232ec3b5038918360f5860c8c93197432446a78d4e1abc35e829d0db51a9e38082a1053e1a9a398c2a10cf91c9639282e30e611c3639c874505261c3230dc1ed03d6186a3d3c61f0f4b07bc3344143828620bc0a287de86d70b641b547778b22164c38c833f0e41052e16980f68287050c0a587da84cf0f041dd848f04ce1e3a3b2c6a105361ac2262c34906960d0c2c944a98696162a22cc1ed0d950c061ea83b705ff0bfc1804163878a058a215c21504ed0606009812882a70e340a9416385e60dd40b141698f4e090a0b2c37508b1058e1a587b482a70d0c1be83bb02ca056c0a987a5094606041cc816306cd05960b284a3091a10ac254816906cd05ae08b816b057d11661ee816b90fa12a2043c48d08da12a40b5826c80a7021c0298776881f0a74207416b80e62312024c02d00910596179839902ca05ac22c8366884f0b743b2436785e60d9a192c4c5084d04ae09583248f9b01f40db47cb84be22120c7c18f031a16023e4c1910bad1f0e0c7818d0b051e0612f83b68e8f0d440c6878089170e3424546ff83a222a220ec29d083a224a225c40905220a7422586fe8abf06442af41d383a60fb2084c10902b10f8644a83e08397094443d4095812a072a397c38d072d1c460c684548e1f06340b8465d8cba0a7431f47018d6a0a8c35046f78c820a8431b46eb8e1e1c0437586f68e1f1cbc388870e8e5f1c9439d829b0ddd1c4614a82a10df51c3e38782930e8d1bde39782970ded0e8e1dc83a287870f141e1862080ff0b5c03f46058e220ddc1b986048f830ddc1b985c48ecb0b7c35f448b8916230238ec391066e0e5a03fc2af00fd1c463b7837b0c0509e613c8343069e1c4213cc76506921c7203fc07f04f1195e32b81ed0da51efe1a4857e8f77148416185228f73230c1f047b190fa0f7229ec3750f6114ee29d82c3058e14f229dc731059614ea247c375091e13223dbc37d02b5152616682c5059215223dac11710fd1ece14f86588f630ddc2f047af8592140a202c31b062e087c20247ab837e11721d6c3bd0759132e1a484ca8f53097414347a790fa0afa3d2c2f306ea1e8e44682428f430d0c1a2871e8f330de43cc43e3853e0f8c15f479f84be00521f1c2d9096612ec23681bf07c51e761ea82868f370a7c150870a8f330d0c257479786ae0bd43cb475186ae1d423cbc3cf06511b8637283910dc11e561c683930e311d661c683930eb11c8e16e82df0e451bae14c82a30dd5098613083b68eaf1d7416e8756817b0dd436a406b80d602f23c9c7170e391e4614e82910df9049610f812506311e3e0ad84b31181116622c82428f1b0a7414f85388e7b0a7414f871e8e4f1c9c14b86f08e570a5c3954701853a0a7c14887008d2f0dcc1ba873c880f1dbc1bc8766809b018c02643c7878e101a11cc6970471132e1ba84ca8f170b44125436f803e0dba225c2ad0895011602d8044884b0dfc212478980fa))) (q (ReplayFast.packedGroup 6 0x154073407180e2086424f40718e460d1c03880830dda02fc33382ab057e12cc0f7863d067613f205fc6830cf61a1c2858379059a12ba038c34700e20b4c06c828f093e03fc03e81d501d2008c05f40d981b2020c333815303de18f20a9c2ab06f212bc16481ef0c6d036604186830cf61a1c3dc85ff0c120f241bc813705921a02041c15301061a240f085388107054c0418153089201c40f786830d0e142c2ff81e7057e172c25c838901b21a140bdc38d02f5054e0a9868903be17cc0ee86af038303fc3e54153868e01c40a981c103de18ba0e0c66703820aae0f7863083830afc259848d03be0fe41fb8445041e07bc2dc80550f16175c31d41538d0617fc34383f9057e12cc24680d90d0a054c2eb85ca81b3108c1d887b080e31c8c1a3807103820aac1b581ef038201c431780d886d71a0c34383790bf50366155836b078a07bc34184770d0d01c60e0807101071ee404181e10a6d01c60e080710bfe0784296878d0a6501c60e0844903de070422483c507ba12cc236849f0cf6142c33f84a700e603640ea81b300e20d8440c44498c12078427e41c1868e0704391414d829a03820e0c449093e07040ea867886d718f431c85f10c6907062ea8713078a0f740e081ef0cf61a1c249867e838312cc23686f10e0a0b143b984af041e0dac0e047138baa18f431c85f10f3119e614780ff00fa1af401380be88931c8c46084b3097606fc33c84490ddb18bc0f785fe88931bb40f783f90cfe112434046ed87f20fdc3188609088a077c107836b0b7119e6341866783de18e2155c2ab0cce14b231ac379095d17c631882c50c6907062f881c10e25199e16682c70dd9127e33c866685af0eec24f428b839e0214454427784ee0a6412d825902420a2a073c2d704ae09d412d80e68fc7015407347b98f721a222ebc4c90a37083c1b544ed89da146c0f385d68be30df41bc85f082e3062c0b843a383be0e8a3f0c2cd059214ca3eec14f0bf11f2e03e847a85570b1415541db83b618b23dcc68306861a1a0bdc41106f205ec1cc47a1829e0ae2249c2c50f31076e0ed8492890f0534185445d870210a2198c331090d0cee1bc833a881b103422e4299853206da21dc08907be0ed43a942cf859e10ea14cc3b504ed08d614c82348efb0f143df417d80aa0e240be404d859a0132191c827064620aa043c375010d051e0a387dc84331e8444f81a9076a1df4042843303aa0b5413b8031002a08641b447a1913e06a41da877d010a10cc09087a086570d8419547a1885600523bec1a7113d16ce012804284f309e43b387a10edd06d60da80428b4f0ac42c7c6eb10c1131640080db1039076e0ed8170868f0d1c262858f0e260d542d34347868e1c843dc85b2868f1df42c783470b291d9631781ed0d4d1ba60f2800284c31d9413044a987ae099204ec09d098d09960e781a5038d098e1f983b704ca098c00a441783aa07e2182c6df09521ba201ec047082e00f20aac383060a055408c47bf877222e23d5c0ef01ea203201ec01900be00f22bac56d0aea0a7c2b44325868a0c923b4c76909651e3e14f84a68d530dd42fd45878b0e0d2c1aa86a88b0f1efc2c34003800607ac0f784fa8ed311b425346658a6a07ac28645358ed20b341648522817b02f436b40cd8cc20dd4332408386860d3c34181e10a6901c603880cc80f301e404180148c7f0a4c31f417186ee05c2266c40909991d1e1c484288e1f05dc450442b85aa10aa2f7c05b0bdd04d613e8134808f034c023426786ea099a381c37b0e8d09761f9825c8df31be416f8702821700b408544ad881212b237bc187073508d646182348c7f0b243d5440f8592103a2fdc3b90f1d13361e784cc82570bc409545f986f61c3a2fac5f50eda0e4c3b745f5871a0e443b545eb86ea0df42f245e9839e152404088a8847b063411e45d587760ef437845c783a20c82256c1d703620eac1f5440387ce100a151c1a50c7d033e06784ad054607642e3828f089a10242eb83fd0ded171e14885ea895b033c256829f0bd113be16584ee89d701f405f437f86fe1f2a256c5f9052217ec1fe85c703de17520d1c1a309590a8e2f480cf853a0a8c06782970bea226c27585d88faf22a4024c049064113ae0f585cc89d31f5c27581dd09d11f5e0f181df0a110a960f381e50bbd0896017830c81e70b9c13e822501e60a923cfc46104490b9617382e480db01b43cf47d587f6048c39d47d384ca098c44246218c1a18823d8c38101950ad615a83490f61055e00981568f0f0a7c09b400f801e002c094423d868e0dec1c8823d0f0d1f460d681b6843b08743ba4037806e06520dac1a5039e02040da4531839e0c8204ac1a5012914460f281dd0a210aae166853084ab0aac12a473b870e0c6215ac3490569151e2a382cd05961cea3e7c38105f91f2e17b83188957017c01f40d781ae12aa30ac6150c4e07bc338461583da07ac30945a58b4a07b40f586148f771bdc36dc5b703de17220a4c625028b07bc3374005800a089209fc13f105220f409e87e8827f05240a2813f0fad052640f81490fb5050e0a186da8eab07ac0f6861089c30b2416584e08af307ac2bc44ed83c60794276468d849e0a5413644f78556021427b432987560ecc19442bb80b60aea202c38508090c561c283148a270b5410d87550859143634685130592) (q (ReplayFast.packedGroup 6 0x123435b86bb0d2e015431641e9866e10aa026c04d0d6d068e28d848e831f1b54365825105c105f6291829f02cb05940ee83b082f70e143e680b5876606a40d38319042e087c00a403583da00d2041c08504b2087445d847b016a020a0a2c67b05361a2a09bc2c50a4104be0f78508810f153436f404d82f61aea01ac64b006a0f140fe83b907ba12cc25d8087017a14d40268491025e152c3df412f8a820a9431f84ec809b00d41e2864b010e02f429a804d025e19cc36340dd841e1f52026c087024600d41e281fd0c9602f429a83db01ba19cc29586bb009a083c04440dd824614d432583dd096611b406e8439076612241e4873a81bb14d432583dd096611b4039868d091102f6042821b085a096412d8774810f07f41e2864b02fa0f74259848d010e1a8c36184cb0d61021e01a817d0a6a07f41e2864b010e04dc20680bc810f0f143258535028a0f74259846d01ba14d41ee84b109660ee4043840d0d6905f61e2803502d307f4042818f0c9605a40be418f8ec20b3c107848f0a6d05f60fe813706ea18520b4c08505c60fdc179848f02d2083c08a82d50531037636a834b01ba0b7c11a4145861212c425983b90a3e1494043851c8227085c0d640e9862a22142024089870a15ec18d4055822a154201ac14501d207f41e280890e8a00d402a82c9088a19cc363824f05c2152a02ac74503fa0f141ee84b908221aec1b9839b030e063c2ec812302f900d60fe83c501121d141ee84bb037e12c422b84b9082203441fb811300c601541f183a1049e00d426c86c703460e5a031c3f703fa0f7425d81bf0972104406881e9072e0e6c1d184cf071e018c0c684d109a60f820d1c39b071e133c03183e082270fe41fb80d10d62135c26a86a102261aea0b2c4e30bbd03a604480e903fa0f143a283dd09660ee435a86c10daa093c17981a30cdd03a60fe83c501121d1407481650d6e1b0c222824f0a7a0b8602a83e282cb07f41ba84e7088a17640b583a281d307f43a283dd096212cc1dc83f901d20dac29180870cd6077c2ed40e989ce015435b86c3049e0f8a044c64b011207f430a83c501d1022610d80888227044c1cb839b05da0b841c7849881d30594074848e82d70ddc0b544138ada154c26e43e18592133c1f080ef08250e8e2c285810aba15dc0ef844483d31aec1d181e889bf137c27c4553859612ba2a8c6f702f915361b9872e8a970ddc1b985e68a8b102c3a341e983fa179c0f483770889144e334814f0bb113e60fe836b0f7d139e28d855283cb07940ee84f883c707940f184e68923176c28f86c108ef0ddc248442d885a11dc289421d876a0872215c3db00e1101618a840481ef0b4407b431585f20c5212cc25908550f8e16483e2888b0b243c342e581de0b92066c0cd06f20dcc32f412f8efe111409745238a4617640ef86688a47078c0ee85cc89f713ec0f385b6854b0a94291408785e6021a2a1c60703c213ea097c77f0cd5021e127812f010d15062ec81e70a3913d627a85e503ce14a227ac1e303ca13d228bc5170cea0784294451783ca077428b4137826e1df4319453f8cb60b2432345398e6e0b2c2a145378a4a0b2c36a45158c860b2432c44c189ce0b2c2df421d834e01e410e81ac88770e3426042e385c614540f2867086971b0c34686b685c707740f085248113022421d8753024e0b8a182c30503da0d2a293c52705920b342a645278e6a0b2c2a0450f8cb20b2c282434b8a1619841a5857289ff13fc2a282cb0e7113fe16482cd0aa10dae2c3836a89bf1b5416486b689b7164c26f81e309b513ce27f84f303c6149a27fc1e503ce178a271c1df0cdd138627081e303ba16d2270c60703be16da214c5910c820b2c27f4349869217041ba85c286930ddc1be865e867f17ac29e86dc855714fc1558732867b138c270859683fb07f419e42e3823e21d212dc25b110907f6171832f08520d2419f85670a1618e41a581fc863f0e2418f4349865e0d2421482e286930d2419f853884ab01e412a442985ea14da19fc21905c70cbc1718629067e10a437a83510b1910a619f8355069e166a19fc33f0852142c287854b03da18f22a5c3510a16152c287442985c610a4093811f03aa0bd419783150a9110a60ea85a287470e8c0ee81e30ba50e8e2f381df0ced0dc61c28428867f0d3c1aa833f065e0b8c1aa834f06e20a8428585610ae615f41e283a28b470cbc19481b086e30dc42d7860e83d31b6432d81e90d35138e16682c909c5164e0f381e50ab9164616687ae8b0f07740f185d08a7314e42b3c1ed0b0d152e0f685668a73142c2b783550c7107f62858567069215ba058c0ad016207f218ac217062914de10d831484e721d4139447785f211da285c50b06790cfe2d182c90b350cf619e83db0b22164c19f8718867b0d541a7833d0b55143e2bf83510d59142e17182f5065e0e1418a860f042e124a27ec10f023113a610c82b08927047c2f440fb85be03ea23bc2fb00f10dae2f081df0ce1004e274836b03c2079c2e4400d8026003409444498136030a222c1e50a1d0f2610784828763078c2e74049809206ca1b5c1e509d10cee0f5857c85c70f6c1a342d387ae0712155c53f059a152a0a9c1a5098e073c02881b081cf1f84073852c81d3083c08a843a81cf1f8416586ee81b31be416e82e30df502fe20588828107) (ReplayFast.packedGroup 6 0x2c409d87d902822092058c831028e2082055c31302d1015e02b81d50113009c0ad40578156075406f815100ae065445f8433034e01cc09f806b81120d8202bc1d5018a015c058806b00ee03a402b80df015609e40be40b1848601dc05580df00ae03140a881d501d209e4430406b85d602ea02bc0c50162075406f836106be059403583130622049c08981f700ad044e06f81d5022607ea0b2c1d502ca044c0fc40df815607c41ed80de8163075406280ab02d602c41b082790b4d05ae0ea84ad07de1334091835a827f0eac25e8329027204fc2d884e50b3215c42ce81fd078a0d9a062c0c5056105a60c08220818b0a3c0b480ab815603140ea81fd07b6169a062c0c501560f6c3db808983aa0222062c0ab02d603140ea8170818b05ec093812306260c440d1805780ae075406241a381560f6c089417d85621bac0ea886082f707540b580ab0f6e05c60fe83db0b1d05ae05583db05610596121809b095104260b9810882b716cc0dc40898362069c0dc80810112085c2a440c5818a092a089c3610246066a088c02f006206e2073c2390d2901e603c81b2819f05c442840b183aa018a055c1d5015602c415886eb071a218a058c2b10dd61d7c3a582df10bd02ae0ea840901620fbc25684cd065e045401380ab0eb2218c3e387eb0e1a0dcc06780e70e1214cc198843b0e0e056c09181e70bd9033e11888588157075420480b1095a22641d581b300e613341f7832f077e0e9408883730226039c38b88630f8e0d6c09180cf0156061c1cc84a308ee056c29783c70a59044e1b984ad022a0fbc197840902260a7414b872907160cc4250872706e21c02089c17b048e0914239411183aa12b426683ef02221bd43ca844b10c504460ea811102f60c4c1ad4111853a0a5c39640b1881205ac20481d502260f3c0588110822710240ea817d081207541f4816506b5037e089821901be068c3a0873d0eb9068e10c889b02a3054437e86f305221c2a0a8c1510f220a4c3a141518e561cda06fc1690e3e1dbc0ea81a301be054443040df865e07540b480df0ab61d040df82cd077a1dbc031860303ce11540c685b08347075406f81a3038606cc0d480e8838701dc07441a383aa05a406f855b0e820b341de81a30ede221c19781bf0b620d7c0e181b90d3e048c0f087110c05070e1ea80a1051906fe0318604834705a415840df82d21c7c2ad8741059a09e420387670986121410881d506c2214c3ae8137099e037c3b84169881207540b483ef097a05f61d580b1036505a60ea8169099a12b4431835b06261e4c0bdc851004e05c63f3822d10a905a6204816b02d20d6c1f281d502c604460d983b5075e0ecc088832c82d702c4121416983aa05960b181b303720ed41d981a9062608344424163881202c20a8c3530b6104de1de815103060844154839f0759044e37381130d561b5c14e82970d7213dc36241138d561b9429486d70596044c36e858906a6076405e80630d7213d42f283bd031a0dec22a41138d561b9436b83bb06f2044c35c840f04220c9420e82dd0dc21b1436783cf055a1ea2089c52905960abc04284f704ae145c21381c281f7147416386b280ab03dc0d5401380aa004c2b2862a8107187c0f5860a80ab020c02a801303fa0f6c05e842900fa04dc0bd81150a7e03ec22784b50c5e0afa07dc0fb059218942df87a10c2103ee2dd861f0f42182a066c503058e1942041c05507f2004c0fe808301f6033428a8267002603340b181fd07b616ec3058575022e062c0ed40fb83fa004c02a808301f6145408982c90b7e05ac2b641138b7605ac2b440fb83fa004c15f84b300aa020c1fa83f901f6143c260816b082503ee042825903ea123410e83df022a18b4313856f0b8205c430940838106033421485150782068a066c4f70c65020e16082bf019a12cc0428083091a143c264820f04ed033615f84b3091a10a42eb851480c704dc091845303620204089405580260f6c02a80bd0c5e004c0fe805500c613843e084ae80c702f41ed813700e601f403b80810faa04bc107862f057e12bc259837308da09c4323405581f6018c00981fd019a1aa402a41638c4a0a7c30f40cd80c6004c0fe80cd095d03ee031801303fa13dc31982bf095e12ec1ba8349037e189c32c864d010603ec2824063802607f4270806302c618940ee861082c7058c09782e1073a068c31381dd0c25058e30f81dd0c15018e27b808300c504be0f2854281bb078c27d4063802607941e1816880ab1ecc321404d8a720b24166854e802707b400981ef0ce900d601187da802707b401a84f7009a01542a58013078a07f43df87a5059a04ba02ac04d00aa05ec2a58035022a13dc1e281fd07460c2425981f501ba018c22285df0cde1f7436c4063806a13dc026805502f604540fe83c50a960e8c18484b303ea03740be806302c903762ec86bb0a46144c2fc4055809a0cfc01a84f7078a07f402a83a302c61eea02ac33f09bd013601a84f703fa01540268137078a0f6c29a86a707ba12cc23680dd0f4904de0918389036e04dc1d988d481bb01cc040807701ba09c209bc123036e1f441d98124810f0b3409b404d806a07f41e283090972104404383c509ee0e240f483c50612013425c405580aa063e091817a80ab0f141ed88a300aa068c2a2818e80ab0c2425c84110966)))) (q (q (ReplayFast.packedGroup 6 0x4ea006c00d085207bc286400d801e149c27f83f5001a151c2858144801f003c00685470a1613fc29d83f500aa0aac0ca811507820f3443f820f05de0bcc05f804c80ab0cf41eb800d0a8e142c27f853b070a0bd402b8187031a0384092805504c60974045811d02660ac437580290161003e007833c80af0fd424582fd0099003e29a800d0a8e142c27f853b07ea0644205848b08ba0132006c1d100da014427f833d01c2063402b82ab022e0f4c29d83f3033e208c006800f0dfe042c3eb85a880db14ec07b815280af0b0429d83f3070a11cc33240378d3a00dc0f586e2806f1a7401b81ef0cc500de3c48057070201b40ca8037018a015c0ca8115048601cc2ab8381021200dc0e6806d0ec61a740f080790eda0ccc1bc83fd00e101b602b838104860734036819482130b2c3ad40578bea06540e680570ed61a740848601029e2112084c12306b20ccc4344057848607340ca810f0212015a0a4c27d045204d42328179054d04ae156812a81cb02140a480e482ab048c041414d80a21ab40f5868682270d741998113039e21a20a5c14b03d619f20a5c0510d4505261da88a6827317f40c585a0826300e402588b4825f0dec0f3814d08a104ae1e883ec825301442bc857e802303240d84005885e117c141800502d9002e0058010802b22a4016811f002a0a8a036c12700ee0fec094806d0136105a094c4fd0185025e0918320802b0be41ec81ab012e0052045c38705f6047418c4071877601c4098839f05e211bc39f808b04d9038607085f7059a13c2086c379021903fe069825281c30b2427740bf8f161c3c0704079823602fc03c40dd87060bf206bc8bd038902fe16a8139042a05dc125405380a6004c1c083f101820f6c05f405381820c1c03e81d501fe1af4029847b06d103061ed830700a203041a183048183014400987cf01ae014400983f107b6102c44582c1063e1d1c1e08309096611fc23680c101ba1ba43be837902aa07bc0b140dd81ae01441ed840b0e8e004c1f8888b05820374060c051002604bc06040dd80a20f0418484b90326158c2d281ef025619da06bc3db00a20f0418484b90326004c20580d7058203740a5805100260f6c20580d70582037422e83c1060e07b409440dd80a203740a4414b857a136c09584f2819b0334165814a82c70f0434c85190d220b740b140c18bf60de446084b308fe11b41e081490caa141c32d80c105ba191c0b1c3cb0396034c3c7415583de1a6a0a5c2c30a01030616a88c1096611fc32a85070cb61de40aa82550c9e030430c4149918212cc3cd85fb06f217120a3c769057d04ae1c8812a828b230425c84110e3904ae19a812a82730c0c07040f185b21f8a065c145052a1cc204bc097038d02ee07d849f0446169204cc0990175020e041878900fa1af40ea80cb0025020e298805100260dfc107842d0272051c04180f10542185c30e40f19182020c259846d0ee603c4135824d0846023a0a3c42d00260dfc107813901ce051c150849e828f039c46084b308da1dcc07881ef03da09ac336824d084504e6197878303f9020603b8081002904de09c87850cb904a609487610f7d04361a28136819706dc1c083b30195022e3a4873f05221d6a03dc07b011600540e4810c827719bc1648668825304a41bd837d0dbd04a62f383790bc104663aa8148821b022c13940fb8c4207bc306866a81e3000c16680e6810f021c07d40e78f4e07ac0f6860a81cb0abc13a840107d5035e1f8820a81270d3c257407187761e8a036c49501e1015e22481f880a3075404480570382014202bc19b00a2075402b80ff00fa080420080e50296024a028c1d50002015c44d805107fa015a035c31306b901460ea806d00a204840cd80d680a301b4035835f03aa01440d981a9019206b407480f700e2035e02b816503f101c60ea8071068e06cc0d3812900ae0ed41d581ad076604541af802b02e61de40b28287041a0a3c107836501ae21943ab85550ab20f041bc82b480a301ac1af81c300da0864035835f03aa043408c822100a204ec07380ad033607e208cc05703aa04640b181f8823300341c48057074e0ea40ea835f068e01cc0b9811906da083429d820f10ca0d943ab8649057e12cc23682710d1e07bc322410d83aa086403681af00d60d7c3c28057044a0434028819b0286051c07380ad03f1043612f816880db075402b81b903620ed41d5816880d7015c1ea81d500d605ac0d9802d00da047c0868107065505ae0ea806b00ae0ecc0d4832906c20c4c3c0888480d706c4035832880db06bc0368077060105a614680a1050d05960b181b3076a0eac0ff4163813602b4144415b8872048c1d985ac82af00c40b440e7845608e411780e68023004411041478856165202bc05700fa07540a380270371051e02b849d09d2015c0ea80ff09d504fe108841c80af086402b413b885616542f987150e4208f438d41138f2a1e4a03cc1ad00f1033e11d80ce818b1dec0784057818a015c0ea811302761e0c1a385a6827703140358113818a10cc0b184ac81bf036442f40c580ae109406280df068e05f206fc1d708ea0fba062c1d5018a0d840938123023e015c2a481570615031606280df03ae10240fd40df80ae1254185836101be02b4266830b06b5037e45383b301c1031620b8057092a116c18583608163) (q (ReplayFast.packedGroup 6 0xe40d881d9070e0d7c00a403f80a200ac01f8049009a021c00c86d2809b00fc024800903da033201fc051001200fa025c1ed0b0501260288029005600b402385dd0da21b4c1a9801f06f6006400883bd08a9011e00481ed1195011600480510cad00ae022802b0025011600480c080570024028802b006d010e32981ef0d2500ae1e08029001201441a7802b0ca6188c0418155022a00bc2de402b80a200ac0aa801f0106045417b83b903da14842ee812f017a021a01fc58303da15aa01bc6d103da1952018c1ed0a0100b6288802d03c20144290402d80a219b2015c1bb01821852014c00900a2127a009c0510012004a013c20f112500563da812302b60c5c17c80808023039c004c1cf034a06c4004802d11510026004801106be0f5c0d28015004e00040048107064e0edc43a8263034a00241fe8011065e00a402881b300e600c40f5802a80631abc3528745028e1a82015c6890cfe19ec0658146802b0694004801105a60d7a008c1a507a607140088321004e0004004811b034a06cc016809707a600a400a840107ce01ec1ad832701ba098413180d701be036421e8150802b0f4c0d281c707a6011c1f5401180220f4c0d28049038900460148051008a067c3de801500a2067c0148045034a06c400483d300520694093811f061e098c06c884a801306940e781b1006200240e781a5036601dc00880e9068d00460e781a5036601dc016828b007e00a40a6803100121e2409480510f8a004443087e9006e058408d802b109a064435782ff04c21d12015c02b0576200201fc0310012073c0148129034a01443bb8011006e048409181b3022601dc063838309fa06740a14037833e011442640318062073c02540318062073c0d281b3039e0284061403187ae126a014c1cf005201340678321098e028406184a9093500a62988029039e00dc04681a50062027400084c700e60214050830d07a60f5c1ae8333007d00a601b81cf034a019401b81cf011a0694000804f008607241e981b30a6201cc050806b005200fe42b87e9046200fa027c1a507ae0724021c4930a6100de0e780c304ca0f5c0d2849b036100a6285803706720d0401a4015802a171a012c121092d006600c808508d1008e09c86d0803f1f0c2af85dc803b07640ce8848800f076400340118046200402180270052009441488531012219442b80110842110c00e8861014e02cc3d5881d098a017400f836f01fa0664426401d840609a4114801d01e62044051881c8023118c457813510c2029c0088810809b009c0da404b84ca011e05088a8808b04a40a6818d0f9100fe4098861013e202a01ec0ff088d00d6028803480730e1405a40358676162a019c37b012500be18484b303ea121c15c402186ae18a200dc1d90d7900660ec80e4802f04f4191400f8776223c0af82d7022a065c137400987a6074a003c137000b003c003881b001220dc41a8207000a201c05187db014a20e402682310ffe1e7c12481670069003e41a800f107209f441d400f800e206c0528009906a001c40d880f0012003c14080b31071003e41a8837040e203c0078227002e10c40de8241072620fa00bc01b101d003e002880708ca10d40484009801e001440387db0032203c0338837106a081c01c804b107e20ec07a816d001210c421b8103037a119c120822706c612941ca815d00c2016c41787ff02ea0562007c80f106a0a0c41d4007808a00f4003883b01de20dc0028807106a00bc0988017115e003a00bc03d000a201c0038833004220ec0778837005e04c42318419007e03ac01987da801f12fc053800f002d011641b8007106620ec00288071072011c40b804f056601bc022404f907220dc41d80071066081402782e5090206f411f404f84fa20d2023c06901a60adc03a81f3008d00ce007883a800f03e40028007005202da003c029000e205c01982b300dd00ce41a803d106e00a43ed805f006620ec077816e807b061441f40078fb6017c00288070066013c41b883b01de012c15b803d008e10fc02c8007088203f40f88189033a20ba027c005100e036c02b4045800a02e201ac213106500be02e805f006a1ffa00ec41b112204d200dc0050122201a00bc0ed101d0046033816c801f09f4141800f1071001600d8017003602bc017801b0142203c41a801b015e1f6c0088833003a017c01f8415000a20ea017c011097d006e042801b10721bac02880950ec9006e1ed883b003611341ff8401081200bc2d987da805f09ec41d8839002220cc00e8237005e206c12580e3020100be173817f0955006e1ed8839002220cc017801b103500be054809b0fb6203c11b827f0295006e008883305ce052441a4011805e20d4008801b107220ec13e8054803720d41238245010a0044050880f015e1f6c15887ad10760a0c0a58233080620f2008c06d015e01b413d8835010a0ab40088017815a206a008c7db04921ffc41b801b046620f41038011044e0c741af40118fb6016c00b802f08c2107c022804f02c2034406a80ab0022205a036c27b106a20e403687db04921ffc026883680db00bc021405784921ffa02ac14b0462010c3ed404d8462006e00d85ee801f029c407400d801a07bc0068051001d0036006805503d60034028804c80ab182c1648610801b1e24006404d8c3e0b24312400f83da) (ReplayFast.packedGroup 4 0xd2008c01b02aa0144014801f001e004c00882a1058a007400d815500a2010438186da803b00a42ae80350066077c2bb40138036004c04183c1022a007401781eb03da006c0aa85b4803f020c3e98422803b07b401d401b80a6014430a400f80a2011c364802100a2011c0118011003600a414e82c9070a003c35f82df050a0ba436684850ea211b4013400f80a2003c00d8021031e008c0088029053a0ab400f801c8037014402386cb005a00c4010800f003611e403e80190056055a018c051008e1afc0108029001e01fc008813f0d9100b60188051008e1b2c0108029005a004410882ad03b20144014804710a20a743644031804200b4007800b003601f40788156805b0084096800e805706a407840238032008601080230ad601440254023808a00ac011802100a20d440238623078a055400f85dd06f60682015c02100a200da011c0210046014c0224023808600863c4800e802b0844014400f805601140148015005a00640108023053a167c3a68029069a00a410881d9001a1d3c1bc800e80470064028801080430064028801100a2002401080310a410086014802100a200b4166803903da008a01cc0510012023a011c10d0da100860288009002a1164329401f803e008a00ac03f0056002402880150042195a00ac03f0246))) (q (ReplayFast.packedGroup 3 0x222c0118012801700442b18615003e039c00a802b01f6046400e800d090611c40c184b70f760094236848508d611f401485a5079e0084000800b04420c341c48209065200b400180c9005e004c007402f803a008e01e8022805b004403e888307ce0262015c0110052169430a811909ee039c00d8015055a2144088822104be1e72014c31d06b600442b18615003e04ac05d8856804f06340c5804080470034028800901ce03ec08c801b094e0b6c452402181120764008401f869a00a200ec2970051006e14e8028801f041400740118012014430d80090021004e168800e8023006c00980bd0021004e0148355069e) (q (ReplayFast.packedGroup 2 0x1694002819f0246005c00340058022046400c80e70ac6008400d8003026e0044002872502820ab405d8846800700040318563033e1eec01387de8003004400c80110ac6185400f80e7002a00ac07d8119003a00342418471030612dc3dd846d090a11ac23e80210002002c429885107ce0e244418003003a) (ReplayFast.packedGroup 0 0x440ec80510012004400087970022008400180010ac6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13318 : (runProg 6 (evenMask 217) (s13318,get4 s13318 0) p13318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  intro h28 h31 h63 h64 h76 h84 h90 h93 h94 h100 h102 h103 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s13318 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6999 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1658 u94 94),(R u126 Z3202 126),Z5305⟩,⟨(R u90 (R u76 Z480 76) 90),Z2198,Z3752,(R (R (R Z5525 u93 93) u100 100) u112 112)⟩,⟨(R (R (R Z808 u72 72) u79 79) u112 112),(R u121 Z2548 121),Z4958,(R Z5678 u100 100)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R u126 (R u102 Z2806 102) 126),(R Z5117 u84 84),(R Z6168 u119 119)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7497,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1762 u100 100),Z3375,Z5434⟩,⟨(R u76 Z576 76),Z2256,Z3826,(R Z5588 u100 100)⟩,⟨(R u90 Z907 90),Z2631,Z4983,(R (R Z5705 u100 100) u120 120)⟩,⟨Z1235,(R u57 Z2947 57),(R (R Z5169 u84 84) u120 120),(R Z6340 u111 111)⟩⟩,⟨⟨⟨Z164,(R (R Z7649 u28 28) u111 111),Z164,Z164⟩,(R (R Z1894 u38 38) u39 39),Z3469,(R Z5466 u112 112)⟩,⟨Z609,Z2348,Z3873,(R Z5618 u112 112)⟩,⟨Z976,Z2676,Z5016,Z5784⟩,⟨(R Z1365 u28 28),(R u63 (R u57 Z3019 57) 63),Z5216,(R Z6532 u119 119)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7764 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z2125 121),Z3644,(R Z5496 u120 120)⟩,⟨Z680,Z2408,(R Z4911 u84 84),Z5643⟩,⟨Z1076,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5070 u84 84) u120 120),(R Z5854 u120 120)⟩,⟨(R u62 Z1510 62),(R (R Z3094 u28 28) u64 64),Z5241,Z6835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7135 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u65 Z1694 65),(R u126 Z3303 126),(R (R Z5419 u93 93) u100 100)⟩,⟨(R u90 Z485 90),(R (R Z2237 u99 99) u111 111),Z3762,(R (R Z5530 u93 93) u100 100)⟩,⟨(R u65 Z843 65),Z2581,(R Z4966 u93 93),(R (R Z5688 u100 100) u112 112)⟩,⟨Z1187,(R u126 (R u102 Z2818 102) 126),(R Z5123 u84 84),(R Z6232 u119 119)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7529 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1820,Z3386,Z5438⟩,⟨(R u76 Z583 76),Z2271,Z3830,(R Z5592 u100 100)⟩,⟨(R Z913 u84 84),(R (R Z2660 u99 99) u119 119),Z4987,Z5756⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2956 121),(R Z5181 u84 84),(R Z6400 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7693 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u104 (R u102 Z1963 102) 104),Z3505,Z5471⟩,⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R u62 Z2360 62),Z3877,(R Z5625 u112 112)⟩,⟨Z986,Z2680,(R Z5029 u112 112),Z5809⟩,⟨(R Z1392 u95 95),(R u63 (R u57 Z3031 57) 63),(R Z5222 u93 93),(R Z6628 u119 119)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z7768 u28 28) u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2151,Z3663,(R Z5511 u93 93)⟩,⟨(R Z704 u94 94),(R (R Z2475 u40 40) u64 64),(R Z4923 u93 93),(R Z5650 u120 120)⟩,⟨Z1081,(R (R Z2766 u101 101) u119 119),(R Z5092 u84 84),(R Z5860 u120 120)⟩,⟨(R u31 Z1554 31),(R Z3119 u122 122),(R Z5248 u100 100),(R Z6846 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7255 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1726,Z3335,(R (R Z5424 u93 93) u112 112)⟩,⟨(R Z515 u12 12),Z2243,Z3780,(R (R Z5548 u93 93) u120 120)⟩,⟨(R u65 Z851 65),Z2599,(R Z4971 u93 93),(R Z5694 u100 100)⟩,⟨Z1200,(R u63 Z2830 63),(R (R Z5133 u84 84) u100 100),(R Z6256 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7584,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1827,Z3424,(R Z5444 u100 100)⟩,⟨(R u76 Z588 76),(R (R Z2289 u100 100) u112 112),Z3858,Z5608⟩,⟨Z943,Z2667,(R Z4994 u100 100),(R Z5761 u112 112)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R u121 Z2961 121),(R Z5188 u84 84),(R Z6440 u111 111)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z7744 u28 28),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u57 Z2089 57),Z3531,(R Z5481 u112 112)⟩,⟨Z652,(R u126 (R u102 Z2382 102) 126),Z4201,(R Z5629 u120 120)⟩,⟨Z1044,Z2684,(R (R Z5039 u112 112) u120 120),Z5828⟩,⟨(R u90 Z1424 90),(R u121 Z3047 121),(R Z5229 u93 93),(R (R Z6664 u101 101) u111 111)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z7828 u99 99),(R u65 Z430 65),(R u65 Z430 65)⟩,Z2162,Z3712,(R Z5515 u93 93)⟩,⟨(R u31 (R u7 Z719 7) 31),(R u57 Z2509 57),(R Z4930 u112 112),(R Z5666 u100 100)⟩,⟨Z1098,Z2772,(R Z5098 u84 84),(R Z5942 u111 111)⟩,⟨Z1606,(R u126 (R u121 Z3155 121) 126),(R (R Z5255 u100 100) u120 120),Z6861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7360 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1746,Z3353,(R (R Z5428 u93 93) u120 120)⟩,⟨(R (R Z545 u67 67) u79 79),Z2248,Z3803,(R (R Z5563 u93 93) u120 120)⟩,⟨(R Z885 u26 26),(R Z2611 u122 122),(R (R Z4976 u93 93) u120 120),(R (R Z5699 u100 100) u120 120)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z2900 u64 64),(R Z5153 u84 84),(R Z6292 u119 119)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1834,Z3441,(R Z5448 u100 100)⟩,⟨(R u76 Z595 76),Z2313,Z3862,Z5613⟩,⟨(R (R Z967 u67 67) u84 84),Z2672,(R Z5000 u100 100),(R (R Z5771 u112 112) u120 120)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R u62 (R u57 Z2966 57) 62),(R Z5210 u100 100),(R Z6484 u111 111)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R (R Z7753 u28 28) u99 99) u119 119),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,(R u121 Z2117 121),Z3613,(R Z5488 u112 112)⟩,⟨Z658,(R u126 (R u102 Z2394 102) 126),Z4435,(R (R Z5635 u112 112) u120 120)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z2714 u84 84) u120 120),(R Z5051 u120 120),(R (R Z5844 u112 112) u120 120)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R u121 Z3060 121),Z5237,Z6802⟩⟩,⟨⟨(R u76 Z470 76),(R Z2188 u122 122),Z3729,(R Z5519 u93 93)⟩,⟨Z758,(R u121 Z2541 121),(R Z4952 u93 93),(R Z5672 u100 100)⟩,⟨Z1114,(R u62 Z2783 62),(R (R (R Z5103 u84 84) u93 93) u100 100),Z6060⟩,⟨(R (R Z1653 u94 94) u95 95),(R u62 Z3193 62),Z5275,(R Z6891 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7058 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z1663 1),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z5308⟩,⟨(R u76 Z481 76),Z2207,Z3758,(R (R Z5526 u93 93) u100 100)⟩,⟨Z811,(R u121 Z2550 121),(R Z4959 u112 112),(R (R Z5680 u100 100) u112 112)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R u126 Z2807 126),(R Z5119 u84 84),Z6188⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7512 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1773,Z3382,Z5435⟩,⟨(R u76 Z577 76),Z2259,Z3827,(R Z5589 u100 100)⟩,⟨(R u90 Z908 90),Z2632,(R Z4984 u112 112),Z5753⟩,⟨(R u57 Z1248 57),(R (R u57 Z2948 57) u61 61),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z6348 u119 119)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z7650 u28 28),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,(R Z1897 u39 39),Z3471,Z5467⟩,⟨Z621,(R u62 Z2351 62),Z3874,Z5619⟩,⟨Z977,Z2677,Z5017,(R Z5798 u112 112)⟩,⟨(R Z1388 u95 95),(R u57 Z3021 57),Z5218,(R (R Z6560 u28 28) u111 111)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7765 u28 28) u119 119),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z2126 121),Z3645,Z5501⟩,⟨Z689,(R u63 Z2413 63),(R (R Z4914 u84 84) u112 112),Z5645⟩,⟨Z1077,Z2719,(R (R Z5088 u84 84) u93 93),Z5855⟩,⟨(R u62 Z1515 62),(R (R Z3097 u28 28) u64 64),Z5242,(R Z6840 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7168,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z1695 65),(R (R (R Z3315 u112 112) u120 120) u127 127),(R Z5421 u93 93)⟩,⟨(R u90 Z486 90),(R (R Z2240 u99 99) u111 111),Z3763,(R Z5542 u93 93)⟩,⟨(R u65 Z845 65),Z2582,(R (R Z4967 u93 93) u100 100),(R (R Z5689 u100 100) u112 112)⟩,⟨Z1193,Z2826,(R (R Z5124 u84 84) u120 120),Z6240⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7530 u28 28) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1821,Z3388,Z5439⟩,⟨(R u76 Z584 76),(R u76 Z2272 76),Z3833,(R Z5594 u100 100)⟩,⟨Z926,(R Z2663 u99 99),(R Z4988 u120 120),Z5757⟩,⟨(R u121 Z1276 121),(R u121 Z2957 121),(R (R Z5184 u84 84) u120 120),Z6404⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7694 u28 28) u111 111),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u102 (R Z1975 u101 101) 102),Z3519,(R Z5474 u112 112)⟩,⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R u62 Z2364 62),Z3878,Z5626⟩,⟨Z989,Z2681,(R Z5036 u112 112),(R Z5814 u120 120)⟩,⟨(R Z1393 u95 95),(R u57 Z3032 57),(R (R Z5223 u93 93) u100 100),(R (R Z6632 u99 99) u101 101)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7799 u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,Z2157,Z3707,(R Z5512 u93 93)⟩,⟨(R u7 Z707 7),(R Z2477 u64 64),Z4924,(R Z5663 u100 100)⟩,⟨Z1087,(R (R Z2769 u101 101) u119 119),(R Z5094 u84 84),Z5864⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z3120 u122 122),(R Z5249 u100 100),(R (R Z6847 u28 28) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7288,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1734 u38 38),Z3337,(R Z5425 u93 93)⟩,⟨(R u76 Z523 76),Z2244,Z3783,(R Z5560 u93 93)⟩,⟨(R u65 Z853 65),Z2602,(R (R Z4972 u93 93) u112 112),(R (R Z5695 u100 100) u120 120)⟩,⟨Z1203,(R u63 Z2836 63),(R (R (R Z5135 u84 84) u100 100) u120 120),(R Z6268 u99 99)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1828,Z3425,(R Z5445 u100 100)⟩,⟨(R u76 Z590 76),Z2295,Z3859,Z5609⟩,⟨Z958,Z2668,(R (R Z4995 u100 100) u112 112),(R Z5768 u112 112)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u121 Z2962 121),(R (R Z5190 u84 84) u120 120),(R Z6448 u119 119)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z7746 u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u57 Z2095 57),Z3534,Z5482⟩,⟨Z653,(R u126 Z2384 126),Z4203,Z5630⟩,⟨Z1049,Z2685,(R Z5040 u112 112),(R Z5829 u120 120)⟩,⟨(R u76 Z1430 76),(R u121 Z3048 121),(R (R Z5232 u93 93) u120 120),(R (R Z6672 u101 101) u119 119)⟩⟩,⟨⟨Z440,(R Z2183 u122 122),Z3713,(R Z5516 u93 93)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u57 Z2512 57),Z4932,(R Z5668 u100 100)⟩,⟨Z1103,(R u62 Z2774 62),(R (R Z5099 u84 84) u120 120),(R Z5992 u28 28)⟩,⟨(R u31 Z1608 31),(R u126 (R u121 Z3156 121) 126),(R Z5256 u100 100),(R Z6865 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7413 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u102 Z1755 102),Z3359,(R Z5429 u93 93)⟩,⟨(R u76 Z573 76),Z2250,Z3805,(R (R (R Z5569 u93 93) u112 112) u120 120)⟩,⟨(R u90 Z895 90),(R Z2612 u122 122),(R Z4979 u100 100),(R Z5700 u100 100)⟩,⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R Z2904 u40 40) u64 64),(R (R Z5154 u84 84) u120 120),Z6304⟩⟩,⟨⟨⟨Z160,(R (R Z7594 u28 28) u111 111),Z160,Z160⟩,Z1838,Z3443,(R Z5450 u100 100)⟩,⟨(R u76 Z596 76),(R Z2318 u61 61),Z3863,(R Z5614 u120 120)⟩,⟨Z971,Z2673,Z5013,(R Z5772 u112 112)⟩,⟨Z1341,(R u62 (R u57 Z2970 57) 62),Z5212,(R Z6492 u119 119)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z7756 u28 28) u101 101) u111 111),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z2119 121),Z3620,(R (R Z5491 u112 112) u120 120)⟩,⟨Z663,Z2402,(R Z4904 u84 84),(R Z5636 u112 112)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z2715 u84 84) u100 100) u120 120),Z5052,(R Z5845 u112 112)⟩,⟨(R u31 Z1461 31),Z3071,Z5238,(R Z6808 u28 28)⟩⟩,⟨⟨(R u90 Z476 90),Z2189,Z3732,(R (R Z5522 u93 93) u100 100)⟩,⟨Z774,(R u121 Z2542 121),Z4953,(R (R Z5673 u100 100) u112 112)⟩,⟨(R Z1124 u94 94),(R u62 Z2787 62),(R (R Z5107 u84 84) u93 93),(R Z6080 u101 101)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5283,(R Z6922 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z7072 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z1666 1),(R u63 (R u31 Z3231 31) 63),(R Z5310 u120 120)⟩,⟨(R u90 (R u76 Z482 76) 90),Z2210,Z3759,(R (R Z5528 u93 93) u100 100)⟩,⟨(R u1 Z823 1),(R u121 Z2551 121),Z4960,(R Z5681 u100 100)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R u126 (R u102 Z2815 102) 126),(R (R Z5120 u84 84) u112 112),(R Z6212 u101 101)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7518,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1787 u39 39),Z3384,(R Z5436 u112 112)⟩,⟨(R u76 Z579 76),(R Z2264 u12 12),Z3828,(R Z5590 u100 100)⟩,⟨Z909,Z2635,Z4985,(R Z5754 u112 112)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2954 121),(R Z5178 u84 84),Z6352⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7651 u28 28) u119 119),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u104 (R u102 Z1961 102) 104),Z3488,Z5469⟩,⟨Z623,(R u62 Z2354 62),Z3875,Z5621⟩,⟨Z980,Z2678,(R Z5018 u120 120),(R (R Z5799 u112 112) u120 120)⟩,⟨(R Z1389 u95 95),(R u57 Z3022 57),(R Z5219 u120 120),(R Z6564 u28 28)⟩⟩,⟨⟨⟨Z387,(R (R Z7766 u28 28) u111 111),Z387,Z387⟩,(R u121 Z2128 121),Z3647,(R Z5503 u120 120)⟩,⟨(R Z701 u94 94),(R Z2423 u39 39),(R Z4917 u84 84),(R Z5647 u120 120)⟩,⟨Z1078,Z2735,(R Z5089 u84 84),(R Z5857 u120 120)⟩,⟨(R u62 Z1516 62),Z3105,Z5243,(R (R Z6841 u28 28) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7200,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1706 u99 99) u101 101),Z3323,(R Z5422 u93 93)⟩,⟨Z493,(R (R Z2241 u99 99) u111 111),Z3776,(R (R Z5544 u93 93) u112 112)⟩,⟨(R u65 Z847 65),Z2586,(R Z4969 u93 93),(R (R (R Z5690 u100 100) u112 112) u120 120)⟩,⟨Z1195,(R u63 Z2827 63),(R (R Z5128 u84 84) u100 100),Z6244⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7568 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1822,Z3415,(R Z5440 u120 120)⟩,⟨(R u76 Z585 76),(R u76 Z2278 76),Z3835,(R (R Z5595 u100 100) u120 120)⟩,⟨Z938,(R (R Z2665 u99 99) u119 119),(R Z4992 u100 100),(R Z5758 u120 120)⟩,⟨(R u121 Z1277 121),(R u121 Z2958 121),(R Z5185 u84 84),(R Z6412 u28 28)⟩⟩,⟨⟨⟨Z268,(R Z7695 u28 28),Z268,Z268⟩,Z2083,Z3528,Z5475⟩,⟨(R (R Z650 u69 69) u93 93),(R u62 Z2367 62),Z3880,Z5627⟩,⟨Z1023,Z2682,(R Z5037 u112 112),(R Z5817 u112 112)⟩,⟨(R u90 Z1421 90),(R u57 Z3033 57),(R Z5225 u93 93),(R (R Z6644 u99 99) u111 111)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7801 u99 99),(R u65 Z422 65),(R u65 Z422 65)⟩,Z2159,Z3708,(R Z5513 u93 93)⟩,⟨(R u7 Z710 7),(R (R Z2480 u40 40) u64 64),(R Z4925 u100 100),(R Z5664 u100 100)⟩,⟨Z1088,(R Z2770 u101 101),(R (R Z5095 u84 84) u112 112),(R Z5866 u120 120)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z3121 u122 122),(R (R Z5251 u100 100) u112 112),(R Z6856 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7297 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u102 Z1743 102),Z3351,(R Z5426 u93 93)⟩,⟨(R u76 Z529 76),Z2245,Z3789,(R Z5561 u93 93)⟩,⟨Z864,(R Z2607 u122 122),(R Z4973 u93 93),(R Z5696 u100 100)⟩,⟨Z1205,Z2838,(R (R Z5136 u84 84) u100 100),(R Z6272 u101 101)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1832,Z3427,(R Z5446 u100 100)⟩,⟨(R u76 Z591 76),Z2304,Z3860,(R Z5610 u112 112)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2670,(R Z4996 u100 100),(R Z5769 u112 112)⟩,⟨(R (R u90 Z1338 90) u122 122),(R u121 Z2963 121),(R Z5208 u93 93),(R Z6468 u99 99)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z7750 u28 28) u99 99),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u121 Z2112 121),Z3545,(R Z5485 u120 120)⟩,⟨Z654,(R u126 (R u102 Z2391 102) 126),Z4429,(R Z5632 u112 112)⟩,⟨Z1056,Z2686,Z5043,(R Z5832 u120 120)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R u121 Z3058 121),(R Z5233 u93 93),(R (R Z6708 u111 111) u119 119)⟩⟩,⟨⟨(R Z462 u12 12),(R Z2185 u122 122),Z3716,(R Z5517 u93 93)⟩,⟨(R u7 Z723 7),(R u121 Z2535 121),Z4933,(R (R Z5669 u100 100) u120 120)⟩,⟨Z1105,(R u62 Z2777 62),(R Z5100 u84 84),Z6040⟩,⟨Z1649,(R u62 Z3191 62),Z5268,(R Z6867 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7451 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u102 Z1756 102),Z3372,(R Z5431 u100 100)⟩,⟨(R u76 Z574 76),Z2253,Z3806,(R Z5579 u93 93)⟩,⟨Z897,Z2613,Z4981,(R (R Z5702 u100 100) u120 120)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R u57 Z2940 57),(R Z5161 u84 84),Z6308⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7595 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1888,Z3445,(R (R Z5451 u100 100) u120 120)⟩,⟨(R u76 Z597 76),(R (R Z2342 u101 101) u111 111),Z3866,Z5615⟩,⟨Z973,Z2674,(R Z5014 u112 112),(R Z5776 u120 120)⟩,⟨(R u31 Z1352 31),(R u62 (R u57 Z2971 57) 62),Z5214,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7757 u28 28) u101 101),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z2121 121),Z3633,(R Z5492 u112 112)⟩,⟨Z664,(R u63 Z2404 63),(R Z4906 u84 84),Z5639⟩,⟨(R (R Z1074 u69 69) u93 93),(R (R Z2716 u84 84) u100 100),(R Z5060 u84 84),(R Z5848 u112 112)⟩,⟨(R u62 Z1504 62),(R Z3092 u64 64),Z5239,Z6814⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z2194,Z3733,(R (R Z5523 u93 93) u100 100)⟩,⟨(R Z779 u12 12),(R u121 Z2544 121),(R Z4954 u100 100),(R Z5676 u100 100)⟩,⟨(R Z1128 u94 94),(R u62 Z2790 62),(R (R (R Z5112 u84 84) u93 93) u120 120),(R Z6092 u111 111)⟩,⟨(R (R Z1655 u94 94) u95 95),(R u126 Z3195 126),(R Z5289 u120 120),(R Z6936 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7097 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z1672 1),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5418 u93 93)⟩,⟨(R u90 Z483 90),(R (R Z2236 u99 99) u111 111),Z3760,(R (R (R Z5529 u93 93) u100 100) u120 120)⟩,⟨(R u65 Z840 65),Z2560,(R Z4963 u120 120),(R (R Z5687 u100 100) u112 112)⟩,⟨Z1182,(R u126 Z2816 126),(R Z5121 u84 84),(R Z6224 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7524 u28 28) u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1791 u39 39),Z3385,Z5437⟩,⟨(R u76 Z581 76),(R Z2267 u12 12),Z3829,(R (R Z5591 u100 100) u112 112)⟩,⟨(R u90 Z910 90),Z2643,Z4986,Z5755⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2955 121),(R (R Z5180 u84 84) u120 120),(R Z6392 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7690 u28 28) u99 99),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u104 (R u102 Z1962 102) 104),Z3501,(R Z5470 u120 120)⟩,⟨Z625,(R u62 Z2358 62),Z3876,(R Z5622 u120 120)⟩,⟨Z982,Z2679,Z5019,(R Z5800 u112 112)⟩,⟨(R Z1390 u95 95),(R u63 (R u57 Z3030 57) 63),Z5220,(R (R Z6565 u28 28) u119 119)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z7767 u28 28) u111 111) u119 119),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2147,Z3651,(R (R Z5509 u93 93) u100 100)⟩,⟨(R Z703 u94 94),Z2461,Z4922,Z5648⟩,⟨Z1079,(R Z2741 u61 61),(R (R Z5090 u84 84) u100 100),Z5858⟩,⟨(R u62 Z1520 62),Z3114,(R Z5244 u120 120),(R Z6844 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7217 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1712,Z3326,(R Z5423 u93 93)⟩,⟨(R Z514 u12 12),Z2242,Z3778,(R Z5547 u93 93)⟩,⟨(R u65 Z849 65),Z2590,(R Z4970 u93 93),(R (R Z5691 u100 100) u112 112)⟩,⟨Z1197,Z2829,(R (R Z5132 u84 84) u100 100),Z6248⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7578 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1826,Z3422,Z5441⟩,⟨(R u76 Z587 76),(R u76 Z2284 76),Z3854,(R Z5596 u100 100)⟩,⟨Z940,Z2666,(R Z4993 u100 100),Z5759⟩,⟨(R u90 Z1322 90),(R u121 Z2960 121),(R (R Z5187 u84 84) u120 120),(R Z6428 u101 101)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z7741 u28 28) u99 99),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u57 Z2086 57),Z3530,(R Z5478 u120 120)⟩,⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R u126 Z2380 126),Z3881,Z5628⟩,⟨Z1032,Z2683,(R Z5038 u112 112),(R (R Z5820 u112 112) u120 120)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R u121 Z3046 121),(R (R Z5228 u93 93) u112 112),(R (R Z6652 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z7813,(R u65 Z424 65),(R u65 Z424 65)⟩,Z2161,Z3710,(R (R Z5514 u93 93) u112 112)⟩,⟨(R u7 Z714 7),Z2507,Z4927,(R (R Z5665 u100 100) u112 112)⟩,⟨Z1089,(R (R Z2771 u101 101) u119 119),(R Z5096 u84 84),(R Z5869 u120 120)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z3123 u122 122),(R Z5252 u100 100),Z6859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7322 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u102 Z1744 102),Z3352,(R Z5427 u93 93)⟩,⟨Z535,Z2247,Z3801,(R Z5562 u93 93)⟩,⟨Z877,(R Z2608 u122 122),(R Z4975 u93 93),(R Z5698 u100 100)⟩,⟨Z1207,(R (R Z2899 u40 40) u64 64),(R (R Z5150 u84 84) u112 112),(R Z6284 u111 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7591 u28 28) u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1833,Z3430,(R (R Z5447 u100 100) u112 112)⟩,⟨(R u76 Z593 76),Z2310,Z3861,Z5611⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2671,(R (R Z4999 u100 100) u120 120),(R Z5770 u112 112)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R u121 Z2964 121) u122 122),Z5209,(R Z6472 u101 101)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z7752 u28 28) u99 99),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u121 Z2115 121),Z3572,Z5486⟩,⟨Z657,(R u126 Z2393 126),Z4431,(R Z5634 u112 112)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z2694,Z5049,Z5833⟩,⟨(R u90 Z1433 90),(R u121 Z3059 121),(R Z5235 u100 100),(R Z6796 u28 28)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z2187 u122 122),Z3725,(R (R Z5518 u93 93) u120 120)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u121 Z2538 121),(R Z4934 u120 120),(R Z5670 u100 100)⟩,⟨Z1108,(R u62 Z2781 62),(R (R Z5102 u84 84) u93 93),Z6052⟩,⟨Z1652,(R u62 Z3192 62),(R Z5270 u112 112),Z6879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7491 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u102 Z1757 102),Z3373,Z5433⟩,⟨(R u76 Z575 76),Z2254,Z3823,(R Z5582 u93 93)⟩,⟨(R u90 Z899 90),Z2626,Z4982,(R Z5703 u100 100)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R u57 Z2945 57),(R (R Z5165 u84 84) u112 112),(R Z6328 u101 101)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z7596 u28 28) u119 119),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1893 u38 38) u39 39),Z3446,(R Z5452 u100 100)⟩,⟨(R u76 Z598 76),(R Z2346 u101 101),Z3868,Z5617⟩,⟨Z974,Z2675,Z5015,Z5781⟩,⟨(R u31 Z1358 31),Z3018,(R Z5215 u112 112),(R Z6524 u111 111)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7763 u28 28) u111 111),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z2123 121),Z3642,Z5495⟩,⟨Z666,(R u63 Z2407 63),(R Z4908 u84 84),(R Z5640 u120 120)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z5065 u84 84),(R (R Z5850 u112 112) u120 120)⟩,⟨(R u62 Z1509 62),(R (R Z3093 u28 28) u64 64),(R Z5240 u112 112),(R Z6829 u28 28)⟩⟩,⟨⟨(R u76 Z479 76),Z2196,Z3735,(R (R Z5524 u93 93) u100 100)⟩,⟨(R u76 Z796 76),(R u121 Z2547 121),Z4956,(R (R Z5677 u100 100) u120 120)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R u126 Z2803 126),(R (R Z5115 u84 84) u100 100),(R Z6100 u119 119)⟩,⟨(R (R Z1656 u94 94) u95 95),(R u126 Z3201 126),(R Z5296 u112 112),(R Z6961 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13318 ok13318)
