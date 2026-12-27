import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29459 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264952078723155656732) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 1117010363385823290) (lf 7449485359) (lf 7449485359)) (node (lf 14295916693) (lf 1130514567882424352) (lf 14295916693) (lf 14295916693)) (node (lf 3195139) (lf 7453277321781414592534) (lf 3195139) (lf 3195139))) (node (node (lf 9961593105863934033926) (lf 98963160465452) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9076653869361651826838) (lf 1026932872340865100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932669026382) (lf 134703463465030) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178801) (lf 7453376406470775062560) (lf 3178801) (lf 3178801))) (node (node (lf 10404369013426366930954) (lf 123152416636972) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 1103458883646619656) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 720650709988802568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440993) (lf 7674728336952530599984) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 8486367065097252634678) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130500273425743892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523817079) (lf 891813890684928012) (lf 8523817079) (lf 8523817079)) (lf 1026919677798285319))) (node (node (node (lf 1597587) (lf 85769020981276) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 1117019159478976570) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 1130507971080994852) (lf 14430036119) (lf 14430036119)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 117653516009516) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 9150611997831264501844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 193520556818464) (lf 1130517868430622782) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 891813892295540772) (lf 3506491) (lf 3506491))) (node (node (lf 88521223397525) (lf 8412535051706494795828) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 1103478674856214536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 630829) (lf 7453277314084833198088) (lf 630829) (lf 630829)) (node (lf 3342703) (lf 1071965575314260038) (lf 3342703) (lf 3342703))) (node (node (lf 15369281669) (lf 8043744286519220420662) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 1103473178237517846) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783927) (lf 7453178241490100633620) (lf 17114783927) (lf 17114783927)) (lf 125351036928011))) (node (node (node (lf 13221568645) (lf 954848890023739420) (lf 13221568645) (lf 13221568645)) (node (lf 1387137825643986964) (lf 9371909865326282195008) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 134701315325990) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 84669375004698) (lf 3227927) (lf 3227927))) (node (node (lf 117110136283283) (lf 1116998268757737516) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216672815) (lf 1035945569153761366) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 909828290939273254) (lf 3342661) (lf 3342661))) (node (node (lf 8117414155484147122316) (lf 9371900851529957670964) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 134699302060040) (lf 125907840311429) (lf 125907840311429)) (node (lf 17181819088) (lf 6051198665889813790732) (lf 17181819088) (lf 17181819088)) (node (lf 3416479) (lf 7674755369545411149892) (lf 3416479) (lf 3416479))) (node (node (lf 12416589991) (lf 8486529194683838267446) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 137998776467478) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 882806691967041556) (lf 2056381) (lf 2056381)) (lf 1008922871206674443))) (node (node (node (lf 221195) (lf 1026906484061798428) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 9371981922920320254016) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 138001058758704) (lf 15101304989) (lf 15101304989)) (node (lf 3522851) (lf 7674593220167616217120) (lf 3522851) (lf 3522851))) (node (node (lf 118209782145171) (lf 116555346772012) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926222913568) (lf 8486529217773582450784) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 828743704423596040) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 111063023042602) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293661) (lf 864791188308705334) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277897) (lf 1130511268005314572) (lf 13356277897) (lf 13356277897)) (node (lf 2056439) (lf 8781325796003048243212) (lf 2056439) (lf 2056439)) (lf 3892674571)) (node (node (lf 90067113590792198824411146) (lf 1116998268757737530) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 1103472079396962336) (lf 14430150867) (lf 14430150867)) (node (lf 140203773386943) (lf 828750302432985110) (lf 140203773386943) (lf 140203773386943)) (lf 136347495776267)))) (node (node (node (node (lf 286727) (lf 7084369465202851627036) (lf 286727) (lf 286727)) (node (lf 4228243495) (lf 1035947767908483130) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1130525562998865952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 909828289865531414) (lf 3285391) (lf 3285391))) (node (node (lf 5435957261) (lf 864791188308672556) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297269) (lf 1144026463994724428) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321435) (lf 138002669437008) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 8191264183819008819232) (lf 3375413) (lf 3375413))) (node (node (lf 14698111123) (lf 1117018059967332396) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1103464381204840456) (lf 13356277955) (lf 13356277955)) (node (lf 197920146923622) (lf 7674566185375712411656) (lf 197920146923622) (lf 197920146923622)) (node (lf 3391845) (lf 7674755358550294872112) (lf 3391845) (lf 3391845))) (node (node (lf 1017911383462019235) (lf 7896125297933001785398) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 119860459299010) (lf 1130507970007253012) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679)) (lf 100059450884107))) (node (node (node (lf 872488965) (lf 7896071240443822080028) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 1144050653250650170) (lf 3959873587) (lf 3959873587)) (node (lf 1761493) (lf 1130534359360454692) (lf 1761493) (lf 1761493)) (node (lf 3195149) (lf 936831192845123606) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 126450682773548) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 8265123247394833252438) (lf 12953559221) (lf 12953559221)) (node (lf 15101304993) (lf 138001460822078) (lf 15101304993) (lf 15101304993)) (node (lf 3277119) (lf 7674737337554715590692) (lf 3277119) (lf 3277119))) (node (node (lf 121506572230797) (lf 981883680853540916) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543875) (lf 1103486371437723656) (lf 15369543875) (lf 15369543875)) (node (lf 69826438324271) (lf 7453340364479616499720) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506547) (lf 114361558171728) (lf 3506547) (lf 3506547))) (node (node (lf 10846928735012479320070) (lf 963870382929657910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936861435992506508) (lf 1130500273559961622) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372063017957162926262) (lf 8191075026037589147668) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 139646432919563))) (node (node (node (lf 11074183301) (lf 8265105201110486532124) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 9150566950839874437184) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558295504352788506) (lf 138000520839210) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490073) (lf 7453340374375221149722) (lf 3490073) (lf 3490073))) (node (node (lf 117110136283269) (lf 981896874993221676) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732696719070832541742) (lf 9372062999808240975958) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 1071957877524906022) (lf 3260743) (lf 3260743))) (node (node (lf 1564833) (lf 8412697181293080428596) (lf 1564833) (lf 1564833)) (node (lf 56630151012419) (lf 1130484879725854732) (lf 56630151012419) (lf 56630151012419)) (node (lf 17181573296) (lf 828743704692031500) (lf 17181573296) (lf 17181573296)) (node (lf 3441023) (lf 8781587036667273412678) (lf 3441023) (lf 3441023))) (node (node (lf 11879620745) (lf 1035927976967716918) (lf 11879620745) (lf 11879620745)) (node (lf 1513254010252525584) (lf 1130493676758532122) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007261) (lf 999900282278887444) (lf 2007261) (lf 2007261)) (lf 1008926169741606923))) (node (node (node (lf 42334217805837) (lf 1144000075715657756) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 8043735291414593568844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8265136760400524181660) (lf 1130511270421233712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162407) (lf 7305703374689027883040) (lf 3162407) (lf 3162407))) (node (node (lf 1543675913) (lf 1008923970718318636) (lf 1543675913) (lf 1543675913)) (node (lf 106115557171377) (lf 9371981940512506298464) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 666607518621007880) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 909831583300042794) (lf 3424599) (lf 3424599))) (node (node (lf 10625756967207516209168) (lf 1008906378532044854) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1712325) (lf 1130517865075179532) (lf 1712325) (lf 1712325)) (node (lf 2056419) (lf 7010483400919983849484) (lf 2056419) (lf 2056419)) (lf 116553870049287)) (node (node (lf 26941055131685) (lf 1026932871938015290) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 134700912164896) (lf 14698602707) (lf 14698602707)) (node (lf 17249067257) (lf 7305649325995941199894) (lf 17249067257) (lf 17249067257)) (lf 85765799641116)))) (node (node (node (node (lf 286739) (lf 8412535038512355262492) (lf 286739) (lf 286739)) (node (lf 35737416622125) (lf 1035951066443415610) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 1130534359092019232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 1071957876451164182) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 1026920777309929516) (lf 3288604689) (lf 3288604689)) (node (lf 12953526453) (lf 9150548947436481200212) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 16845832296) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236557) (lf 1144040757645852716) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1103469878763061256) (lf 13624729795) (lf 13624729795)) (node (lf 7181262891) (lf 7674584199774221926408) (lf 7181262891) (lf 7181262891)) (node (lf 3228009) (lf 909831590682116158) (lf 3228009) (lf 3228009))) (node (node (lf 55528894275589) (lf 9150503894947532996662) (lf 55528894275589) (lf 55528894275589)) (node (lf 14631395522) (lf 134700107366420) (lf 14631395522) (lf 14631395522)) (node (lf 7986798647) (lf 8781541968785162420236) (lf 7986798647) (lf 7986798647)) (lf 1026920777309929483))) (node (node (node (lf 2483134469) (lf 9150449837458353291292) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 918839884214009920) (lf 12148170915) (lf 12148170915)) (node (lf 2040023) (lf 138001058676774) (lf 2040023) (lf 2040023)) (node (lf 3326221) (lf 7453205266386399789082) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465171) (lf 918839882200645676) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 9371927891819419615318) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005126304) (lf 1130525565414785092) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408193) (lf 936838889426518052) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638221) (lf 7527136372163099492404) (lf 103914654638221) (lf 103914654638221)) (node (lf 14295867589) (lf 1103490769484300296) (lf 14295867589) (lf 14295867589)) (node (lf 13503584176538181550126) (lf 7674755336560062316552) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3408249) (lf 7674728344649111994430) (lf 3408249) (lf 3408249))) (node (node (lf 88859811120685952352403462) (lf 8412697182392592056374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1130511268676403222) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214)) (lf 1008911876090232843))) (node (node (node (lf 188423) (lf 8265123215508996046876) (lf 188423) (lf 188423)) (node (lf 9002857885867424759956) (lf 1008911876761583680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029609626) (lf 134703462531114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 8191264180520473935898) (lf 3293467) (lf 3293467))) (node (node (lf 954862087049461892) (lf 112157300195372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325175) (lf 9371954915616207143002) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 1130534363252768862) (lf 6778560549) (lf 6778560549)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211))) (node (node (lf 1826971) (lf 9150593965840568942644) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 1103472078054785036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7453151215494289850380) (lf 811059) (lf 811059)) (node (lf 810733698323546123) (lf 936859780147445834) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 96768164659336) (lf 9372062982216054931510) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101206733) (lf 138001058578458) (lf 15101206733) (lf 15101206733)) (node (lf 2089087) (lf 7674737328758622568468) (lf 2089087) (lf 2089087)) (lf 1035951066443415559))) (node (node (node (lf 112710479093893) (lf 864790088797028396) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 9150548943038434689100) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 1130514568956166192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 909828290536620064) (lf 3309863) (lf 3309863))) (node (node (lf 153933104447496) (lf 1117010363385823276) (lf 153933104447496) (lf 153933104447496)) (node (lf 7121298999747529801888) (lf 1035953265735155812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941383) (lf 7453160220494521352200) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 936857579513495594) (lf 3391835) (lf 3391835))) (node (node (lf 123708011454621) (lf 1116992771199549494) (lf 123708011454621) (lf 123708011454621)) (node (lf 114362498449544) (lf 1130485979774369812) (lf 114362498449544) (lf 114362498449544)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763)) (lf 136347495268363)) (node (node (lf 3020251173) (lf 963886874261880890) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 134702523744288) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 828753600967917590) (lf 2105593) (lf 2105593)) (lf 963856087935975452)))) (node (node (node (node (lf 1204357) (lf 918820090991296540) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681342992) (lf 125351439925306) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 1103478676735262756) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 7453376400973216923670) (lf 3383707) (lf 3383707))) (node (node (lf 1543675923) (lf 1144014369366392876) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 9150566961834990714964) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1144037465621479638) (lf 1103490773108179006) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522871) (lf 891802890870800420) (lf 3522871) (lf 3522871))) (node (node (lf 1279039888305635348) (lf 7084369478396991160372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (node (lf 876621) (lf 7674593206973476683784) (lf 876621) (lf 876621)) (node (lf 3441003) (lf 909834889216999492) (lf 3441003) (lf 3441003))) (node (node (lf 15369281699) (lf 8412670160794827784246) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1103469879702585366) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 828744804740546580) (lf 16712130775) (lf 16712130775)) (lf 105557411708939))) (node (node (node (lf 4630814725) (lf 9150503880653881835548) (lf 4630814725) (lf 4630814725)) (node (lf 819754100241744018) (lf 9371900858127027437632) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040033) (lf 1130512369261789222) (lf 2040033) (lf 2040033)) (node (lf 3260687) (lf 101165404864538) (lf 3260687) (lf 3260687))) (node (node (lf 5704687637) (lf 1008911876090232876) (lf 5704687637) (lf 5704687637)) (node (lf 69823350956087) (lf 8486529212276024311894) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1103496271203270726) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 7453277330577507614758) (lf 3547567) (lf 3547567))) (node (node (lf 6936696433977169445004) (lf 918833287144243252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 1103496267042521096) (lf 14295801989) (lf 14295801989)) (node (lf 17248936145) (lf 936823496263729160) (lf 17248936145) (lf 17248936145)) (node (lf 3506553) (lf 7674755366246876266558) (lf 3506553) (lf 3506553))) (node (node (lf 126456052375714) (lf 8412724203990356328502) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 1130517865746268182) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 909808493555695636) (lf 2089211) (lf 2089211)) (lf 1026932871938015243))) (node (node (node (lf 1140924421) (lf 8412724189696705167388) (lf 1140924421) (lf 1140924421)) (node (lf 1499191) (lf 1026926275271098432) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 138002668585002) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 738678306798600224) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 981901273039798316) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047604256) (lf 9371981937213971415130) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 134155788370084) (lf 7453115184498247565320) (lf 134155788370084) (lf 134155788370084)) (node (lf 3244369) (lf 936839988938145830) (lf 3244369) (lf 3244369))) (node (node (lf 999903581619568790) (lf 9371972909123995729972) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 127008023044291) (lf 137998104870924) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056437) (lf 8781316788803793485836) (lf 2056437) (lf 2056437)) (lf 85769020735499)) (node (node (lf 32438747504683) (lf 981890277923356730) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 8191264177221939052564) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117018059967332363))) (node (node (node (lf 13691486349) (lf 981883680853491756) (lf 13691486349) (lf 13691486349)) (node (lf 7010591510958326464662) (lf 9371927886321861476428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 1130534360165761072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 7453340377673756033056) (lf 3244331) (lf 3244331))) (node (node (lf 32437539397651) (lf 119853881704492) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933327044768) (lf 9372063007504822370404) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846502) (lf 7453178234893030866952) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 111057654333482) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 7896071254737473241142) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 909804095509184524) (lf 2007269) (lf 2007269)) (lf 864790088797028363)) (node (node (lf 3020201997) (lf 1144030862041055290) (lf 3020201997) (lf 3020201997)) (node (lf 186922681647124) (lf 1130511269347491872) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105537) (lf 909809593067323414) (lf 2105537) (lf 2105537)) (lf 1116978477548273692))))) (node (node (node (node (node (lf 155653) (lf 8412526031313100505116) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 1144031961552699450) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1103496268653133856) (lf 117112149942421) (lf 117112149942421)) (node (lf 3219847) (lf 7674638250666331865110) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 1116991671687872556) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9371972922318135263308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913288357932668993614) (lf 138001998348358) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211569) (lf 7674737335355692335136) (lf 3211569) (lf 3211569))) (node (node (lf 10404369013426299748362) (lf 1144037459110920236) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 828750301493461000) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490145) (lf 7453376415266868084784) (lf 3490145) (lf 3490145))) (node (node (lf 15235063971) (lf 864791191127326774) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 134702523645972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495)) (lf 1026919677798285323))) (node (node (node (lf 1597603) (lf 1116978477548388380) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 1144040757645852730) (lf 3959857203) (lf 3959857203)) (node (lf 16577650839) (lf 1130514568150859812) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 8191264178321450680342) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 119852807700524) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 9371972926716181774420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556703776) (lf 1103503967247908926) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522875) (lf 7453340379872779288612) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 819754095341912116) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512599404548) (lf 1130500272620437512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 855785093397463048) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 936859785516154954) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436549) (lf 8265105215404137693238) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724033677) (lf 1130494776001740822) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 828750302298767380) (lf 16577781975) (lf 16577781975)) (lf 7114014727))) (node (node (node (lf 10000375941) (lf 9150539909450900865052) (lf 10000375941) (lf 10000375941)) (node (lf 169328347742228) (lf 8265123235300205346880) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275530) (lf 137999850209318) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 7453277323980437848090) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626117) (lf 1144019866924613676) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732417495893935570990) (lf 9371981935014948159574) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504007363) (lf 1103496271471706186) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 936849888703545382) (lf 3162439) (lf 3162439))) (node (node (lf 8117414157133615890572) (lf 8412679166894570913844) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 137997836943368) (lf 125908377182341) (lf 125908377182341)) (node (lf 17181819056) (lf 6124985642184786214924) (lf 17181819056) (lf 17181819056)) (node (lf 3359103) (lf 7674755370644922777670) (lf 3359103) (lf 3359103))) (node (node (lf 11879637129) (lf 1026920777712959542) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1103512760656707606) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 891813891221798932) (lf 2105589) (lf 2105589)) (lf 1117009263874179083))) (node (node (node (lf 352267) (lf 9150611967044938924060) (lf 352267) (lf 352267)) (node (lf 11437512784544503578662) (lf 1116998268758081600) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 1103486374122078256) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 855771894291709984) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 1117009263874179116) (lf 14429905047) (lf 14429905047)) (node (lf 106115691389105) (lf 1026943867457142880) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616103) (lf 7453151213295266594824) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 114361557975082) (lf 3490133) (lf 3490133))) (node (node (lf 4362346513) (lf 918834384642457654) (lf 4362346513) (lf 4362346513)) (node (lf 1712327) (lf 1103490769752735756) (lf 1712327) (lf 1712327)) (node (lf 2023651) (lf 693631311247785996) (lf 2023651) (lf 2023651)) (lf 105557411594251)) (node (node (lf 90068884478223274941366282) (lf 1144019866924613690) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1130493677161185312) (lf 14698586323) (lf 14698586323)) (node (lf 9445881521099734106334) (lf 7453205264187376533526) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 139646433312779)))) (node (node (node (node (lf 155659) (lf 7527091322972686172188) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 119853881704506) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 134700912672800) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 936849887629803542) (lf 3293443) (lf 3293443))) (node (node (lf 2214731785) (lf 918834384642424876) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 9372062994310682837068) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862871) (lf 134705074077790) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391797) (lf 909815092638990368) (lf 3391797) (lf 3391797))) (node (node (lf 119857237680274) (lf 1144039658134208556) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624713411) (lf 1130485978969063432) (lf 13624713411) (lf 13624713411)) (node (lf 197920146923620) (lf 720650714149552136) (lf 197920146923620) (lf 197920146923620)) (node (lf 3457383) (lf 8191264192615101841456) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 8043699250522946633782) (lf 1351717) (lf 1351717)) (node (lf 13691871426) (lf 1103490770289606676) (lf 13691871426) (lf 13691871426)) (node (lf 8523800663) (lf 7453340366678639755276) (lf 8523800663) (lf 8523800663)) (lf 864791188308672523))) (node (node (node (lf 1409359877) (lf 8043645193033766928412) (lf 1409359877) (lf 1409359877)) (node (lf 3959840803) (lf 7896125303430559924288) (lf 3959840803) (lf 3959840803)) (node (lf 16711868629) (lf 137999849701414) (lf 16711868629) (lf 16711868629)) (node (lf 3244301) (lf 8781587010278994346006) (lf 3244301) (lf 3244301))) (node (node (lf 7748434236364146507923) (lf 7114014764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 8412697199984778100822) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 1130534361105285182) (lf 17248821457) (lf 17248821457)) (node (lf 3309887) (lf 8781541981979301953572) (lf 3309887) (lf 3309887))) (node (node (lf 88521223348365) (lf 1026919677798334516) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 1130507969201946632) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291535) (lf 7453367386077380771848) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539315) (lf 1071971072872398928) (lf 3539315) (lf 3539315))) (node (node (lf 10847144907794593103878) (lf 9150548930943806783542) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 990906280989769868) (lf 134702523662358) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 720657311219318804) (lf 2039929) (lf 2039929)) (lf 954868679756480523))) (node (node (node (lf 13221666949) (lf 8412679153700431380508) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 9371927879724791709760) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 16845832234) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7453367395972985421850) (lf 3195163) (lf 3195163))) (node (node (lf 810733704834072708) (lf 1008918473160097836) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575607) (lf 8412724223781565628506) (lf 12953575607) (lf 12953575607)) (node (lf 57731139264549) (lf 1130525566220091472) (lf 57731139264549) (lf 57731139264549)) (node (lf 3293511) (lf 7453340380972290916390) (lf 3293511) (lf 3293511))) (node (node (lf 1826977) (lf 9150566944242804670516) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1130485979237498892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (node (lf 3506559) (lf 8781650087062056714310) (lf 3506559) (lf 3506559))) (node (node (lf 12416491657) (lf 9371981917422762115126) (lf 12416491657) (lf 12416491657)) (node (lf 1513262256791076880) (lf 1130494776270176282) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007229) (lf 101165002719252) (lf 2007229) (lf 2007229)) (lf 1117012562409111563))) (node (node (node (lf 80999653353768227677749252) (lf 9372062967922403770396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957911) (lf 954875278302806092) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1103490772168654896) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 7453277327278972731424) (lf 3211559) (lf 3211559))) (node (node (lf 2214780937) (lf 1026938369496236076) (lf 2214780937) (lf 2214780937)) (node (lf 106115288670369) (lf 1117015860944126048) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214755541699262988326) (lf 675614713715015688) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 936853181466918954) (lf 3490135) (lf 3490135))) (node (node (lf 12953329821) (lf 1026920777309962294) (lf 12953329821) (lf 12953329821)) (node (lf 14027366537) (lf 1130525561656688652) (lf 14027366537) (lf 14027366537)) (node (lf 2056403) (lf 7305631306099873546252) (lf 2056403) (lf 2056403)) (lf 119852807585799)) (node (node (lf 26941055131661) (lf 1035940071326974010) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 137999447048224) (lf 14430134467) (lf 14430134467)) (node (lf 2105599) (lf 7453223278585886048278) (lf 2105599) (lf 2105599)) (lf 864776894657429532)))) (node (node (node (node (lf 548883) (lf 819740901202378780) (lf 548883) (lf 548883)) (node (lf 35737416605713) (lf 123152416636986) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104419007622332438) (lf 1130494776941264932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 7453340372176197894166) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 1035927976698888236) (lf 5436088337) (lf 5436088337)) (node (lf 136902151184565) (lf 9371909876321398472788) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070935) (lf 138004682702958) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 136347495776300) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 1130491476527284232) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 936853188446388286) (lf 3309929) (lf 3309929))) (node (node (lf 10773132750418740527108) (lf 9371864823832450269238) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 137998642249748) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7674755338759085572108) (lf 7986667575) (lf 7986667575)) (lf 100062672109575))) (node (node (node (lf 4630618117) (lf 9371810766343270563868) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 9150503900445091135552) (lf 12148170899) (lf 12148170899)) (node (lf 1843413) (lf 1103486373450989606) (lf 1843413) (lf 1843413)) (node (lf 3162383) (lf 7453223280784909303834) (lf 3162383) (lf 3162383))) (node (node (lf 3557007381) (lf 954868679756480556) (lf 3557007381) (lf 3557007381)) (node (lf 35738356244535) (lf 8412724221582542372950) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1130534361507938372) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 101166210170918) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682637) (lf 8412580087702768582708) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369609413) (lf 1130512367248523272) (lf 15369609413) (lf 15369609413)) (node (lf 110621361574202983892762670) (lf 8191264170624869285896) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3424633) (lf 7453376422963449479230) (lf 3424633) (lf 3424633))) (node (node (lf 12282290339) (lf 981884781439172662) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 1130512368188047382) (lf 5436465223) (lf 5436465223)) (node (lf 25233924200) (lf 7453232284685629177876) (lf 25233924200) (lf 25233924200)) (lf 105560230330375))) (node (node (node (lf 319495) (lf 8412697168098940895260) (lf 319495) (lf 319495)) (node (lf 9002839869819446395028) (lf 9150593972437638709312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 138001997414442) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375389) (lf 909811794104107034) (lf 3375389) (lf 3375389))) (node (node (lf 954862087519248516) (lf 1117004865827602476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 139650863194294) (lf 1026940568922259546) (lf 139650863194294) (lf 139650863194294)) (node (lf 13134550210374361710628) (lf 134706147213416) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260747) (lf 8781541983078813581350) (lf 3260747) (lf 3260747))) (node (node (lf 1564823) (lf 8486529193584326639668) (lf 1564823) (lf 1564823)) (node (lf 14430036163) (lf 1130493675819008012) (lf 14430036163) (lf 14430036163)) (node (lf 679987) (lf 7674512144379207122956) (lf 679987) (lf 679987)) (node (lf 1008892084880637963) (lf 8781587038866296668234) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 101166211170440) (lf 918839882200645690) (lf 101166211170440) (lf 101166211170440)) (node (lf 1843409) (lf 1130507970409906202) (lf 1843409) (lf 1843409)) (node (lf 69826975096895) (lf 891794097059708948) (lf 69826975096895) (lf 69826975096895)) (lf 123152416636939))) (node (node (node (lf 10470137988) (lf 918833285130780716) (lf 10470137988) (lf 10470137988)) (node (lf 135802102669463) (lf 8412697194487219961932) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701911) (lf 1103503966308384816) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 101165808025632) (lf 3326247) (lf 3326247))) (node (node (lf 153933775552520) (lf 1144031961552699436) (lf 153933775552520) (lf 153933775552520)) (node (lf 9445602264933595545776) (lf 9371981942711529554020) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941351) (lf 7674521149379438624776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 1071965570347876394) (lf 3440987) (lf 3440987))) (node (node (lf 123158188531868) (lf 1144014369366425654) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663051) (lf 1130488178797658132) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691)) (lf 139646432804875)) (node (node (lf 26941055082509) (lf 1008922871206674490) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 138001058627616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018081) (lf 7453232285785140805654) (lf 17249018081) (lf 17249018081)) (lf 981870486713892892)))) (node (node (node (node (lf 1335429) (lf 963856087936090140) (lf 1335429) (lf 1335429)) (node (lf 1369129474381430800) (lf 1117018059967332410) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14967038151) (lf 1130500274499485732) (lf 14967038151) (lf 14967038151)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 1812111379) (lf 105557411708972) (lf 1812111379) (lf 1812111379)) (node (lf 34638576115755) (lf 8412724220483030745172) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1130512370872401982) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 909817289648717860) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635340) (lf 7896026217641687826484) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 1130494775062216712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 876589) (lf 891787497708011528) (lf 876589) (lf 876589)) (node (lf 3211631) (lf 936856486981271620) (lf 3211631) (lf 3211631))) (node (node (lf 125906229436579) (lf 954863183674900534) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 1130491477466808342) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 7453160227091591118868) (lf 16712130743) (lf 16712130743)) (lf 116553870163975))) (node (node (node (lf 9463472261) (lf 7896161312436369653788) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 8043744292016778559552) (lf 1482805) (lf 1482805)) (node (lf 136354475983060) (lf 1130514568285077542) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293455) (lf 909811792090578970) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 1026926274868150316) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956079) (lf 1026938369899003990) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181459523) (lf 1130517868967493702) (lf 7181459523) (lf 7181459523)) (node (lf 3178821) (lf 855785095410728998) (lf 3178821) (lf 3178821))) (node (node (lf 8117288054694580748428) (lf 8412670159695316156468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369543813) (lf 1130517864806744072) (lf 15369543813) (lf 15369543813)) (node (lf 17248936113) (lf 5534689831825006821388) (lf 17248936113) (lf 17248936113)) (node (lf 3539321) (lf 8191264200311683235902) (lf 3539321) (lf 3539321))) (node (node (lf 11879637157) (lf 1008906379203444790) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 1103503964563554326) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 828759098391920660) (lf 2056411) (lf 2056411)) (lf 963886874261880843))) (node (node (node (lf 1188959098322862084) (lf 1008892085552283676) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239992635415) (lf 9371972915721065496640) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853197) (lf 138003608223786) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 828753601639006240) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044238822162438) (lf 1008922871206674476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028272) (lf 1117012562409242714) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 6051198663690790535176) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342673) (lf 909823886718533674) (lf 3342673) (lf 3342673))) (node (node (lf 1318945) (lf 1035926877456089140) (lf 1318945) (lf 1318945)) (node (lf 126458200121538) (lf 1103478675124649996) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007267) (lf 7305586270103599759372) (lf 2007267) (lf 2007267)) (lf 1116978477548142603)) (node (node (lf 58827831877675) (lf 1026926274868150330) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1130517866014703642) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 909808495569223700) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1144039658134208519))) (node (node (node (lf 385041) (lf 1008905279020367916) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 134702926594110) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260715) (lf 7674701306558673305632) (lf 3260715) (lf 3260715))) (node (node (lf 50031738724379) (lf 1117012562409111596) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 1117019159479009382) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071983720075411622) (lf 7674539163777948139528) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 8043645207327418089526) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1130493676355878932) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 76972793610252) (lf 2007253) (lf 2007253)) (lf 954862082686615563)) (node (node (lf 3288719403) (lf 981902372551442490) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1103490771094913056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248821441) (lf 936831191234199574) (lf 17248821441) (lf 17248821441)) (lf 1144000075715149852))))) (node (node (node (node (node (lf 286725) (lf 810733701947621404) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 1008926169741606970) (lf 4228243499) (lf 4228243499)) (node (lf 14832803989) (lf 1130517866417356832) (lf 14832803989) (lf 14832803989)) (node (lf 3227907) (lf 8781442895090918227990) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 1144013269854748716) (lf 2214731789) (lf 2214731789)) (node (lf 106115288719541) (lf 1035940071595622476) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357382577635406) (lf 138002266783818) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244337) (lf 8781541979780278698016) (lf 3244337) (lf 3244337))) (node (node (lf 14698127515) (lf 1035953265466703916) (lf 14698127515) (lf 14698127515)) (node (lf 5570650179) (lf 1103463281693196296) (lf 5570650179) (lf 5570650179)) (node (lf 197919140266084) (lf 7305631303900850290696) (lf 197919140266084) (lf 197919140266084)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 12013854883) (lf 9150449851752004452406) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 138001058529300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479)) (lf 1116991671687872523))) (node (node (node (lf 106663500726404) (lf 1144000075715264540) (lf 106663500726404) (lf 106663500726404)) (node (lf 3557187619) (lf 136347495776314) (lf 3557187619) (lf 3557187619)) (node (lf 9076798001593970114710) (lf 1130525563267301412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 909809595080851478) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 123151745237036) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814563866) (lf 1117009263874359380) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101321425) (lf 1130525565012131902) (lf 15101321425) (lf 15101321425)) (node (lf 3211583) (lf 7674728330355460833316) (lf 3211583) (lf 3211583))) (node (node (lf 86322065875085) (lf 9150404814656219037748) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 134702523547656) (lf 13758931139) (lf 13758931139)) (node (lf 69826438324327) (lf 909828288926007304) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 999910180299456586) (lf 3359091) (lf 3359091))) (node (node (lf 1026919682161262724) (lf 8412679167994082541622) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121510062301325) (lf 134700241076246) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 7453205263087864905748) (lf 16577781943) (lf 16577781943)) (lf 7114014731))) (node (node (node (lf 11074117765) (lf 9371900838335818137628) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 8412697187890150195264) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275482) (lf 1130534359494672422) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 909828290133966874) (lf 3293463) (lf 3293463))) (node (node (lf 117108525670533) (lf 954875276826345516) (lf 117108525670533) (lf 117108525670533)) (node (lf 11732696719620923932718) (lf 1117010363385987158) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15504007331) (lf 1130517869235929162) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 999900283486847014) (lf 3211591) (lf 3211591))) (node (node (lf 1319067) (lf 963869283418030132) (lf 1319067) (lf 1319067)) (node (lf 8412670172895966150788) (lf 1103512759717183496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15973613744) (lf 666609713483513868) (lf 15973613744) (lf 15973613744)) (node (lf 3383707) (lf 8191264204709729747014) (lf 3383707) (lf 3383707))) (node (node (lf 12416508041) (lf 9150611981338590085174) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 1130534358420930582) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 909828289731313684) (lf 2105565) (lf 2105565)) (lf 981902372551442443))) (node (node (node (lf 614411) (lf 9371972895929856196636) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 1144019866924957760) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 1130507971886301232) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 891800691847544864) (lf 3195173) (lf 3195173))) (node (node (lf 117659959222418) (lf 1144030862041055276) (lf 117659959222418) (lf 117659959222418)) (node (lf 141300197744825) (lf 9150612004428334268512) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731273252903) (lf 7674512142180183867400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 12348882986) (lf 3539285) (lf 3539285))) (node (node (lf 6510092321) (lf 963870381587251254) (lf 6510092321) (lf 6510092321)) (node (lf 14027382921) (lf 1130512367516958732) (lf 14027382921) (lf 14027382921)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635)) (lf 112155286667271)) (node (node (lf 90068884532267570048622602) (lf 954875276826345530) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916739) (lf 1103473178908606496) (lf 14295916739) (lf 14295916739)) (node (lf 9445881521099734106302) (lf 7674566193072293806102) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1144050653250650123)))) (node (node (node (node (lf 286731) (lf 8043600157037493141532) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 1144034160575987770) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 137999447556128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 954863182198259756) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 8265105231896812109908) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321431) (lf 138003608961118) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 8781559994178788212768) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 126450951569452) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1103466580228128776) (lf 14161584323) (lf 14161584323)) (node (lf 7449960523) (lf 6125057697579801018376) (lf 7449960523) (lf 7449960523)) (node (lf 3178857) (lf 909823888732012592) (lf 3178857) (lf 3178857))) (node (node (lf 55528894275619) (lf 8412634131997808754742) (lf 55528894275619) (lf 55528894275619)) (node (lf 14631403723) (lf 1130512368053829652) (lf 14631403723) (lf 14631403723)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631)) (lf 954863182198259723))) (node (node (node (lf 2483101701) (lf 8412580074508629049372) (lf 2483101701) (lf 2483101701)) (node (lf 3959840787) (lf 8412634137495366893632) (lf 3959840787) (lf 3959840787)) (node (lf 1843415) (lf 1130500274633703462) (lf 1843415) (lf 1843415)) (node (lf 3260685) (lf 720660605593452570) (lf 3260685) (lf 3260685))) (node (node (lf 1220629) (lf 136347495383084) (lf 1220629) (lf 1220629)) (node (lf 12685058205) (lf 981902373625217110) (lf 12685058205) (lf 12685058205)) (node (lf 15101206689) (lf 1103490773510832196) (lf 15101206689) (lf 15101206689)) (node (lf 3350935) (lf 7674755351953225105444) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638229) (lf 98963160514612) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907840311491) (lf 1103489669972656136) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438291503) (lf 7453376393276635529224) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 122058139566174) (lf 3252619) (lf 3252619))) (node (node (lf 10847144912192639614982) (lf 9371909859828724056118) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 138001058545686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 7453223277486374420500) (lf 206716307161192) (lf 206716307161192)) (lf 963875879145439243))) (node (node (node (lf 13221798021) (lf 963856089278496796) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 8412724209487914467392) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675210) (lf 138001460477994) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 7453376403172240179226) (lf 3244315) (lf 3244315))) (node (node (lf 954848892909928580) (lf 1026932871938015276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 1008926170412744794) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 134704133898320) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 7674728331454972461094) (lf 3342663) (lf 3342663))) (node (node (lf 1269911) (lf 8412724202890844700724) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1130488178260787212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (node (lf 3539327) (lf 1071965570348154950) (lf 3539327) (lf 3539327))) (node (node (lf 12416589961) (lf 1116992771199942710) (lf 12416589961) (lf 12416589961)) (node (lf 15101206733) (lf 137999044395034) (lf 15101206733) (lf 15101206733)) (node (lf 1810621) (lf 7453340371076686266388) (lf 1810621) (lf 1810621)) (lf 1026943867054456839))) (node (node (node (lf 81000833945388945089052676) (lf 819754091852234796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 8412679180088710447180) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1130512369932877872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 855785095008075808) (lf 3227943) (lf 3227943))) (node (node (lf 2214764553) (lf 1035945568885194796) (lf 2214764553) (lf 2214764553)) (node (lf 141300197695665) (lf 1144037459111002208) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539287) (lf 909834881834975274) (lf 3539287) (lf 3539287))) (node (node (lf 15100813469) (lf 1035927976698921014) (lf 15100813469) (lf 15100813469)) (node (lf 1613961) (lf 1130534357749841932) (lf 1613961) (lf 1613961)) (node (lf 2056371) (lf 7453205258689818394636) (lf 2056371) (lf 2056371)) (lf 123151745122315)) (node (node (lf 3288703019) (lf 112157300195386) (lf 3288703019) (lf 3288703019)) (node (lf 14430134419) (lf 1103478676466827296) (lf 14430134419) (lf 14430134419)) (node (lf 17249067233) (lf 7674584207470803320854) (lf 17249067233) (lf 17249067233)) (lf 918820090991181852)))) (node (node (node (node (lf 548899) (lf 9150404801462079504412) (lf 548899) (lf 548899)) (node (lf 11215908654132681342992) (lf 1144037459110920250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248573974) (lf 134701180600356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 7453367393773962166294) (lf 3514795) (lf 3514795))) (node (node (lf 5436219409) (lf 100062672109612) (lf 5436219409) (lf 5436219409)) (node (lf 16711622837) (lf 8412697198885266473044) (lf 16711622837) (lf 16711622837)) (node (lf 17114587355) (lf 1103489673596534846) (lf 17114587355) (lf 17114587355)) (node (lf 3408183) (lf 7453232293481722200100) (lf 3408183) (lf 3408183))) (node (node (lf 18143888187405) (lf 139646433312812) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 1103472077786349576) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164155175485482) (lf 7305658325498614562824) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342697) (lf 999903583229689918) (lf 3342697) (lf 3342697))) (node (node (lf 10773348923200854310916) (lf 7896161326730020814902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1130534358286712852) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 8191264172823892541452) (lf 17114800375) (lf 17114800375)) (lf 100062672109579))) (node (node (node (lf 2483200005) (lf 8412634117704157593628) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 8412670166292385923136) (lf 12282388643) (lf 12282388643)) (node (lf 16711950549) (lf 1130507971215212582) (lf 16711950549) (lf 16711950549)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535))) (node (node (lf 5704491029) (lf 963875879145439276) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 1008923971389489238) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 1103492972668338246) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 909818389160345638) (lf 3506497) (lf 3506497))) (node (node (lf 103914386137229) (lf 864790091615698996) (lf 103914386137229) (lf 103914386137229)) (node (lf 13758931077) (lf 1103492968507588616) (lf 13758931077) (lf 13758931077)) (node (lf 17114718439) (lf 909801898499457032) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 7674737351848366751806) (lf 3449251) (lf 3449251))) (node (node (lf 15503515811) (lf 9150566945342316298294) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 16712130745) (lf 7674593213570546450452) (lf 16712130745) (lf 16712130745)) (lf 105560230330379))) (node (node (node (lf 581639) (lf 9150566931048665137180) (lf 581639) (lf 581639)) (node (lf 9002857884217955877012) (lf 9371954901322555981888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 134703730999338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 8781559990880253329434) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1144026463994478636) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 138004682096744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 7674755353052736733222) (lf 3178833) (lf 3178833))) (node (node (lf 1826967) (lf 1026919678201331764) (lf 1826967) (lf 1826967)) (node (lf 15503777987) (lf 1130494775330652172) (lf 15503777987) (lf 15503777987)) (node (lf 1666396739890462770) (lf 8191020978444014092300) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1026906483658555399) (lf 8781650089261079969866) (lf 1026906483658555399) (lf 1026906483658555399))) (node (node (lf 101166882275464) (lf 954868679756480570) (lf 101166882275464) (lf 101166882275464)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 8781541973183208931348) (lf 69826438225983) (lf 69826438225983)) (lf 1117015860944044043))) (node (node (node (lf 112160656171140) (lf 954862082686615596) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015642841239) (lf 981896876067078220) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701903) (lf 1130525564072607792) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7231979448788838760480) (lf 3162411) (lf 3162411))) (node (node (lf 153933775536136) (lf 1008926169741606956) (lf 153933775536136) (lf 153933775536136)) (node (lf 9445602264933595545760) (lf 1117018059967381604) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 675614717875765256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 936859778536783914) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 7527136373262611120182) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 1103469879568367636) (lf 58829174317131) (lf 58829174317131)) (node (lf 9224480056518695862450) (lf 101164465340428) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 819754091852234763)) (node (node (lf 3288703013) (lf 1026937269984591930) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1103486373048336416) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 7674593214670058078230) (lf 17249018049) (lf 17249018049)) (lf 1026906483658686492)))) (node (node (node (node (lf 1597573) (lf 981870486714007580) (lf 1597573) (lf 1597573)) (node (lf 1581233) (lf 1144039658134208570) (lf 1581233) (lf 1581233)) (node (lf 14967038103) (lf 134702523777060) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 8191246163922941165590) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 112155286781996) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 1008922871877861460) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 1103492972131467326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 936838887815594020) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 8043600170231632674868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 134699301552136) (lf 1613893) (lf 1613893)) (node (lf 827469) (lf 909801896485928968) (lf 827469) (lf 827469)) (node (lf 3285391) (lf 909835988728627270) (lf 3285391) (lf 3285391))) (node (node (lf 12148056197) (lf 9150539923744552026166) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 1103472078725873686) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 7674521155976508391444) (lf 17114783975) (lf 17114783975)) (lf 116553870163979))) (node (node (node (lf 10000343173) (lf 8043735265026314502172) (lf 10000343173) (lf 10000343173)) (node (lf 169328347856932) (lf 8412679173491640680512) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 1130517866820010022) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 936833390257455130) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626131) (lf 1035933474257109036) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576148527) (lf 9150611998930776129622) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1130525565549002822) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205))) (node (node (lf 8117414157133615939732) (lf 954862084163272756) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 1103503963624030216) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040730801) (lf 5682263784414951669772) (lf 16040730801) (lf 16040730801)) (node (lf 3187075) (lf 909831585313407038) (lf 3187075) (lf 3187075))) (node (node (lf 12416508069) (lf 9150593966940080570422) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 1130525562327777302) (lf 7449731147) (lf 7449731147)) (node (lf 2105595) (lf 7453277320681902964756) (lf 2105595) (lf 2105595)) (lf 981901273039798283))) (node (node (node (lf 1122437) (lf 9150593952646429409308) (lf 1122437) (lf 1122437)) (node (lf 34638307581975) (lf 1035933474525855808) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 16845176874) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 7010510433512864399392) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 1026937269984591916) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 1144034160576118874) (lf 175926223028256) (lf 175926223028256)) (node (lf 134155788124324) (lf 6124985639985762959368) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375445) (lf 104465953177642) (lf 3375445) (lf 3375445))) (node (node (lf 4362346525) (lf 1116991671688314932) (lf 4362346525) (lf 4362346525)) (node (lf 14027382981) (lf 1130500272888872972) (lf 14027382981) (lf 14027382981)) (node (lf 2007251) (lf 7453160222693544607756) (lf 2007251) (lf 2007251)) (lf 98959536521227)) (node (node (lf 58827026554915) (lf 1035933474257109050) (lf 58827026554915) (lf 58827026554915)) (node (lf 5839151171) (lf 1130525562596212762) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884026638398) (lf 936830093333495828) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1144039658134208523))) (node (node (node (lf 647185) (lf 1026919677798285356) (lf 647185) (lf 647185)) (node (lf 9076653869361651925142) (lf 1008918473831350348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 138001461477438) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 7453367399271520305184) (lf 3309867) (lf 3309867))) (node (node (lf 10404224881745549475850) (lf 1144034160575987756) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 6051252706886319079432) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375457) (lf 909828291610361904) (lf 3375457) (lf 3375457))) (node (node (lf 87650737709102135901454371) (lf 8265006136212335362102) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 58829979607107) (lf 1103473178103300116) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007221) (lf 7453277316283856453644) (lf 2007221) (lf 2007221)) (lf 963869282075574283)) (node (node (lf 3288719399) (lf 1008923970718318650) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1130512368859136032) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 1071939182068580374) (lf 3162371) (lf 3162371)) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 548869) (lf 9150395794262824747036) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1026940568519524410) (lf 7449468971) (lf 7449468971)) (node (lf 14295802005) (lf 1103503965234642976) (lf 14295802005) (lf 14295802005)) (node (lf 3252619) (lf 855785094336987158) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 100059450884140) (lf 3288473613) (lf 3288473613)) (node (lf 12416639157) (lf 1117004865827848268) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 134704134553680) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309873) (lf 7674755349754201849888) (lf 3309873) (lf 3309873))) (node (node (lf 120407060603027) (lf 125351439925292) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644392003) (lf 1130484879457419272) (lf 6644392003) (lf 6644392003)) (node (lf 1621361843598311524) (lf 7453205256490795139080) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3539297) (lf 8781541988576371720240) (lf 3539297) (lf 3539297))) (node (node (lf 15235080355) (lf 9371810780636921724982) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 1103486372243030036) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147447) (lf 101164465848332) (lf 8121147447) (lf 8121147447)) (lf 1144013269854748683))) (node (node (node (lf 1089541) (lf 7822284264148849655836) (lf 1089541) (lf 1089541)) (node (lf 3557187603) (lf 139646433312826) (lf 3557187603) (lf 3557187603)) (node (lf 15101255893) (lf 134701181108260) (lf 15101255893) (lf 15101255893)) (node (lf 3178765) (lf 8781559988681230073878) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 125351036928044) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1144030862041235540) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321377) (lf 134702925938750) (lf 15101321377) (lf 15101321377)) (node (lf 3244351) (lf 7453376408669798318116) (lf 3244351) (lf 3244351))) (node (node (lf 103914386186381) (lf 864790088797077556) (lf 103914386186381) (lf 103914386186381)) (node (lf 14295802051) (lf 138001058430984) (lf 14295802051) (lf 14295802051)) (node (lf 69826438324303) (lf 999900281473581064) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 111063023288394) (lf 3391859) (lf 3391859))) (node (node (lf 1368103) (lf 8486466144289054965814) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 137998775959574) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577650871) (lf 7674566191972782178324) (lf 16577650871) (lf 16577650871)) (lf 136347495383051))) (node (node (node (lf 13221601413) (lf 8043744272225569259548) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 981890278997311552) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 134701985955882) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 101165405372442) (lf 3408153) (lf 3408153))) (node (node (lf 117110136348821) (lf 963882476215304236) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732696719620923899950) (lf 1144031961552863318) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1035953273856082082) (lf 1130525565817438282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 101166210678822) (lf 3227975) (lf 3227975))) (node (node (lf 1319063) (lf 9150548929844295155764) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 140753461969072) (lf 6493920523659648335884) (lf 140753461969072) (lf 140753461969072)) (node (lf 3408255) (lf 8781560015069509140550) (lf 3408255) (lf 3408255))) (node (node (lf 12416589989) (lf 9371972910223507357750) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 1130491477735243802) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105533) (lf 936849887495585812) (lf 2105533) (lf 2105533)) (lf 1008923970718318603))) (node (node (node (lf 1155085) (lf 1116978477548781596) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 9372062987713613070400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 1103489672657010736) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 909815090625462304) (lf 3227941) (lf 3227941))) (node (node (lf 2214780949) (lf 981902372551442476) (lf 2214780949) (lf 2214780949)) (node (lf 106115691323553) (lf 9371972933313251541088) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 8191020976244990836744) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 891817184522125354) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293649) (lf 981884780365168694) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630345) (lf 1130514566540247052) (lf 1630345) (lf 1630345)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603)) (lf 112155286667275)) (node (node (lf 90068884532267569981440010) (lf 981896874993221690) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916691) (lf 1130494776672829472) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099733975230) (lf 720658410730946582) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 810733698323677212)))) (node (node (node (node (lf 548875) (lf 8264961085922410414108) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 1026943867054456890) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672326) (lf 1103512761327796256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 101165136936982) (lf 3326211) (lf 3326211))) (node (node (lf 5435957257) (lf 981884780365135916) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 8412679184486756958292) (lf 16711622839) (lf 16711622839)) (node (lf 17114603743) (lf 16443179112) (lf 17114603743) (lf 17114603743)) (node (lf 3506485) (lf 936836690403262496) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236565) (lf 1117019159478976556) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1130488177992351752) (lf 15235326147) (lf 15235326147)) (node (lf 7449960491) (lf 7453223270889304653832) (lf 7449960491) (lf 7449960491)) (node (lf 3211625) (lf 891817192172601406) (lf 3211625) (lf 3211625))) (node (node (lf 55528894341157) (lf 918834386655871030) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860459299010) (lf 1130525562193559572) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679)) (lf 1008906378532012043))) (node (node (node (lf 4630585349) (lf 864776897476165660) (lf 4630585349) (lf 4630585349)) (node (lf 12282405043) (lf 8486421113790339317824) (lf 12282405043) (lf 12282405043)) (node (lf 16711950551) (lf 134702523793446) (lf 16711950551) (lf 16711950551)) (node (lf 3293453) (lf 7010483408616565243930) (lf 3293453) (lf 3293453))) (node (node (lf 3556941843) (lf 139646432919596) (lf 3556941843) (lf 3556941843)) (node (lf 105565801316508) (lf 9150566962934502342742) (lf 105565801316508) (lf 105565801316508)) (node (lf 17248821409) (lf 1103503967650562116) (lf 17248821409) (lf 17248821409)) (node (lf 3375425) (lf 8191264186018032074788) (lf 3375425) (lf 3375425))) (node (node (lf 121506840682645) (lf 1116991671687921716) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 1130511267736879112) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 7674737322161552801800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 7453367415764194721854) (lf 3375481) (lf 3375481))) (node (node (lf 10847144912193109417990) (lf 8265123229802647207990) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989720716) (lf 1130507970141470742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 738671709728833556) (lf 206716307161192) (lf 206716307161192)) (lf 981890277923356683))) (node (node (node (lf 73735) (lf 9150548916650155622428) (lf 73735) (lf 73735)) (node (lf 9002857885867424759972) (lf 8486511185782886891584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675162) (lf 138001863180330) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 7674755346455666966554) (lf 3277083) (lf 3277083))) (node (node (lf 954862087519248530) (lf 1035940071326973996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114341567) (lf 9150593986731289870426) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 1130534362313244752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 7453376409769309945894) (lf 3162443) (lf 3162443))) (node (node (lf 1564827) (lf 1008905279691817012) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511622) (lf 1130491476795719692) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (node (lf 85764859985931) (lf 8191291228506517274698) (lf 85764859985931) (lf 85764859985931))) (node (node (lf 101166882275492) (lf 1144014369366818870) (lf 101166882275492) (lf 101166882275492)) (node (lf 1712333) (lf 1130500273828397082) (lf 1712333) (lf 1712333)) (node (lf 1153058959936684220) (lf 7453376399873705295892) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1026943867054456843))) (node (node (node (lf 81000834017446539126980612) (lf 98959939239980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015777091735) (lf 963882477557563468) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034767) (lf 1103492971191943216) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 891813892027105312) (lf 3260711) (lf 3260711))) (node (node (lf 153933775552532) (lf 117654858416172) (lf 153933775552532) (lf 153933775552532)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 7305586267904576503816) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 909835981346619434) (lf 3359067) (lf 3359067))) (node (node (lf 15101075617) (lf 100062672142390) (lf 15101075617) (lf 15101075617)) (node (lf 1712265) (lf 1103464382010146836) (lf 1712265) (lf 1712265)) (node (lf 1859795) (lf 7453223273088327909388) (lf 1859795) (lf 1859795)) (lf 126450682658827)) (node (node (lf 24741897609229) (lf 1117004865827602490) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1130500274231050272) (lf 14698569923) (lf 14698569923)) (node (lf 17249067201) (lf 8781388851895389683734) (lf 17249067201) (lf 17249067201)) (lf 954848888547016732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371765730346996776988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369121227842879504) (lf 1035953265466703930) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134471) (lf 137999715483684) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 7674728322658879438870) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 1116992771199516716) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 981901274113589332) (lf 16711688377) (lf 16711688377)) (node (lf 17114587351) (lf 1130511271360757822) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 7674593222366639472676) (lf 3424567) (lf 3424567))) (node (node (lf 10477894764999764770828) (lf 1144050653250650156) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 1130493675550572552) (lf 14161633475) (lf 14161633475)) (node (lf 876645) (lf 7453232278088559411208) (lf 876645) (lf 876645)) (node (lf 3391851) (lf 104465953521726) (lf 3391851) (lf 3391851))) (node (node (lf 12148056227) (lf 8043735279319965663286) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 1130488178931875862) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 909804097522712588) (lf 16712130791) (lf 16712130791)) (lf 1144014369366392843))) (node (node (node (lf 4630683653) (lf 918820093004709916) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 954868681233039424) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 1130511269750145062) (lf 2040021) (lf 2040021)) (node (lf 3244303) (lf 7453232287984164061210) (lf 3244303) (lf 3244303))) (node (node (lf 3556941829) (lf 981890277923356716) (lf 3556941829) (lf 3556941829)) (node (lf 35738356211759) (lf 9150593984532266614870) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806307) (lf 1130514570432561222) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 828759099599880230) (lf 3522881) (lf 3522881))) (node (node (lf 121506572181645) (lf 8043699249423435006004) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369674949) (lf 1130514566271811592) (lf 15369674949) (lf 15369674949)) (node (lf 17047609574) (lf 8781559980984648679432) (lf 17047609574) (lf 17047609574)) (node (lf 3473785) (lf 8781541996272953114686) (lf 3473785) (lf 3473785))) (node (node (lf 15503646887) (lf 9371927874227233570870) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1103496267982045206) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 747678908983590932) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1144019866924613643))) (node (node (node (lf 1122313) (lf 9371927859933582409756) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 8486529200181396406336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101305051) (lf 138002265882666) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 7453223284083444187168) (lf 3440925) (lf 3440925))) (node (node (lf 5838659603) (lf 963886874261880876) (lf 5838659603) (lf 5838659603)) (node (lf 35738356162593) (lf 9371972930014716657754) (lf 35738356162593) (lf 35738356162593)) (node (lf 134155788370116) (lf 5460866824533992112136) (lf 134155788370116) (lf 134155788370116)) (node (lf 3211601) (lf 8191264187117543702566) (lf 3211601) (lf 3211601))) (node (node (lf 1827007) (lf 9150611980239078457396) (lf 1827007) (lf 1827007)) (node (lf 15503909063) (lf 134699569987596) (lf 15503909063) (lf 15503909063)) (node (lf 2023669) (lf 666609717644263436) (lf 2023669) (lf 2023669)) (lf 1026906483658555403)) (node (node (lf 101166882259080) (lf 963875879145439290) (lf 101166882259080) (lf 101166882259080)) (node (lf 5839167571) (lf 1130512368456482842) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 7674755343157132083220) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144037459110920203))) (node (node (node (lf 13691363460) (lf 963869282075574316) (lf 13691363460) (lf 13691363460)) (node (lf 100617327796375) (lf 9150566957436944203852) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909938767) (lf 138000521297968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7305766425083811184672) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 1026940568519524396) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 1144039658134257764) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720846534) (lf 6125012661583527231496) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539291) (lf 999910174259494954) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 7822284278442500816950) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 1130491477332590612) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 855760899175432204) (lf 2040053) (lf 2040053)) (lf 98959939239947)) (node (node (lf 3288702989) (lf 116555346772026) (lf 3288702989) (lf 3288702989)) (node (lf 186922681647172) (lf 1130507970812559392) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105569) (lf 891795194289405974) (lf 2105569) (lf 2105569)) (lf 85769020866588)))) (node (node (node (node (lf 1335443) (lf 1026906483658801180) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 126450951569466) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 138001058660388) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 8781541974282720559126) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 116553870164012) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 1026937270387376212) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556818512) (lf 1130514569895690302) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440955) (lf 7453277329477995986980) (lf 3440955) (lf 3440955))) (node (node (lf 1279039888305586188) (lf 8264961099116549947444) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042086981) (lf 137997836435464) (lf 55531042086981) (lf 55531042086981)) (node (lf 827437) (lf 936823494652805128) (lf 827437) (lf 827437)) (node (lf 3309935) (lf 936857586492899398) (lf 3309935) (lf 3309935))) (node (node (lf 15369412773) (lf 9371900852629469298742) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 1130493676490096662) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783959) (lf 675621314945531924) (lf 17114783959) (lf 17114783959)) (lf 119852807700491))) (node (node (node (lf 11074084997) (lf 8412670146501176623132) (lf 11074084997) (lf 11074084997)) (node (lf 169328347856916) (lf 963875880487796800) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909905947) (lf 1130525563401519142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 999883785980166170) (lf 3162391) (lf 3162391))) (node (node (lf 117108525670547) (lf 105560230330412) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705591) (lf 9371972927815693402198) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 134703462809670) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615939724) (lf 9150539922645040398388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 1130525561388253192) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248690353) (lf 5903624713299868942348) (lf 17248690353) (lf 17248690353)) (node (lf 3219847) (lf 8781541999571487998020) (lf 3219847) (lf 3219847))) (node (node (lf 11208532105) (lf 9371954895824997842998) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 134700241584150) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 855785094202769428) (lf 2056413) (lf 2056413)) (lf 1008922871206674439))) (node (node (node (lf 106507) (lf 9371954881531346681884) (lf 106507) (lf 106507)) (node (lf 65425170161687) (lf 9150620994035402981440) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305037) (lf 138004682096682) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 7453232291282698944544) (lf 3277089) (lf 3277089))) (node (node (lf 14429642899) (lf 1035944469373550636) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047604256) (lf 9372063002007264231514) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 666607514460258312) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 108863999754282) (lf 3391829) (lf 3391829))) (node (node (lf 6509830173) (lf 1144013269855191092) (lf 6509830173) (lf 6509830173)) (node (lf 1630405) (lf 1130507969470382092) (lf 1630405) (lf 1630405)) (node (lf 2007219) (lf 7674521151578461880332) (lf 2007219) (lf 2007219)) (lf 100059182366731)) (node (node (lf 58827831894059) (lf 105560230330426) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 1130534358689366042) (lf 5839151123) (lf 5839151123)) (node (lf 141304358756543) (lf 7453178242589612261398) (lf 141304358756543) (lf 141304358756543)) (lf 126450951569419))) (node (node (node (lf 647215) (lf 1035926877187244076) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 9150593979034708475980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756520526) (lf 134703329247300) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326251) (lf 7674728328156437577760) (lf 3326251) (lf 3326251))) (node (node (lf 10404368996933625331722) (lf 1026943867054456876) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 4765294659) (lf 1144050653250650218) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 6125039683181291503624) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408225) (lf 7453340386469849055280) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 8412580088802280210486) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 137998641741844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543)) (lf 981883680853491723)) (node (node (lf 4228259887) (lf 1026938369496236090) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 1103492970118201376) (lf 186922681532436) (lf 186922681532436)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075)) (lf 8043591149838238384156))))))
set_option maxRecDepth 524288 in
private def p29459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c0db8ff496e7083c2dc909f204605240a9814f02ae14dc8168b73038a13d484190a3174e2c2c5cd8bbd03f6013c8469040a147420c02890a317d630245fe81fb077e4102851c051214207ec820908d01d62cfa850c0eb163d42361df83bb1666427465b4b738b7615a42b08ba318562f9c61f84fd00a207ec0488f8d20820eec61d4b49877e0eec8464115a14204545a4810f1699045608a811116e542865bb8bc702262d3a84fd0a3213e05240d385690ac216e48508095012214dc60290a586ca13f25bdcb7b01ce2e7a851d09f0292420c850c1fd034e014c2b485610b72055c29b814f09fa40b41a390a1208242641dd8c5aa14307f402985b90a6e137c7c4904aa13f083c811509180a618e433780810a5606c2806c081201a19da83bd09120ee2d6284ec5bb1f1a426e0758bb2a13316ec62b8f8d18a5425e2dd838d210a0e4c014806ca12b02048198608a1271cb4336509183e607ac60b508f8e5a187a846cc3b1f1a30e281ac051010240d406d508b8102422631985ff8bfe1a0410d50878e8a1a6a842c5bb1f1a0e345b2839f1975420e048808d162541ee7ec85ae8c5341ec314508183d241fe0f1907d8cee41ee81c8216a0f3043407f507783d22d4a7edc2231fb616ba83ac091208141ce61d84e9196d41c639f8628a0df16ec5e58bd909d23e345eb506d8c660202835c04500e541a6031805302f6412c833c1e320cb19ac831c73f0ced40ce819866ca0c3014c825505f82220204036905d8c661cf4313505b807601ca0a0c5c10b7e00ec01e8140a0b30ef41e08cb68c231b3404086110c79183633486710bfe183430d86cb2061415e31b80808c0f020431986370bfe181c30d86c7206340c402d505581020d3431b90538e5a1b1a828c6710df61b2a827c687042d413602980551871412e0bd81aaa00716ec8015049860610341a8504789d20d32822c5bb077a0f046388f8d18d9410e289830308820e12820c0810c6617fc34082168013018c0f58087001140fe7c68cbca07b2f5c7c68bd8a07701ac10a862920731cfc34150378e5a190281ac64120671cb431b46878c1a1a1a818c0070699002610085bb042a180c340800900a201542ff8ba7176619d47c681e3205f144c5da502d80c2018c5e65029a052307a815c12b1ff940a60f48c4a8c7f1cf431f5027821a043c039804316f5409638e864ea04716f42a1502182f2018c1d1839f1966332401c8301002d407e26f8350a03b16e4171901b84da0b4a3f8c7f10cd1406639e8668a02f1cfc32550158e7a1b0a809c3b300aa020431986370bfe181c36a86c7078e11b41a550118c96403639f863483bf324c2dc81491822077c63c82e305a609bc5e281cd01d62d1a0efcc5f03be07a46148c11039640345a3500f821a01ca806c153201703ac5e250098c86401638e866e8fe31cf430d41df8fe216ec3b58c5f0ad615840ab8153029e05246688bc517be02740ef8cc91f1a4012803c21d05f540166608425081a239a3f8c7f10b7616e42b5856102ae054c0a78cd1178a2f7c2208cc91f1a3304212840d11e5400e1cf838ca003183433847f18b8216fc2de85bb0ad615840ab8153029e05246688bdf182211e42388441172a33247c6838d084a1fc4474813f073e12c27ffcf8d08491c5e3a087168da719c4040860d0c7518260bd81a88c07085404086810e7a18ca0efcbdf18222e547fd80610b8216fc2dd844111f2228c0ef87f301fe04fc09e864b0c9e010c03b86030c120e4c31a86d306fe0204180809319660e8c6674b95821a043c0888b9516da3ff602180729ff716ec1df83bb1ff333047c68cc89fef101c0684f6b8b023daa7fac5b90a6d3fce29b85428d3317ac29a85e48c2f185c34c4fb79f6e1a6a7f8c185030e15d27f7c5950aee0a5c7c94fed87f21b8c2d886158c2a1ce27f5c6191f7d3fa62c08fdd0c3318643a14fe7843a3f962fc85489fc7057c2504fe181f604627efc6e304461854347823e9fbb16042ed4fab9f561a6a7edc23f1fb31cc4345c7410d153f5e39885b09fa315f47e846138e66184c35982da8c33186439785b09fab17fc36a83c89fa70f5c1fc4fd1845e09427e7c0ad047d3f362bb85f10b6d3f2e2a9823e9f9316042d84fc7830600927e2c16109411abe30c86ae9f8712841eb87011f831b841fc4fbf8b1a176a7dec16505b91a4e3a286929f77058416e468d8d1a0b7430986b29f731d0c7dbc7450d113ed6110823e9f67116c2e74fb181b209927d7c6570dc31cd43704fad8b7216542f246498c2a1922377c7450ddd3eae3a2872e9f53184c34b82649f4f1b74373c7450dcd3e967cf85749f47195c7d0c7350d193e7e00f8021098d3e762c980d908213dc62b4855b1ee13e6e00b86bb0e7a17f27ccc49f1f2f1ccc39a87009f2b15e426b4f938bd216da7c8c3d707ed3e3e18883889f1b0c441c84f8b8afa0a44154824e9f13085c3348f878e7a1a027c2c71d0c85060e0c081830ae93e0e12580ca9f03092c0694f7f82963dd27bec09f01993dee22f83ae9ef316e45134f778e7a1b527bacb3708822cfa7b9c57d033e13727b8c2ab1edf119c2e747098e821c227b6c45f0b9d3dae2d78f698bb23d9e3978f658e8a1d0a7b1c5850b613d862c385b09ebf0f941f380249ebb16c42a7823c9eb708a415982a09eb311b47abc3db0885) (ReplayFast.packedGroup 6 0xf1a87ac08107963dde7bb8632a1e7312414e8c64a03716e480d50f1a1a60b8286dc0e921b509b613682f6a1df0a7407e50ed853a0782875c3db08da1112874c46d15cd439e03181e0a1cb0ad416d50e3810211bc0b450e18c7618bc04083b507760efc84b8c00a1bf1d1c34ec7410d39437638e867aa1b703b45cd50d98db61ab431850d780d6435633e86fb0c5d434e39986b2a1a3433c49e80b51009433e05980b91081433633e80170df6182a83ac35708493e5e1ec8fec8c2b18543714f8b9f2e12827c3c5810b5d1bc63a086f08e671cd439949238c7602023a5cbd3029a2eba375c6eb0e0a1d2a36fc7410dbd0a6e111823e83b3076414d89231f1605347c38c65175e01440a28bf702a2329462680910b72018c0fd9075195614dc26f904120d20efc61a84f5193541d61e19074a1930e4464f507583f6018c83a50af837a31f27c3c14d0b8216f47c390af219a42e2857c56d0ac209f414590c69f0f0b548634bc985aa2f248578f788ceb19d47c38214a18f16e44558915056a22fa862c17b20cf419c3044f8b92460a6c0ec8bd30b8216e42de8f8b1156245415a88bf05160bca7c5cf8b17a542e65e489de9f1716e47c588aaa15b014c3048bcc92470a6c0ec814f16e62f3a34dc66d03510a6e0ec869b029e076434d85b905360b4c1718bd08537076434d8149178e15b42b08153172e1abc13f81cd05351abe0a98b9702922f1c0e1829a8d371a6c5e988ab0b72245415a86ae8d3722ac2b685610b72053449181c105061a6c7c5c915057e22525e4c5b917920acc15f8a64979316e44e782b513051a6e2b485591246071c26c814d0ada15840e08283184232a4357869b099a270a34dc8ab041e08a434d82a28d5f087445f469b85b61abc34d4923829a22ac2b685610b7209f448a8895057e31f20ecc1d9029e07644918bd102922f1c0e681532189076649181d91ef215642b68569215a2f4c5e881c71792136450c818f125a3e2c14389df215f0ae44b750ad9ef215b42b0814d215a09f44b7821d218e277a856c14d1ef215b42b081c1050625bc856821d13bd42b615c90ae924707647bc85590ada15a42b089232172053486490ad18ca433c4ef82b912de0a0c14381bd125a306c26c818f1431433e2e085bd219942b62e085bd215a277c866c14505ed432e7ec823ca15b43240a68f790ada15842dc85bd215a0ae44b78283036e3fca856c14d175e31340f481eb18422d7c0e590b1215a2caa864c14d1ef217042b685610b7a0bcc13e89df12de431e15c8c7ca1732f445e7892317a607fc0ec87a50f463de45e681e921722f2458781bd011a2f2c0bd81e70cf219dc396873f0cda1a0c30482b90435248e0a78922a18b0a6c5cb50c38b1611cc2ed4c17844608f20ecc1d9182e42be0a78c4d029a2ebc63e90af03d231940e68b2b2183051485dc0eb17ed42d664f83bd195542be63e8c210396071c5958c65215e2d7c0f58c4ca15f05345d790b1215b03a45c44c1783b22f4c491cbcd02a605245cb8bc717a242e414dc0eb161d07662dc81d9053608a415f82b314ca16e4158856d21763e2c4af85590ad216e48628c1685370764491869b0e8a1a2414d90af056a42b462550af83b20ac485a814d179942b62ac8569215a0a2c1438935047a062c26c90caa15b15642b48983215a08f40c590c085370764158856d0ac20a6a491c56d0ac242bc15881d9054e08a414dc223179a053485a82b50536430c0de90ad0506260a14dc56d0ac20a6c8568f8b04fa248a14dc5c10ab215b449a8983050e093a0ecc1d90536432486382b5219a2f4485c81bd038e2c3c5e58bcf009e023430485ff8bfe19a2866cbc917a215642b484d92196260c4e1818f2159432e1458287126a063c52c50c7856215642b485b9139e42d48658bc9219a0a1c86350cd8b8215642b685690b72093c86350cb97a216e40e3828b179e299416b8147178d432614d82b10b8216e42de82bf056629948648bd1037a071c5e582f704ba051c5cb50c98ab215b42b485b917923e2c863c95f218b063c26c8af685370ac42e085b90b7a0a6c15f82b314ca051410e82f6a17717042de90bf031616e414b829115fe257c11e86910d721cec7b0429b829a0a6c158856d0ac242d415a90bb0316430c0de8283130642b414b89cd047a160485e50c3829a17042b685610b7a430a85dc14d0b8215b42b085bd2176430e13e8983217f087417950bb8ada42ec1438f8b130542ee0a690b50ab215a485d892313060a5c4e68581217e43060c784d9138542fe11e90bd8d221ae439d85b0a17715642b4828b09b2147c52c50b58ab215b42b485610b72273c13e8283037a136428f8af6a15f0a9485790b5029e2c3c5e890b9839a072c5e781e9179142de0498080a16b2f4c595814d175e42d45af905b2162048c5c480e717ed42d60f781eb1842072463250afa15e2f4c85a814517ed42d60a690b381d62eba858c5bb0142049408550af829e054c0a48b9701d62f1a856c28b0522248a855c229057e0a8a854c3a300ed1d0e3a287431fb9429e5e6851317b13dd67ba8b0ea11b23ec23c88f096e72dcc10785c10b7216f4846909f05a542365b9908d0ada1584851c15304fd41362b485610b7213f429b4c5da09a30ac62981af09ca3172846c20f204617042de908d213f052417d508d8b72)) (q (ReplayFast.packedGroup 6 0x110416c43518b763e341c88c9b05fa10341df8350860f16e426f853719560c162718ca885b30184027863b0c16194404080ff011a043489c82d9002e1ac418283070e4f1d043938554a29344dc04e8061009e16ec2dc9147035219c437d863b0c8a036c2068c9b1f1a327c1dd8441010226dc0478473194212b44d7514784063132802c9e301d616e40a482d304b240148a1c20317d54016027809d200a30041dd8061223e19c437d863b0c8a020406d808f081a30141b18bfca00b16ec7c68bfd081a036c5f58643040640143045119994a0524604469b85aa278c07580d51346013c2b685610b720ac4104825d050644645e4869b102e01847ff914318ea02348a2914112e545162dd9145035e19c437d863b01020dec2938cc719a23e3482651458b7245128a1c2b101aa268c0ac825d0412013c2dc914112e6450c37d8671035e451626f85250a6e33428a1c09d00c2013c311865101fa04346468173038e12b46128ccb005a023c02d5141853a316a7ffc25d0412052c04e8061009e16ec2dc914117fa3ffc60284a50932102c06d86430e3a19bc88f4fff8296013c04783b31ffd45060a58061009e16ec2dc8f8d0836300424c837b094a30140478fff810218dc396866d223d205e5ee814b178d1a6e5e4825d2232082406a89a30ac216e42b5846b102e1a6c2ea82b508f22f7c4b290750a6d1a6e4d1804f0b721e5c34d840d08ee2f5c7ff80810c6e1cb433690ac8d3716e43cb846b01aa268c02785bb0ac215ac4d684251f1a2f641dd8fff010240d431b80110e5a1a6a7ffc5bb1f1a268c046808f179e2f6c853853d17bd205e15880d5134611ac0ac91190b7615842dc856b00c202742208c13056a03ec40b816d137e11b423789ad206a10940478f8d06c63312609c5b912e611c423c8969085a25924f1c0eb01aa268c2dd856d0ac216e42b58bcb17ce05240a58283186a30fc4f18a4b088230ec7c68c39084a1034615829d12ca0ae45014a4b8b7616e488c82b3057228324f1c9e3185525ee2dd85b912f6292c15f89d893c703ac5f3814b187e03540a48c3513462f2c2dd85610b7215ac14e8c1313c62764220847918763ffc4eb4c1381d62f9c0a48c35040a052c61f8b4902d6304c616913f85d630c2609c9a317960184027808d0c0607ac0f48b5520d6304a7c1c0491f0544f6102913b853a0b0a89cc027005200bc5af9135192d44de0bd8c4ca26b0e8c03a51338816126c24c513189be14da897c53718f144b62df85bb0ac216f42b5806300be01945f58b5918ae42647c69003081a10942588c59093a1f1a895c20503f63192870cb4f21622dda4d1d0e1028a05444d1911ca25316e41dc83bd197a3344886c4f50a6d442666890498a26331a4d1d0e11346051482480eb17cd2d262dd8b48a09343840a285b920920f0c1df8ffb221a14da824d0e1028a053c85d90e1028a41248845083841a317a824d0490d8e1cb431b8145009e015c031820522520204045908303822fba894c04f040a2fcc0458080a24f0234892c2d70435407e2dd8c9f1f1a0e4464d802305fa103480f81b8a09341248708145009e16ec0758c011f1a0e445fe82fd224710341a55121881a280a824d0e101ee07640a290490a2644260758bea992730a40de8c92a09343840a285b9221214dc02784df2092443627a80eb17f944260758c10a1c3268c07b81d9028a05440a7814d009e2e8c5cd8baf177a022c8858ba700c6081404086330c6e1cf4396861b0d8e438412c9109176a144c8188bc4a213013c2dd8f8d07222ecc01182fd0372137c1a650e1829a05445de910b029e2ebc4d18ba3174e08140a28b9b0116013c03180810c721c7435486370e5a1b1c319873d0c3640c45e285d5058e0b5c5d681c1175140c602785b90a6e13d426f90311765436e24e83ca934705140a8814f029a013c88489a317362ebc5de808b0412442c88680810c6e1cb433690c18c122e9a4d1c14500ae268c860808b21062fba860d109028a05440a6804f0b76430410490db01d62ddc60490b101422d3c085805f021a447c33886fb21c1447e3048bea934705140a889a3223b03ac604511b87863fea4d1d0c1221205340a7856d0ac2069c14180f703b2051488d80eb13464472819d033035d44762dc89731132076c5f549a3a21205340a7856d0ac2069c141814502a216fc2b485b90b7a175423c8471182214dc29e84fd09620d5c4d1511ba18244240a6814f0ada15840d382830b76446410e897aa23316ec2dc89b7056a259a88bcc011f1a2ff288ac081058e444e31c910f8e3a1aa2884d109028a053c0a6804f0b8216e42de8b9b175e022c104910f05ee441c16b91110f320afc3db5111829a05145cd814f175e0b5c0a88bbd2216422a887c14d02a22ef4885814f175e08240a28b9b011603dc0ec804f0b76443404086330e7a189c8878b4b0052436c5b880a1021604340368393071a2ed45d383970a262ee429e8bc4a21f05340a28b9b216203b45b8510d80c62e9a885c5bb07760efc5da8f8d176544260a2814f04ba42ea860c14f2181441e632825d1751441637d867ca2072f7c14e8c5ea2030e4463850fd80c243f235fc72d0d7d43fe31e834f0d9b1ab436650fd858603f487dc6ab21f31bec328505da0ba020287bc6350101404614e8081202203f27bbc0811eee) (ReplayFast.packedGroup 6 0x54c61a820518552f06183815317824016802820b041a30d2802cc45041232aa5e0d005060e051c0a98305178230446558cd118be268c5ef8061009e3fec04086350e7e192c2dd829d172a03f40808013000611046648f8d071a33041c9905f16da400c8098cce978340141838153060a268c2dd8bc1187e32945ee8c5b053a411c1de83c1207f40fc663504798b605ec4d18bdd00c2013c2dd80810c6a18dc39f872d0cee1b1c0f38513198e3e341c88cbd05fa411a61bc44118e12f061e190051346013c2dd8bc103b240b45e690a70102144c7c683910c6e41bc5eb82fd0e5a1b1c1a64bc1860e051c5e08beb078640140278061010218dc39686c7178230dc31c871d0df20c1c0a99097189a1754885844118ad442e240849d220f314c860c36318b1425e1e19005009e018404086370e5a1b1c5e08c370c6a1cfc368830702a615a42b083470a02425c61d8441060642b62868384a12f13a42dd85b9189a315c2ea844115b130de02785bb06e60e4417e8c2b208e42625e0c3c3200a013c03080810c6e1cb433686c70c6a1cfc36886770c661cf43138307028e054c2dd85690ac22f047c6838d072214041c982fd215a0c2c1e29003218230dc8838b650222425a61bc061186e2d54017811100d9441e02784e92095430602790c0a15b16ec1838153028e0f0c0278061010218d439f86770da22f041c882fd1f1a18dc39686c7215a43065f3904717f942b61828307028e16f42df84b10b76054c1e1804f00c2020431a873f0cee1b4431c871d0d522f041c683930c661cf436a86270b7242b42ea829d058a288c50a8161093a425c2748c3ca15b328424e83c6978301841e190ad186a44dc64f84410a262f02856c5b90baa0a742878a2693c716ec4f18bf6a13b144c5055005860e051c0a98305134616ec0458083011e2f1c5fb8c0918222d3c602900317d6278e600829d0a261104505430780120c1c5d346d38da606aa183c009060a2ef48858ba3060e268c5cb8061009e16e410189e3178a14dc26f81ab0ce21bec31d80811fff02340478ba90a7a2ee24f1c0091746080c1828bbd22160c1c4d18b9700c2013c2dd85b913c62ed4220851315ba17545d781491736022c04086350e7e19dc3688bc183c614841c149e3860e268c5cb8061009e16ec7c6838d07222ecc1c98021003a0bf418584e9176200bc1a686c30d8a1b1c39e873f0e5a1aec30086370642005c04083f50136022c0418b7117362d2c09580cc930f14944b74305801205545d1830713462e5c0308157175e08240a58b9b011615b42b08283009e16ec2b485b9060a0b5c5e48a4b1752261c5e2853709be14f40d584fd177219c47c686fb176a18ec1d88080930f0c1c4d18b9700c20824045804f130e19c437d863b01020dec1e0909d1769261e10481ab09c62f02182c00902aa2e8c18389a3172e01840ab8baf0412052c5cd808b009e16ec2dc83050356137c29b8bc509d22ecc7c68bb5077a020431a873f0cee2e9c14e851303cd0c1e0bd8ba6860b013c004815502ae2ebc4d18b971746052c5cd808b060a0824334873d0d020c1c10d9106860f0554004814b1736022c4d18b9700c22e8c0ab8baf0412013c33886fb0c760204336872d0d4e19e42dd85690ac216e45d3817b053a0b140f38527178a14dc29e84fd17723e341d88bb4860b0824860866d0e5a1a9c161825b853a2e9a004c56d0ac2035407589e304b600241588283060a0c1a1a8c5bb0ce219b437d872d0c8a1a9c06d82c708e611e44bd816f135d0c1e12e8351056203544d18fff02b20c1c4c34fff84ba08241a8804f0296447c336872d0d4e0b0c14e8bea982716ec1de83c1222d261e15889a302b2323463a82eb22822582182c0eb13c6096c004825d01aa15b42b082b105060d44027820f011a0c144c3825d06a20ac42e085bd02960bdc4bd8fff1305261e03082090b7616e462d829d12ce25cc8a2896e860b013c104825d011a17fc1a8806113460c1488185d50786445240bd113010117fe2dc853709be17fc0d743518412268c40b90ad0ce219a433686fb0e7a1cb431d86230d021a9c16385d517be0d445e7808d04350d464d1804f0a7a2f6c04783b50102000402d43078b720c1414e8c4918960bac4bd898701f611c4404816d12f90c162dd8c1312cd00264d1830717a603ac5fb89e301aa15b42b0828304c2446412d914918fa00241828cab0b7214dc2dd85690ac213f47c68c9f0882276452388b703b63132182c9a317a644dc02785bb04160c140d586710df61b2c1a88c9f0882291c2898c4c8013268c5e98061226e013c0b582eb220e02340fe869b19560f0c3018c4d001207a45af906b18411a6e0fe85b90a6e137c2ff81aa860f03ac130911904b6278c4d18149178e40148a1804f0b722fcc1718bef011a0c1c608853709be086c342872d0cda412c5f543078a46408a12dc0eb13461a6c130825b17a605245e342618296055c5fb425b81aa03ac34d911905aa278c2b68561200a0a0c8a39137013a018402785bb0b72096c650808f076a020431986350c6e1cf439f872d0c36180432586d10cda06ac26f8537195613a464d8f8d193e110407f810d04c20b66003805a84c3013c00b837f004e00a41c9807516bd096e5fb914904c2096c89b809d009e0c1c0d586710df61b2c1a88c9f0776))) (q (q (ReplayFast.packedGroup 6 0x2f7404046af85fa00740108643057a268c816804f040a02043578bdd19662f545b085d5053a00a4805905f028e2fe2805c46b068e15842dc856b084a44845d84bdd8c661cf430d804f172d1abe4d1902d0c86013c10280810c661cf430d86af029632c45cbc02f00b51abe4d1902d0c86013c10280810c661cf435d86270b8216fc09f86af17f22d3c017832100da0fd406681148d5f081432189a3205a013c5cb815517ba32c43578b6a972f081432189a3205a013c0758bb116962e5c357c02f20bd190e15e83c1077e0b06668814b02aa402c60842bd860a14f415e83bf0766332c0a58155180a03ac5dc42bd8d5e0c142dc853d0a6e137c4d1902d009e16ec822907920de0af41a7834d081a0bf41818391176a051c60042bda05a16ec2dc86c70d921cb438e86370c8602041028beb179a31640a383c9174e0e4c04e840d071a036c62b82c1057a1104506506f809e268c81685b90a6e137c3579045060a14f487a814b18b641bc66550f5a0f2013c4d1902d0b7214dc26f86af208a0c1429e8beb180a41be10283cb0102126c31e86cd20dd41e602789a3205a16e429b84df0d5e411487a90790796126c83786c70e5a18dc0408205206143fe0aa8306a0df013c2dd85b9069e0d342058303093241ba83cc6af060a16e429e853709be268c8169078a1eb013c4d1902d0b7214dc26f86af208a0c1429e90db20f331641028606a08b16ec36c86db0e5a1ab4363863d069a020417e8303040a0e4462b46c3893a43d2357c3050012268c36186af17a51b0e18285b90a7a14dc26f89a3205a013c2dd9045219243fc5fb8ca1028e2ebc04e840d069e1b0c362873d0e7e1b5432583c907960e4c24d838d18fa327c175844120f205ca87fc305001240740a48bf2a193098488c5045a08a11ac0ab901aa08b0c140049045194a40746465045860a16e429e853709be013c864815301d64112864c5bb194212741e586d90e5a1b1c1a682fd06064322822c15b060a00244d1815918f340745d64b49a11e1b62182c305169231940a4815317de03ac5d44b4980120c142dd85bd21fe411463c910d0a9231b41dc8b4918e143fe0048305189208144d18bcf053a40b402785bb010218d439f864b0cee1b4487f8c6d1f1a31c4880910d18f244be289911783ca14841c0510d8b724432880c205053a004c00a810306fa079a87fc9a3205a0c146248205009e020431b872d0d8e16ec63b90ff069a0bf41819100a1ff16e426f84e1225d404e20685d514050c164d18009205a16e42de90230a6e137c27a8549078a43fc0ff8305028e052c8098607134640b40ff804f010218d439f864b17ae32f46298bb3053a02740819041088207ac8428cb6a02716f42a485bb222e32f41dd9012a22f16f42a485bb077e0ee45a48cc6860b43fc0ff85bd0b72408c00485490a6e13d426f8305134640b42dd8bfd0c0e0ee45a48c008c0f013c30350ffa04600242dc853709ea137c18289a3205a013c130911717d62fdc5fe8c0903f6054c1df8b9b0102103487f5117860a098481180090b7214dc27a84df134640b4027814702922ebc5e08c9b194a10341df90af8c220d3a609c3bd182542860f48214a0df013c2dd8cc71f1a0e4465e82fd0699304e2dd8c1307860f040a5903ea0b33e34663501fa08e020431b872d0d8e16ec64f901f1f1a096464d840d20690c162de83050a8540f682c8cc1077233225b9cca502aa2eba182c30516e640f40f4800920de055461281bd1919422e8018c9ea0df03ac5cf81bd175940f6182903180ae316c0aa90a1174d2dce00485b90a6e0c140ad85c10b7a2dcc17b901b05ae226c46182bf036e222280dcca502aa42ca7fdc2d7053a226a182c0090b7616e42de830507860eec1df8ffb0a6e13d42a49013996e2d261e7838c860b16f42a189a3001240b40278305178202045a486330e7a1a0489290ae978344ac0ff8c4c9693020482086330e7a1a048928c4d03d23082182c009134640b4027830520360b545a481fb21152d260a9830781d62e9a182c153060a07ec625430593460024816804f010218cc31b873d0e5a186c36380eb206100264d1804f060a0c1c0a98147202600245e58be7186a30fc5a4806101160204319873d0d022f048928c2c97830c1c0a3800917ce022c4d18bcb00c2404c0278305187e2d2404086330e7a1b545e0853d21b630f2004d0130b722f0429b84df060e051c18289a3009e002481e8bdd18120184045906f222a31d416b869b02f6316a88ac5b90a6e16ec2b485610a7a13f46658f8d0762331a837c0810c6e1cb4336904b18b540f680985b9178214dc26f8307028e268c027906f178e022c81e9113a05a2f340bd86d2a07b16ec1dd83bf207941be80985b9178214dc26f8307028e013c2dd806120de425c88586d307760efc88b510b811a023c5f7853d1809425e0bd8beaa0df018400490130b722f0429b84df009e16ec2b48561011613f41a38f8d20de00440bd90990776110404086350c6e18e439f872d0e3a192c33686f9020603fc0d782bf2113057c240506f8da606ac1da83bb0cd2331439e853d0d024494638474b81020b5c8444009a02616e45e0853709be0c1c0a38153060a0024027874b17ee44dc652806101161b4c823c5bb07760efc64f8f8d1935404e1838153202608248a35013860e) (ReplayFast.packedGroup 6 0x55c0aa82c100d22d847c6910d171a03ac1834b8d978a0ef45da4b6182aa2f32160c2c1040a081c64d910d19550b066268c53221a2d82034c0690d5205540ab802713460024816804f0b76020431a873f0c9619dc1608f8d221a2dc45c680fd002202740f3902f17892e363548b7102ae11ac14e901b17ed2dc687f8bea85832ecc6298c9b013a43ba034c6a902aa01a45d882c1060f304c60842c1804e04445ca83b7077a42145ee40698d5205540ab8bb100d209865b0901e80d31aa40aa8bb101f6043401389a3205a013c2dd80810c6a1cfc32586770da20c1c5b28f8d058230441308c012202144c1c081e5072601a403c8b4e858304340aa810f022203ac1608b7096cb04345fe810f02222e347fe8b649763009c004910d17611aa63548bdf223a2ef25efc6a90b7611045e68f8d18022f760758bb4979b009c5d8d09b17f92e3e18280091346056480e8027221a320a354c009060a009c35780f9134640b40278153057a0a7410280810d5218d439f864b01fa000c4d1902d1413013c42b46af8b761abc88d8cbd22524162357d10d0a7a32f41da8cba8d53043401380f902a60af410289a3205a013c04086330c721cf438e86d50d5214a43578c09021e04445c78ffd16d51abe15e8205053a16ec22086430baa0b140ae8bfd1f1a278a321c5bb1ff114a601383050012443429e8cbd17fa436c65d42bd8b76326c6528f8d0882327a07cd0990882316a013c9a3205a013c15e8643004e2f7c5e686af040e0202013c027057a16ec29480f91762282c5048157189a32ac6148b738a26327a504c5bb0a5203e45d88a0b0b7228345b982bd068e268c2b4856102b2077c29284f714112ec65b980271762055c8598260976314a45b98643057a268c816804f176232cc0404bb1976214a65b98027057a0d1c2dd85610ad6056c0a4814b219231346558c29175e10942068c9f0a26110455640f981f22dcc0138643057a268c816804f17ba31e40409027068e16ec2b085b90ad610940ac852903bd31e65b98027060a268c004902d0c6a1cfc32580ff013a31e45d74bdd96e6009c32182bd134640b40278bdd010232cc813c157203f31341038caa9967268c0ac81df040e0c1e1838bea97bb009c5d8846b02ae406c1304bb196e60c1400489a302b240745f980eb16e616ec5de8441176a0e445ee830b17612dce0138643057a268c816804f01aa054c5b98c4d1956081c04086350e7e1b446149043193d30a64d1902d0c86013c01382bd1956313410380810b760e445ee830b192d03e601382bd068e268c004902d009e16ec2b0856b01f603e4614815b028e05240a590c9175e10946268cab081a081c5568513203d14a61038ba718b610345568529156130a66148153060a002480e8cb197e603ac5d64c29821a009c5fb810f02222e247fe8b5e97ab16fc2dd807300f200740238391074d009e15e802716a716f42a0485781022096319873d0c36016a357c2bd134616ec805839117ba0c2c5ea448587260e32160cffd1695009e4d1902d0c86013c15e8b61010218e438e86f90c6a1cfc36886af2016009c62f8c57060612145f590ff18b611048564027804e0af4357900b053a268c004902d0c86013c15e8b61010218d439f864b0c661cf430d83050376016c0018029005a03f45f1902716a5009e15e86af20160a744d1902d0c86013c5b080810c6e1cb436386350e7e1b4433b864b028e052c01382c119622ef46688cc70602027428980fd03ca0e04086839300d201e45b542c1809e280c2ea8cb319922f141809122804f052c0a382bd0d5e402c14e89a3205a190c0278b61010218d439f864b0c020b04013804b009a011c4128a030baa33245e28c29060602740bc8016904b2ef45c78b6b013a044c07e42c18296051c15e86af20160a744d1902d0c86013c5b080810c6a1cfc36886770c960b040ba81e722120a744128a03060640c2160c14b028e0af4357900b053a215c4d1902d0c86013c5b080810c6a1cfc3258025012e040c1608a03088240c62ea8cc885830af4357900b053a268c8168643009e2d8404086350e7e192c42b8025012e03f408691350da219dc1608cc716d60c0c8184857857a1abc80589a3205a190c0278b61010218d439f86d10cee192c1a385690ad6007417e831b10ae0a7441282c1208a052c82f5045853a268c816804f010218d439f86d10cee41140aa905fa25e331a822c29d134640b402780810c6a1cfc3688677208a44bc5da5045853a268c816804f010218d439f86d10cee192c04e80fd021a44d40758b4f180240c628981e500d20e02412c29d068e16ec2b0856b08d620940a38425140617545e28cc9081a11044fd4a038ad611ac2b08347084a16ec2dc8a0d140611042068bb4a017268c627c1d9214e2f7a412c2b1104a043489a8c4f0222278c6084c4f96ce2db422083858a260e12412c29d0b8216fc2dc8101088233242ea8825215204fa42bc569068e1abc2b5831b134640b4321804f057a2d8404086390e3a1be42dd85b918be2f3462b848517d6215c1d190ff18b617542208add0a3229e242bcbeb13462f342e085bf16b204fc08890310b7616e42ea844110ad12160a3814b174e316c20685d5088212125b0c20521051abe32182bd134640b402785bb071a0e441ce900307261abc62f8c4f041a)) (q (ReplayFast.packedGroup 6 0x31f25b3c56d0ac20a0c00485bb16362c2c5958f7516cd301666885bf0b7a12c466785bb053a2d94502849d18212ff60e6827a97bf024c3694bdd998a024c6004bd780122c4c0498b3a97132e24102820318692e265c48c4c979f110464641e183c200440bd81031876110461f4b95972a2f125e6c3d30a912f061b18548977b09743044bafa2562f046244b958a262e9a5c7cc5f09d230aa5c6c56d0ac206e40e0827c971308246154b73a02a186a5b8c0811faa18ca5b6c2d713b125ee525897a96d30b5c4bd4b67853a09744b34ad98baa13a456c4b658b7616e414e85d514192d8656e8acd08e62ab25afc5bb0b722834502847313f52ac681980809447080c3044a1f8d8a1b4639f86d0940716ec1da83b1207d278e02780810c661cf430d805b000a1b4a4d1c39307910b6604086330c6e1cf4396861b0d8e0b641a546af84ba1aa6289896e8c0f192c33b86d10c0d19361e285488c870ac42e085bd18da052c5fe82f705ae277a31ec3d10a91120603084808c0f0a741028061179914a662983b918ad12160ff82091859120604e825d20690e8e2708a1e871b13a450f41df83be32aa1c2c0810c761bec38f8530870733242b485610b7214048398a2286ef02341df84e50c0d0c162de854885832d9c034c1eb1ff5009e2dd83908013268c013808d0106023c0048bcf169a2f6c801853d20150026013808f0106023400485bb00d205240a582c1210a0c141bb8383070a32946638cd1053a42721c2c383060a009c041808f0582421403481490b7616e41c28a0b141a0e342ea8b72871b0024013808d011e0b041bb8ccf06c633021c2c0690292009c04782c107060a74650836319350e0e013808f0582441a1bbd10d18da14f465d43058582009c041808f210a0c146628363196d0c1616080690296110465e8027011e052c1b18cca858301a40a58149028e009c04780830b7615842dc856b068e109418282c106ee0e0c14e8a0b13f628341d185130baa0e141c68bbc874733442068bc4870715ac2b08347084a16ec6528baf195632845af840d20062dcc55643778ad615841a384250b7616e46268ba718b6317c20685d515610b06182856b00d2052c2b08147068e10940a48027011e020c046830706ee0e0c14e838d070a11041608c74871b0e341d18b6b2006332a1d1c5b920250e365b69003199d0e166648cc70baa280a160c009004e020c047806902960c1c0a48383053a051c1bb809d060a01ec4d1902d060611046688513058206ec6124383994a32845af844121150dde5d88b4b20062ee2183cc5b16b23164220900318ad0c162b58069029615840a38347084a0524013808f011a16ec7ff8305060e0e0c29e90f306ee31d21c1c5bb1942332c14e8377881a27ea183c027011a01a40a58083060e0dd629e8b5d18ea400c61b430780d2009c0a58347011e020c02b85bb19962da42208cc5071a0e841b84305989214f462c4069804e0234045800917de01a480e8bf280d3009c0458083169e023c602900318022fac0348c110a2616ec5fb8305053a0c045058bf906ee0e8c4f64305804e022c0418b4f011e30148018c0100122fac0348c110a2602345f7807b134640b45fb89e3053a30240aa8b9b013a0b040dd8be28583013c0168179219a079a034c0270116442a013c009134616ec013806917ae3e34886900a80d3009c18289a3001240b40278069060e051c0a4814b05821abc04086350e7e192c33b86d1090244342dd84811f1a12141ba863d013a040c14e8c9f0a260e141c180150a42078a1bacbc506ea32aa242c5bb0b72313484c8c5b18be17542868adc89032ecc6298c9b06eb027414e8102860f01a401389a3001240b402785bb0b720c1c0ab8155058212041ba8b611f1a2dc4242864b0e7e18d40408b8d216a0a745068a0b01d6149c608448581fe040404e829d175d0dd6240830702aa055c034802713460024816804f0b7616e424285290d523e345c690b5013a0a745068a0b0206149c3268c110c861cb408883b106ea18145b68ccf13ce408464946a999822ff481e83b702224212294c48509020024013830702ae0b040aa8069134640b402785bb010218d439f864b0cee1b442948b651f1a18f404e8103053a42ea31ecbaf176a44041c2448596e20c1a240c009060e44345b043078012120418380270582077c1038305203a312a240c30700120c1401386af00d2268c816804f0102120480e81531961120631c871d0df218d439f86d10c9640b42dd8485020203fc0098481053a326c6558f8d070a327a240c6390e3a1be46268c5317d6316c62f85d50902127486044858b76043424285290c7a326c5fb8f8d021e044464f8b8916be144c0218383072601d231ec5bb0b720a745b28a0d14163e342ea90488a532e546084485989a2fac62d8c5f0baa4222183c009060a009c35789a3205a013c2948b8f0db6054c35682c1057b18f40404069804e0c144d18009205a013c2dd80690292052c15e82c101f21abc04086350e7e192c33b86d1060e12147c686a9053a2f7466385d50a1e3de25eec29d179b144c880911697632ef42208bb48d5333442208642890b0704641430793460024816802700d20524160804f060a052c35780810c661cf436a85bb221a14f465e8cbb08820f242428cb680d3009c00485bb0d52) (ReplayFast.packedGroup 6 0x2cbc26b8b17099e286234dc3bd001214bc2708b42879703e400485ff01f216e40f0853709be443429e902d0b761a6c62b8cc517ba32dc10280550766020431986370e7a1cb436a86c7079644cc1a7469b81f216e429b84df221a14f481681c300122c7c5eb8b3b166608141d88055060641520f0c0f9001207842ffc1c3165514360e18b3683c303e40f081c30d51140680681e683c303e429e81c300122c7c14e850081f3078407c9023060a002458783652099078607c81e1193e14340a58ca5088231f40048b2b0ab215a40e5830506d6325c26d8c2118ca16ec62681e911ee133c654450d83c203e48118c7d18ca2fdc0488c3503fa014c0048b2b0b72072c61081770a6e137c0d586690e7a1a0410b81e918990e8e2dc83a3056a264a1c6c1e91145078607c81e120450d4602981aa83c303e42b685610b7214dc26f81e11876315c1a8814702960a0c5da850d198d0d4662b817b00a631c460082d701221a6a0f0c5b90a6e03e42b685610b7a07840a3814b05060d445b3838386de15221a8c14b028e137c2428c2b18b62e9c0298441013a09745258351035d07862dc853701f217042b685690ac216f417b81e102aa0a0c1c1829d071a42942a4438d80122c6c5918b1316160b5c12e8960870705542428c4918562fac5d3805305ae024412e85fe83c316f42e080f905ee1abc1c1829d0a9207844b98c3f08820e321c1c5bd0b8203e417b8c2b03c20e0a415c095076a0202160cc57058231c231cc6390101078602985bd0b8203e417b848500c21abc034882b053a25cc1c6844118120b5c04889df06f6020431a873f0c9619dc0f081e9184a072c646438d8b7a170417b85590b7615a41c689d905ae0dac0e584db17f22f8c4b18c0c92e715642dd856918ea11041c6836b039631a426d8c1b18ee258e2678a069057019c2de85c105ee0f14242806118922fac62d830701222da41dd808104b218dc396866d06ca3172034c5c10b7e04fc415829d12c625cc2208c0900d22daa4b9c5bb13b2228c16b81eb169d258e2dd8bef16ba31d40888441103920ae2dd8c4916b22fac62d811105ae110441546af801216ec58f8b2316263dd414e8b6c871b17042b685610b7a09ec179897a870716f42df84b10b7631245f58c5b18b20b5c220849d1485096e08680fc81f303e45e98c4f17b214f45ed83b10b7214dc26f904d17960024587856d0ad215ac1c1808901262d345e3803b04b6051c1c643838412014c88940f981f20e0a1c6c12b039202ac1aa81890049096e29e8bd481f303e40048b37039a321207cc56d0ac20e3414180f904b61abc1b28b52871b03e412d8155071a0d94354c009168e3dd459f8b65163d0e360aa814701f2401412d8347071a258c03086a9053a25cc6688c0919960ef4289860701261cfc31a87a3010125ce2208b651809258e2b6856117f90e362de85bf096200242dd85b9168e3dd459f8b3b1626175424e8ad081f3096c030856d0ac216e429e853709be03e461d805304120e341418bb5013a097462b829d02f614340d88cc70ce219b40a586fb0e5a300432886a701fa057489d450d84ba027410480530b7616e414e817b12ce25cc0d88479185a19c21c6ccc5068e051c0aa8c0117ba331c50186c281f315b42b0838d050616e429b84df0a7a096c0308b8901f2052c2868963053a262c5d18c3d17ce014404e83b10126020431a873f0c9603f40868bd49317052c004898b04ba30a4585498b82f6014c2dc853709be14f42df85bb074625bc4b381b1074e0dec33886fb0c7602041b08bd692c7052c0308c5917d630ac5d383b10126014c12e8ab08a1b17042df83ab027e258c14e83a31316097461e8be70a1a2d524c5cb9b177214345a5496398b22fac6158b59174e0e5c088825d101503e62b68561071a0a0c29e825b068e00242df815912c6262c4bd8f7501f2304c14e83a306da0e9a4c5c53d02d62f524b1c5bf14f20eac4b1829d0746304c12e8bb092c716ec62c8c2b16b203e41cb825d13150e360aa853d028e096c1a3806117120e34354829d0a022b6461f817b12c52b660a385c10b7a11044bd81cd05e9258e0298155028e16e429b84df0a7a44546048bdf19951aa62de85bf096216ec2dc8c5917d603e462d849d135e2b4415f8a048a1b04441cb88188a0316f42df84b1001216ec7ba8b3f16762c4c24e8a04874716ec4b7896706f2258a1c6c1550a7a16f42df8147096215b42b080e304f607340048f75167e2c7c14e8b5e84b7096c1c1c0091821096e2b0904d0ad214042b6825b1876332483986a9209a33240aa8cc70baa0e341c1425ba09a15842b68ad905062f142b085690a02143412d8c391856310c14e851307452f162b085690a0231145e28cc104ba3354272910312d92b662b0904d0b8215b42de814702aa2b640e6827b05ea2f3c4bd46a985062ed412e896d071b0a7462b425b84ba096c1c6450d8a1a0a7435446af80122c7c14e86ae976344fc4bd4ad98ac215a428080090b7616e458d8b4716663dd456c8b3e94f316fc1d585bb0b722ec45dc8b4b072e279c53c82bf131530de82e806e985b1bec32280da985307345d64c1388822ec412e8c3e98233044595438d84ba2ecc5e28b9507191abe0048b1b16161abc5a34b8f82ee06a2286cc5f0ad215846298501171e14344e44c11839a)))) (q (q (q (ReplayFast.packedGroup 6 0x5ca1a4c06100a608241c68d211db638046be829d02f60274041802903ce19e433b872d0e7e1814320866d0c6a005c06d81b101020bf41a4840b09be0d6c781438d8412014c030838d090b0a740bd845183ce19e4396866d0c110e366fc8d1d1af203ac0468e670746052c104808d01d236e477080eb1cce00a402980611dee0e3422884af095a179c77a859510560a64319823b04961cf474d866302ee07cc0c944519dee0824228848108de26ea228c46d13750e36046820901d6399c0298061071a12b477a882510550e8e16a83a30797052c77b43a3813a0824029806107460b1c35386ab0e5a1bec320863b01b611dc04043a3841211ec23c8480871b08241c6848108f611bc4df438d88f211b44df43059d963bfc7248ee91a52362c0fe806102f602340f5907e84c30f2c13082f99c6e390c6b38e3b00a6082402f81eb218909861e5830500c20e8c030820904c23b6c700829d02f60274081c10305df0e340f3426184120be416a848505e209840758e6701d2052c149cdb905de3bdc149896705220a5c48e89b505361a4435c873b08a226dc2f3857f0b6111462e985b08527115422883f107d20f8c254812f019e0a4c21d448580c23474678829d2276027487d810285f3077c17c84d705e20984075848489af347414e896085f30b5c130809d05f212160a58e6685f308240298061053a0be2130c20900a601846fc8d5d053a18240f5906503c9077e0ef826113650f2e1e58e3704ba377a1e5c06106fa0e8e75c8eb51be635cc0ff829d013a07ac08181e5071b4374327437d80c2082412e8e0119e237e46ae808d053a05ec0f5907d03cd0c167228f1103b20c14760437b8df61aaa178c20900a644ec1788608860b082402980611dc2382414e809d05f3182408190f90ce10bce2e285cd05e50bc6336872d0d4d098622a84510aca17142f341e185f2171c17841d983b23b020efc9cf13060ad44b741d984ba382207cc21d05a5026623988e680d30f3c1d34041813232140348145008101a604c8c7d008201a404c82c100ca03dc2b68561029a09f40ec85bd0b820bcc4bd837b01f206fc5d781df175e31845f9805101220b5c814860283bf01940a68b9b17520f2c16b83a281f3010407b856d0ac2053404c827d03b216f403485c105e625ec1bd82c100ca03e4130848503c2077c630830517e6024416b860312c2076c0738b7e860b01042df90b107560dac1d641df829a2e6c5d48091222102660208145008201a404c8009166e071461d81cb184605dc64f8485029a2ed4028825d035219a439e86810ada15841418c7101ee07642e085bd05ee300404882d712c208540ed8c5681330e340e281cb028a053407c80650b72026461a8bf718ca32a461081fd012205dc0a88ca5208e1b4c26f84e30a6e077a04cc5bd0b820bdc0a680f90ada1584141806501ee0764242897b06f60df41bc83cb09ae2fbc5f38be304ba425c88f86710df618ec3058081010e438404c830489af12140a680f90a1a42c426b809105ae144c301450d8a1a14a416b90770c0514a65ae8c1b189207bc0188c368a27039c5bd81e916fd135e0738b80879705345cd8ba9173e024416b860303d22e9a1c6c0090b8216f4595814505ee0e321d1c0550f662ecc8868b94871b05340048b0b16260e340738b06871b002458f8b2321622c0c0f58511218d01a600480690382070c593430780420d12182c035002d01a6020814500d109861308bac858300245934069801201a460841e1858225ea034c04100d207340e4836f0b8216f417a8041029a15b42b08283171232142b4856d031225ec0a680f901ee07642df806506f60df41bc8c4b175a09840f083ab074e42c401d8c3102f6182433886fb0c76182c1928025012e005c1828b77006a2f8a182d0b719110b061bc8bad03c2098612e8c3083c30e8c4ba411589ca1b4a07cc05100a62e8a034c0f703b205340048b1b166e2c2c104825d00d22d1c2898b1e80d3019402980090a7a2cec5eb83b1010218dc396866d00d206c40bd8b1e80d316e48984041801203e40208b0f038a2f42020c0f9001201a402080f9022a078413081c5037e32140a5829d0b7631846468441114607a460f426183c20a7408a804101f2002413082c1037a2c9a160c009164616ec1c68b1684c300247bf41e181f2002458f81c51895045607c81c3022905060118344822b00240e08b268083010407c800900d32cac0e28c7c808316f42e081e105ee00240208b3718020b0401d8375060901060f0902301f207842de85c105ee0f2c5d7902d0b72443426b853700d2098414e8041036e07140df897b02820c1c1ba81150a1a2fbc0438b4e8a1b02440428b5c86eb0f3c03b430787720dec321414180aa320a08ac0810c661cf4313811517de306c5ae8111006207bc0354115a0ee4102020c5bf0b7600f401d8141008204541d6881d10420de440c426198922fac2948c53012201543a540698b7214dc1e285bd0b820bdc0348067036e25ec220830706ea302414e82d704c2277a26bc1e106090f2e00485bb163e2c8c589829d05ae277c4ec830504c30de41e789d283c303e400485ff01f2002428683cb03c203e481681c304c200242ac8569168e2c7c1de8513053a1e8c303873f0c6a1c6c0408bd702aa1a6c599852f1686137c5c6835d02fe) (ReplayFast.packedGroup 6 0x18d43418559011a020404685d303d6085a2e9cd95077e10846c6455983fe341c2ac8cd8858b01840ff8eb51a2e397c6b9829d011a044401481eb0589064e09d81df0326390c6908eb91db6018414e804f041205ec0f386770cfa1cfc37d86350ca2051c735808b010210746de809f01ca055478583bf08423c0a20ec0610136043c07e41938276077c0c98e3b1d6a34740308053028e399c0768db9013e010c0ff80e51dc21074016802f1d363bb41258ff6883b0234210841d1dde3bdc12dc3bf10ad064e09d81df0326096c02985d319f238c40768da1013e03940aa8e51011a018c0ff874b077e108472645d382f6014c03181ff053a079c33b873f0c6a1a0c30185d3013e03940aa8607011a020430482d71d120efc2108e808c1307fc10d460782aa07fc6838d33012202041df84211a59180e0ff806302f60a740f386790e5a187c029809b05de043c683808d0056016a2e9c1ff00c605ec14e81e70cee1cfc3418ce3224e369212dc06303fe345c71b8e5f011a0a740768db3013e03940aa8ed70ba61cfc325867703ce0d24008825a8ba7013c31a8081077e108476744d7a19e24b20c9c14703bd04ee0ef813b1c863ae476d820900c205ec14e81e70cee1cfc31a86790e5a19b40a38e6b00a6412c78684e51e060d94784809301020ed40aa8f0a8277077c26b8193028e174a09cc13b0b9a04e22ffc1cb1d35174e0ff8ee11cce024471d806100a6072c74d8ef902ee055477b846f0da613941b38eee88df0ed41df8ef506ca3bba0c9c1ff00c605ec0a3846f0326359c71881eb0433078c33b873f0d0608620c9c17b03fe064c6c18e710ab3021c0f58111000514a604b809f05de144e2898111021e3542289cd6d022636920c9c17b032607ac0f4823b839635ba0c9c1ff00c60a740f386770e7e1a0c33c872d0cce08646b680870006044c0c9803d1b49000e031829d03ce19f437d862f05de000c035421983fe08620c9c10d1ada044c6d2809f019608ec1258e570062064a237c46f035739140bd806303fe072c71981e90356078a237c17b00c6014c0ff829d03ce19dc33e873f0df618d432e86510a26040429481ff1ce2024416b8169010205542378f248a5319dc39f865d0c6a05ec031805303fe06ac0f481cb02aa395c757809105ae438a289c10d20b508660488218835719dc39f86830cf21cb4336805303fe06ac289809501223a1c745836509ca3a02289c1ff042d14360f581e91add0bbe031829d05de03f226bceb51c6e12be0a38e5f05ae024414e81ff1d82018c0e58e9502f207a433a81e688a340e433b42c5a1ae07920efc1df058a3b2c77f8ee908a23922253c1e903963a8a242c1fd20fd114603083a383fa3c440e583a31d463cf404a81e91e7241a41b284e51e650e8e0bd81fd0396420475142c5858a390c75c8edb1c02018414e809d00a608240bd825d03ce040c33c86770cfa1cb439f86fb0c821a9432880db22760b2407e815d08f239ac0a58f0a858b07fc08a82c5074637e46bc825d07963a6c0e58ee08797021c029817703e63e240d443a383fe018c0bd83a31bbe357414e81e70cee1cfc34181eb010e085a1d1c25d02f6018c02981ff0746359c0f59066874709740bd806300a607fc14e8450858b07fc75a8e371be635cc031829d00a2027404381eb03ca19dc33e873f0df618d4328808101fa044472f814b1dae20ac1df8ed506ca3b3a08ac1ff04c2014c1628e3b1bf2018412e83a31cce024477081cb06de0d9c77c8e9b1dea3bbc0bb83b302290e8e77083a3012a0dbc77a43a3813a018402983a30ce21bec31d86450ca2020406d905b021a03fc23b83ca8747014c0e58b8f1d350b160ff82c51bbe09740bd806300a61824336872d0cf2078c0f4838d9c66072c72242c582f6018c02981ff053a079c33c86770cfa1cb439f86fb0cda1a0c32882c5012a2ef40bd805303fe388471283650356139470c42c5853a014c0ff860903b2097416281cb1bc637ac16b90a0858b0b1482d42619c6e37cc04e8eb5053a018c0ff905b021a03f4327871d0cf6079c0bc8e9503963b0210cc2d70431077e13081df1a52384c07580e91cf240ac6e6410380c2040a0efc26103be345c1498df286f7174424c435d82963b5a1a4c06303ce05e48358e94860b0be481a80db08f619141bd82c885f311e423b881705910a4e07580e91cbe40ac6d941df84c2014c10481df04ba377c7008cf11bf20184046829d02f6079c33c86770e5a1cfc30f86350d060a4c711814b224a378a162c061021a04ac07e809b1b350a4e046808110560efc7108e1906ba2e5c70a41df83be33e46ef80eb1c620926074902b1b41077e104805300c2121476d8df91a3a3154075808d1cce3b840748db90256010c03a814b03be0e8c0b984a9095a12bc2e783a70492101c06941df8526077a130c30504c20be41a48eb91d6a345c71b8d7303fe018c14e808d005207ac0f286770cfa1cfc37d86350d061a94317806b021a044472f82c51dae129c16a838c894f07fc10c42c5811a013c0ff8081105611ec76a82c505aa0df62568172869309741be8dde85f30c1417c830504c201841a48eb91d6a345c6f98d7303fe0a74027808d013a00a40f581e50cf219dc33e872d0e7e1bec32086a50c5e036c89d82c900d603ac23c82d5021a397c76b838d894e)) (q (ReplayFast.packedGroup 6 0x7b435146d385fe3a02367c2e50b9d1b1e0c181a48d5b016c3f885b6858715f42bb8298822b07940fd81151a0e1ab403e80951d0e0dac1b28e7d1d163a0417f84e505864182360cf2709ca3c7235ec17b00c63c8c79383671e3a139435cc3b30d2d1ade272869985fe0d32286c50d0d311abe1e785488d5b1aac72b81cb1ce11aae0bd86a983f607a40c946a786663dc47ca46a382f61a660fd819283cb045472f800303ca345c0a980eb1be5197e827862285cb0b9414c85e905a5079608a81e48bff00c40bc830f80d643540f141e59cbe024476081fb0396079474a430d861e0c342ba42818d261a2213cc1fb03cb07a40bc8193a0fa078a08ac1490005021e32f86788007010400181e5010e390c76d8eff02f6081414e82590501044e08983a2810f04540f28041000609e40c98ee91dc235e473382d71c7604440438e9b18aa17fc68e80eb01da37e46dc827304d6027c024824b01a210040c185750cce06922ffcd791cce0b5c71d81110bfe021e0fe8087006207cc34c42798082000c0f28193022a35e40a382788ccf12fc012427984c209e46fc43cb858e06ba13cc259010e07f413c8d1d01d236e4014837702ee3a6c0fb8029010e0f2c16a8667021a18a6314806a8ccf05cc2198666879700a40438215071b1a14847805a86ef06a4163d0010c46016a13cc1fd03960f2c74d4249813e3e0a0c9c1e502f607f408a8041000609640c98d6703d6078c33c90930b6d064e0bd81fd04f2079c0f1829d03d6362a08ac1e50082000c12c838d022a07940208003032638ec68e80610492399c0768db904b203ac6fc80431dd2023462a81fd00a6010477081551dee0b1c0d481771d361a8c77783771df10b1e16b866f200218148878923058e11d480781688493051c6fc80e9205636e20c9c1e503fa0454029804100060964031817b032609246948e79011a03ac07685b71c263734335900120c6248c0f181e91d46010c64e804102aa3cec1df8f331e221a8e04f827304d6092c06884010aea060c18a80248d37079c83186a4849305ec03181fd00a609642db866b0cde40048318605221e079c14e8cf91c62023407682d701d636841638ddf12463ff4086816908ea05547284193832634a481581ab9b9a03a40a38e12832709640a3817b03fa16dc335906303ce0a7467c82491bbd04560f28041000609641c6811503ca010400182590326399c7748ee1012207f40e58e9b02ee06a480c86810cd9064e0c981ab1c910e8e04d82ee832705ec0fe85b70cd6418c0f381e3053a064a08ac1e50082000c12c8115071b3bfc7218edb0693081414e817b0503079c13cc679212606a2130c2790ace0a0208ac2611dd2051c08a42c3a0a20d32130c1e503fa0104001825902f616dc335906303ce078c0f48261053a0e32130c0630745079671b8ecb1d6a3ae414e820504c235cc0f5808720fa0792130ce371d963ad4102829d1d720104001825904c2345c1498e5f05ae0b0c352906303ce004487e810d06910a4e14984af828e37ca130ce371d963ad475c84af04c11a6602f903a8d2f014c3694691841642421bbc1fd06ed183602a860c85df0814177467d80c643b233bc08f078d19d61da90da8ce311ac896466d83fe4492240c209090119a610190688ccf01247c0405b809e016a07ec06101f906a602981a880df017c03741e380c6078a07fc06101fd0d3602a834c80d7017c035438180ca0e021a5c05506950d3e02a834e8203018408041ad80a606b20d8c053036106be02981ae81b7014406d437f80ca0dfa036c05f00d9079e03181e683cb018c0f246658e6a1ba2331c7350d2d19563a086548bcb1cb42f246618e5a1c4232fc72d0ccd197639e906c8ba71cf42e9465b8e7a1b3a0bec6b902f9196635c86b68c9f1ae4351464b8d721a42322c6b90cb5190e38287028c831c1437a463b8e0a1b8a31bc7050cb118d6391870a8bcf1d142f346338d5a1c82317c6ad0e29187e35686da8c1f1ab4360460b8df61c7a304c6fb0e25181e38e86f88c0b1c7432f45e38e7e178a301c73f0d79180639f86648aab1cac2aa45fd8e5215522f3c7250aa905f6330817c802f183c00b45e58c0a005a2f1c601002d174e2fe80168b6f014c5114559979242e2294c5b90d3113762bb8f9289b315e426c42538afa094a12ac57d04a9136e2dc85e4894f16e42f144858b72179a227c5bb089d114e2dd8452889b16ec22644558af2137220ec57909b510262bd840884a315f412842578afa095a127c57d049d0b162bb85b6843316ec22a41df80122cda09dc009165502060048b428007077c0018ecb1dfe051c73c8e491dd2018410c8d2901da373404f8091193a03940aa8f3b010207a475185591e2102060bd81fd00a6078c33b873f0c6a02041df813a8433051c73c8ee91dfe064c724809102f601842424193894e3c4209dc4211e65000e0ef813b032608647218d2118de3ae476d8d7d00c2082414e817b0106079c33e86fb0ca23bf40a38e6b022210740018dbd03de156474f421983fe051c1628e371ace38ec718805f03d605ec10c42c583fe018416285291a3a31546bc8e67011a00a416b811101da40ec6dc81f31d363b842acc24b0092027c07284210832108c0688183080e069401284bf063514a6029806103fe0a740bd852903ce039433b81550e7e) (ReplayFast.packedGroup 6 0xa7428081e70cf219ec8499025221e06c408082c908f614ac7aa42e7840605ec17383608cd3000c0f2807503560524334820302f6014c031814702961aa479c8f3b076a248c88281e32056362c0e381ef1d451aa6101817b00a60a7428081e70cf2424c09b819286c30bac1b08f10835706ac1bec1470d5106ae0d5814905d605ec0a3814b06fa026c0748e1305de12b4086817286fb080c0bd805300c637346cd837d1bb10c1604e83048d5737346ec8dcf077e1402354c6a91c1119a63348f108d5303a46e241ab829206aa34dc3b51bb10a4e0e38292835706ac334c20302f6014c14e850103ce19e48498137028e052c0c9ce21076a388a09bc25d0b6d045604e80e905de373203ac1e502f6000c03a811519f2341c2ff8cf9026e064c6948d35040605ec03186690e461a5a334c53d1a6e0f0c37d4193826e05ec02985010cd2064c678466f88ca173a0c9c1551a660f0c35441379a4a34c43378d290406064c09b86e919b104de59a81df040605ec02980630e0a248c8008073026e04d429d86f506a1064e021804919b2064c687466f82f6014c28083b51a6619a40aa8cf08cd305ec101829d03ce19ec887809d04ba0bbc0ae913c8bff341c671871d01ce1be438f44ab9ada395c7458e8103de12aa23bc20302f61b047889061053a1cfc3354115800604540f241938222064a08ac1cd0406045203ac1e5000611dc03a811319f2080c0bd805300c605240a3814b1a5233c4699837d853a027412e8305860a040a089c1e500060dac0e482032056021c6b38e331c96394c01881ef0e5501d60bd807519f2044c08681490e3d044e1be8d2480eb1b3c03a810d039a05243554075839a17fc0b98149022600ec1e680748bff0b9c82d811286c30a7434d866e810f07340e4902b06c205240434361840605ec14e81e70cf2051c84986b8810f080c6c58ea31e7a00c40f780870cd2133c2728f2f06c23cca23bc00303ca11dc692800303ca11dc10186bc88ef11dc257c1cd19f111de124817b00a607340a4814b1a521d2c69942939b16064c75142499a62073479141e59c6e079468b804f0526397c04580eb1be6054c0aa8ecb1dae09241da83bf1daa0d8c767435d84d609cc189c315062615d2124c501002205e43a28e95021a41ac124429383ca345c1ae8083052635ca1aecec10006079468b84af1b6640ac6b9835d1daa0df40868477040a064c2ff437d85d60df21aec1e51a2e000c71b804f02923b2c2ff817906ba14023a5c3b50a0112be07484ae8e8b018c10290108e830ab4127450180c6081414e85008e7f418c0f3473d8fe20d4239ac1471bf11cb609a853e8e57133c0434729810a360a392ce7101263c8a391c4e30d51044e788817b02251c860e6871f9a520e8c671471d99c6043c683471b8842039238ac7f103511c4e2b182c48e2308bc12746db839a3b82174c2e90b9d144e0a38dde8493144c1248d5d0222378a124c10d0e22092436d8d828e2335bc0888e568227044c6c1470b89ca3cf229dc53b0b9d044e0898dc48e070f0c1da8e550a7a393a374c1110326071c68746db822239c236accf90d9f073472246b983b216da355cf1102f60bbc04d8dc48d5314f469b46a3828e357229fc53f0b9d0d761da835c8cdf0b54175913d028e0762314c4630b9d17fe0e38e948bbf0a7407e447782923b2a0f2c1e51d81021e0bc81e3010e0652172c0cd01a6028c127423b85fe0d2a0f2c1cd0007000c77e800308ee3b8208ac17b00c60d9c1b786c11e3a1ae4791400380060b9408a8edb029239ac0f2866f1a4107966be8eb90406390c7358111010a064c0e58e9e832707bc2ff411585ca000c0f281150476024471d817b03fa359c0f58192847708ec36d80eb02a637e2187c223054108ee048823b1af2347408881cb061e00c474d450d873601b2187c1fd03963a6c0f98628847708ec0bd8061012207f4029830f19b207ac01981e31a56418c87b83690e0a34c2187c17b0122072c286423b82f602440fe830f19b21aac11d430f812204440f5830e822b000c08a81491ccd07960f28eb485cb000c17285df1a420524735866f81d6054c70045df85ca000c23b8d1d02a637e40a480eb1ccd0e9609b83a500e911de0f2811503da11da172c36f05c912ae272866885cb000c1728eb91e1212ac72180611db6080c029803b029239ac04980770726197436a8157078e127478544ab82ae0ed4785446f881a036a172c00305ca3ad477a80951c7601840fe8053007601dc1c98b7108de055c77b42e585ca38dc727817b012a072c3548e3285cb015c172447781221a8a172c00303ca04543748703166a077c021809102f6014c0fd80630d9e1c2c698815319e2027459a81df0d56343c1258ffd021a04d409b85cf09560b9412c85b70cd619bc80b8f8501fe036c21e8477081634cc2ef84988e172cd40ef804302f6014c0fd80630e0a1b3e4919001220a06a40f1825903d201cc6878135026e092c3674705876a1bea381c04303960dbc048817b00a607ec03187050e16024438183b30d560d9c753470b876a0efc1b38f428e0b248c32e91050daa078c0f4807713463ab2381c1571e9d1bee0ab8d328dd31ba467180e70df3054c67846e983961ba46d680e702a637aa37acd3709c634d2374c0910d551b8e184835a822b079408a86db811a))) (q (q (ReplayFast.packedGroup 6 0x19fa36dc04901a11b5627a81b88c5b4094316806c81fb027407e46d396920f22026c04d0049114626185a50ae908560fd821508a2439a367c22f055a0942360cfa10d651af615f8fea8d7316047cb40d387d2113a067c0d30032033a355c3331f291aa605a811c8d4715dc2f885ce8d37158c26c46958dbe0fda33dc3e3081119e615a82a48ccf0cf420446538b4e10922ffc5a704f916de2fc821d0a8514ce11082b904c9144e15485ce8a0308bc12944e7867a1072257c69f1f420a6a255c5f70b9d120e10f823e88f7171c2a0444788e2111a23bc06100ca06ac21ec3d9074b3f0437943a38bf2401a1bbc377047d0df6062840886f7130433343778a9e16c21bac3c509450d861f1844c860b15e42e742ef87a21502173c105089d0b2686982dc853f031c12a42938176047208dc15f0235096e843865284931dbc28d87de83cf088c15341e580c2017c0b0811a83bf1a7c0ecc7330b6106ae1ec84488327014c36590532002415c006835082b3116c2294137853a0b2208ac34d02072dcc02d4075805e023402d405987d21132001c00300b23ad436d8d1d00ea399c07680eb1dc236e46fc81551dee054c7748209011638ec0308053020635e401481151dea0d8c12d8eee822b055477b83b510ad040e0aa8ef702a63ba4104808b1c76018402981151dea0d8c77783bf0cba186c02d802d0205045602181551dee022c1da849d057a187c1e38087872601da03acee10db6347403a8087010640ac6bc40878e6a1b6c68e8075205635e40148115010e052477440878412021a08ac1770207071c74d408784ba0dda03ac6db1a3a36e4074873480b3000c0f28075010e022c04780590106040c7438d6d040605ec029811500860e945ff800902b1045671881d91b4a04540a98e78822b026c031829d05de079c08686790bca01cc02383630da639f2081c103022a04dc8158d82826f0df408ac1151ace40ac0d58da0822b0bac0bd811520561a8c04e84ad02e6052408682ef1b1504560bd8147095a05cc0a4810d022a366c1d18e128207364c0a38e2101d240ac6eb408780061b54043807503ca000c08181370326349403a81e5000607241b281df0e5212aa0efc03d06e9064e0e68d07010a336402183a5039a2cd40ef81598e5a01ca09bc17b06de17fa081c08700ea000c3928159039a024c698408782063914081808706de3492089c1310b9d021e0a380868207000c2578147010e07940bd8003026e044c081413785d612b40b98149026d021e03a8003010e024c124408780060a7c0c981e50006021c0e6810399e202740a4814b0205064e001829f03ca000c0c981491a4a0d9c23b419383260a4c04d814902960734081c20302f634a4699829d04ba079c08186790cf640dc88780db08f20b2214fc1591ce1021e0438d24852707346784193839a338a0acc1cd1a0d04de086872080eb0794101817b00a6018c0018075026e056471880eb1bbe054c0aa8e491ca2064c72783631c9a0efc4919001220a182c0f385b7057e14f472a84e90a65064e0768da101d6377c0a98e49013e0554728820302f6014c03183b5093a248c31c9001220a181c0f385b704b20afc072840b0905056609b807503ca000c0c9815902ae054c101817b00c60a4c0758e231c4a1aa434b84e308f50a4e101817b00c63a24745853d1d1a0f0c271869682b3000c0f28075026e064c149820300a6018c14f8159013e0b9c79d8305124640042db906104b20394210870b1e650c161df83631e650b9e0c9829302b2027c182817b00a61404173825901ca108429e836107860efc7a343619e8a0f047aa4305840605ec0298e791d120a7428083bf03ce3a0433c90930b6e096438d42e7840605ec14e81e70cf6443c89e815d06c10a7e09b800303ca01d40c9815505ce0a7c075815502f6080c14e81e70cf2424c712906109ca0d8c70c429f82f6080c14e81e70cf6443c33c90371bc6027412e80db02060b24205843d094a0dea0c9c20300a6018c14f815302ae0c140758e2103261b0c711430580c60c147389057211e071c72b8349805a016a14fc293040605ec02980630a26035404f815506923ce473c8f3b076a127449186392002441430381e7053e16dc83082590b22099407286950816108423f8f33087e139c393434982f6014c280834904b2039421086698cd20ed41df8f428cd33d3c1d98f448a27080c0bd8053041e0b9c0ac829d0a0211ac0f38679211e424c28980eb1c420ecc70c841b20c2016c26f802f06b60c2470a451382f6080c14e81e70cf6443c33c90371d0e378c1d9809d04ba040c06d913d0592162c1ed840f05c2196437642e79cf203ac709429383b20b9c0a981d9040605ec149829d03ce19e484781550a2600ac02d451382f6014c1b186aa85cf014c0bd81d902a60764149850102aa0b9c07683059d0e0ed474442e78d36375a149cdcd01da39e20ecc1d91bc603b46cd41d981d203ac6d2413783ca000c09b8149028e052c7248ddf1ca21c0c101805300c6097484a41ab81d2144a09bc1490006079403a81ab05ce19a409b814702963c44101817b00a6018c14e81d91e4a0c1470441378406051c0a58137095a05cc086812b052504de0bd80530a0204dc71186a9878611ee29e8e26826f05ec101829d03ce19e4849813686c314f4101817b00a6) (ReplayFast.packedGroup 6 0x29f429089009a4f147c45f4aab88e22aaa5efc0b302ba2f7a692c9b514920ae456f4d2188f211c455b433f88c601c419f83ae9a1f11e45594cf99f1616c2679c4c10332136227fc5b1031613fa678c6130b5d33b628d88e28a8f148c107854699c73e647c34cd987ae2aba66ac0b907f1334605c8c3a999f08843938fd69997146c47d4bf381722fca664c51f1229331e28d890a998b1cac1ff4cc188e6175a65ec51b111932ee0e38548992f145c64b4cb7844216442f34cb38a362a9a658ca370a3622ca46ec8dd1962147c54f4cb18a36237646e851711c1306e60d8aa699571f9c28d8804994b2bfc28d89169943257428d8882993f12cc0c584d897cf0f5c5f38fb4993b221428d895e993721c428d8934991b218428b8c9a90c332344304c3f987e3d8264dc51f0fed325e28d88ba9927145c646c51b0fe932262f88c7699071cac5254c7d87a212c24aac87d1103220428f895498f30f3c2a04c778b360a3c162487d8a2e146c43e4c758b2a129a638c5230a8131be107854498db14643f64c69831e3196110823c940f0c5c5034c618a42220262fc5190a36234a62ec5f10a81315e28d851910e51936107864c9503315c540851f0a3a2342540c9070a422a0241bc521106d31664898521150d315e28c85170a36233262ac8810a4224e2629c3c32081313e0db84fc97e715345f94bdf85722f7a53dc5190a2e29ea626c5171241312e18c84c698932ff41c543fd9f960ff2622c4731f8513de2d184f698870c441c54c3f8442432a61ec29b047e08844b54c3b89fe16c261cc0bf004930de7ec85b2986b057c4164ab588f22ad2555c4731555174e22384710ba530b6231833f06f930ae2c081d898530a2c1304c2585661bb25e2c5e91789308e15c86ec96d32da41704c21804200740684c1fa1e216c260dc5171545304e28b8ad49823163415c85d88d7302b435c4c0d8b0e16ba604c319072130161118b3f8972160c59f4c01856a3e1c7d5830e97ff0e445fec31906163e525fccfb90bb12fde199897497e716c45f7c73117d71a2c36f8bb897cf1ca41fc4be3a19616ca5efc68d1f692f76511839097b7058408f4963887a258a27fc4ff0e61258e1ec896297b30fb42ba4bd787da03843294bcd87ae2f325eac51714992f4e37786fc97a3155c2e74bcb87ae2f2a0f3c1e71f6e305a5e7c4b90a4a14525e6c0bb179716147f64bc9866a0eba5a1cb431ec12f1e1e7833306e1077e2c081de978b16542424bbd929a145c4a74bb99f960fe25dac51712b91af62c686bc826f081409b4b8f8b0a2e3a5b2c05316c90d3e1e0834e8a1b02242864bb38bee2f3233ec2050cf919d604986748ce30354338466d812219b21bfc3b106fd2ec615c8fbe973717bc5cd49a38bd6268a5d7c5e91f592eb65d187a0975307342a24ba380c2018c0f346158c2a3d8a5cfc17113152e6e16684da8c1b15c427e4005800a18325cbc49101a52e562f6848494d329a429088d8971f0f5c2094afd8b1e16142c58afc971b05dc10481a897130f8c22744c5898a00921bfc301072a0dfa5c0c039099e0c8a5bfc17f037118061d984e5099a05dc282870f0e1a1984300901520321b641a68351000e01ec0ca852107912dee023807296ef15742ab842487ef0f641fb4b6d87b21a5230cc6190bad2dae335835089d30c0c2744b698c861ad25b3c1c709b12d96031817b0bc52d7e2d3828296bb15bc2044b598bee12c2176c6df07f50ba617682e896ab05dc0d44b5383b63d6a5a7c6e50c96090a5a6c5730ace10925a5c17b0d2d2d2610190608deb1bd47c346838c021a0a5a3d0bd05352d0e398868b1f692cfe2d685e70e5d2cee25e84d895b315f456c44ff8d16090a27dc4ff0ac613ea59bcedf03d63bea599c6151f212cbe2f585ce965717ac182466787c2118c3334b278b02175a40ec2b51fb90456181837e800b00540028114851b166c146881c96470ac41414b1f81ce33b258dcb1b01d603b46cc4b1b9b4603a46f04b178362402406d4b1399e6039c6724b0f9a4e38340748dc8961719643a64b078d1608fa581c0eb01da367256cc2ad1edd2b4622e85ce956312f427e44dd8b2a137253cc3d714963e9c7ce4a4b81723f4a306c60d06a106262b785730311136e2d084da9487048c0394a2387d6281e18c85748897112c7c74a0382ca277e16485b293a70c641c549bf82da262a4dbc9b7016602e441f49b7900602d449d49a38a6a167425349938b0616b2396c5a70ae915362a6854f0e59262e23084b08e4b1684166872492f70a5c40e4975897a3e524b9c233018209524b1c4710885248e194833b00490c1e00c830691cf0ae416e48578b2e207239ec73d00b520ae05a8fd28a53167429448258b2e0b1240ec5f50589205e2fe863b07ed1fc610e85488fbf067c26c47b3a17a08fa3d1c221016608fa3b7c7310d16305a3a5c3d907f11d0e2c98fb08e7f1a3c31d8fd28e6b0f6405c872d87f21cae11f87298c961b92392c5ef09091c8e1f484910431185e2c386168e433ea43a4461784ca16c430b873a8a2715f4289471f88e21112308c61106951c7602380768e171a2c0fc82428e0b3d6423685d38de21bfc25044e980a605dc2e9434f89d20d3a381c38b07221bee22d80d28df31ac4359868b0e663d7237ac7430e5d1bb61648f608dd311041bf467f8c66)) (q (ReplayFast.packedGroup 6 0xf5c3758e790a4616dc4584713852a067c811824f0b8e1c4c26c50238ae21362468c289111623444678503119a3dcc679831d06760ca419b88c51ec21cc436f83f71192299c26187ec91a31f7c46888cc9f2f0f4c2fb854091a3145c46844c3816a0ffa144c4c311a6166c14444c3845e0a1c2618f97119d130e3ef8a8085130a247e6435989860d6427e4f978b06140c466819f049e094c26c845519e617340568923066e028446290231f2e2322814c0c70d9d409e261856f204605441c5844ca04715bc4e98452a0431b9436f86590dfe3fe280fcdfd03de358280ec5231441406e23183aea02711f431c500d85524032808c18b201f136425e8f78850b0a147e8500d850a1c42599cb331f913d4e1dd83b507863d4a390c58d0e423efa089c1330225402e1dc83030695402604d80fe971311645c4466f8bde0aac2bd866e8e7f1cfc14d5007856236f2802c46b09413e2e7c58f62a00717ac2424fff8b0a2d1a7fdc58b0e42430a7fcc2e11fef19342514fed85623fa27f5c5ab08753f7607d90ea9fb308847d34fd584460a8a7e9c3d7081d3f3e19b8f949f970fa424884249a1703a40738d0a9f87088c2f34fc1811e024c0794fb988b2173a7dbc2290566098a79cc46b1e713a7e1548e9e80d3118c0344de1855a3782595c5b916552e7e2fd8b9e9e7717c43574d5d88ba3cea385c03f1f8d07de0fb870b1ab93e662f684571f311cae52582230e55196e32d85289f633e5467989229f5f02ec14d4fad9f460a6a164c2c90b5d3ea62f685b90b9d3e9e05987b29f3b0f6405a83f91f5e3f827ccc48709613e4e29b85408fbf12f43ef4f8f84fa06f41414f89958e2bb42368adc9f0715942b380aa9f030cf47ca4341868236ca197c4bf065e3e527bfc3431b653de629b85b69e9f27b47a74eff8a6e11ea30ed0170c393bf6279857496db1cc45b68a6a9a43169427e4d0386863bfa5fcc04b01a12bf66908efd159d299e75a8024945328a45334139829204e21f5c4c109b10c6e1f5831a95872bf45614b1f856a2fe460b4b1b9636340c58f8ce09eeb14644584f69867a0eba7aec1e905b53d5619783e5081127b6290851b13d93d3e4558519113928c6290851b14612f662d18bd88287171c0a14f438b8e150a79ec2b9056a221a79dc1071d451cb61f4872c8a1b00cc2864f39877619a2013c02700811a36346823c9e5f0f6440b48a188e62282788cf11122d28a651482b313a13c9615a82dc9d6b11741f881070716114a744c38b1d6933667448cd915313b6e2d28a5f0ae9278676d89e09e232bfc0ed8a289e1b13642b884bf09820954785c0bd00493c26118823300493bfe156832f1dfd297e11a8a5e808f011c8544deb884610642ba490387d23ad2479c90311fa11b44794a5f846e0092510c5811bd517762eb85dd0b12288415a8a5e8c33160430c4eff818e3bb24f0c9e1057e261277ec473155d3bde851827a9deb0ad42ed90df05493bb64b9825504620092774c5a707da08dc2ba49698bb225a42eb44ab88c212aa5afc157093205545af496998220ad44b4847112cd3b8615a82a09b7f348c6df80ed1cd93b6e15c82b512e13b5e0aa82609d971174082c10508a5194e0718652949329242388a528e93198c3a440a3814602942ba4c458172311275cc14b02793ad622e844c9d5f088c11089689d5b1dbc7c34ea387e2113a561c58315852c8e2c58b229d3f0a441d14e9b82b611ac4c54e959cbe093a746c2b905b5184e3098f608dd7162c37585d69d171b4436b4e8987b20f6c5484e878a3a2352262c4c3098901a6198806896471b9c7b283db08f210442ed80d5164523a623c88e89cfb0cac2044e798b1603645d886eb8dd61042738c3cf1fcd39ae2fc90be9ccf430c615cc2b0e91397e0cb819d0049395e2d281b709860d5427e4cc98a2e332272ac51b14b1394e484851b15e90f1e86c83c68c0f17ac303465b82ae268a313c65b0c4d394628f85171225333e2c38cce9c9f147c28b88f88c0f14d463c4445888a1a222fec593044217f2140c281047d11fe31c860708fd392e11080b9047d331e6638af6813311c404c46c19f7a1b0411f4e438d16191a71bca07072138ce01183f29c6302b41ff4e25852a137270ac46d0941384e2a48e0d83920dc2704ccbb05891cae05c872a9c0304f409f8df9808603426f9c0b9198932ee7ca84d906d232ea6f5cf690b61378e05480e48ccb19947ac46ef833e1072222c6ef0889378606181a304a9377e1b681d29bb30f6c2368f9c8a0f18242834dd792463e52641c0b91905373623386a29b7b11ac2424db98b4a0d5c27e4d7382ca0b826b7c51b1115315e7cc85b094d729ac290851911c129ae535851b1189315662b8c5496db2db46b985190a36232238fc3d90e3d29f66b78a7c9b67068422a4ccb99962b6a6d6c2210b0e098a676cced154936962398a789b4316042c3858313950bd617a81c705ed366e2c3858512f1366615884849b2b14644e64d9387220eb2544ca890a32146c46a4a89922a14845444c5f837a0b1262ccc5f18b135f62d281b7097a13e26b9c8f90a4229d26b3c3d50aa6359a6b7c51b0a32232a6b6c33712e9359e7e784089abb1ac41704d37a0b60dc2379c4731fc5199633286f298eb17a463a4c37986e090a699cabb0a3e23ba695c15f023134a6291854294fb) (ReplayFast.packedGroup 6 0x335c6a5820d01d6352469f81c1037a052c6a38d411aaa023401683c31411412e0e091251a8d40d666b820d1e1f352c58bc14902a61a0e69f834d81d634ea103c08f1411071627a835a836300440d6c1c51a910046008819586ce353a008c011028e34ea008cd431aae13941b68d4d05fe052c6aa83bf069a1b2c80086c91f0a004412e81491a9500460d6801108dd00360bd82031a9a3504787803903d2081c34181948017014412e800b20ae40d484980110361002e005800d162d1b0e1da86c2861b018c1029056809b0c34026504989ca355a81cc02d205f023c02d467f839a352210bc4e506a1081e0f4821683c7081c0f1867f0a5d01ee03d83c89697018c5a5400189c60004817473d83963522000c001001a1cf2743c4af1fa9061e27a9039030e3a1c1ad41878862061a743c0231d0e06e20c3c4f52072061c743c2d10a6d0d9628f8e86830f10a436a8187030a44341b2857d1e790d9682485eb2096070c1b28548a0971b5400f801b01a240e482482cf02a6052414c8b1aa0930d8c81c904901f21522824c5f905a540e627a90390326411e81d8536a08b28d415a89f4a07f226c81f851f2087271c52d82b3143940fe28f896d92da25fc15f89da92db0ae415a896a919b233415c896c9e7b107c20b8574913722bc444889b057e230a457cf3d11320acc4574a2996fe075a4f0c9e114511fbe81f87ef01721f9a81fc0b3016a21d2173c45d05cd40ee2f58ccea07313d429b85eb207213d41ad801d0dc640ec5e0853d00ee01cc81ec467074d40ee5e084f520720d6c37183151f2a14f41d48a80a07313d481c85eb0a6d40e627a8ccf0a6d40de0488278a0671084818c0e91755164e1ca8592828315e42bd801b028140be10589e2874b0f641d2844296d305945b484a08a27144c15580ce92db0ad44b64fab836e07525d8cf611f563d6a462c8c51761409e2f58c78a04708745d9501580522dcc4654fb98052142c4658f9b8c5e18926c0ce6d01d6381a59bcb371b01317e25e859709fa317c59d460d8ace1832787cd41099e353273cc21d070717e41c14e4187d208625b2c4bd097e10c4357835b16c93696011802104712d76231833d16ba139a677c3ef19dd02c611380b1047d313e2ad855706ae313a6cfc5c30a9136660bb81ac9087161c83d8c648d77405435d42c98b0e0b22403c8430172201a6b1c5a505050a461488e6a99df0564226c1510899333e2cf84970909277645e8a5d03b6277263ac04f00a201546774c538af616ec7dc4baf98ea055c5d74b6b88e22c9a5b2c333178e072422a4b33807601da585c04500ed0a8615f8229054129861cf804300ed295623284088e230a1c38848e78b96172409e48d59e1e139475d48d180c6018472048cd94c2277415f89809197020c02d41cf851606dc0e748c98bde0b3c24248c59616239a458c0eb1b3d0016272800491170c0c1dc834c854708a4151485f80c601846b1421582f207a410a4533840614ca414c023004208e4186460f8c1e18c23b3c14702791a5e01e80d083270c441ad400f83260d3400780150d2d1d960fd8c528dd705940af88288c2f185c52a815f1065185e0b2815d10bd166e028805304cd14ce5b28b6a881f115c243844e87bf027c072428981722c1a140c28111a614cc4638585051221cc3b3876507be22c47b187310e5e1cec36f86e70cb2185c2cd88cb0bee0f4c375820f05c2056c0ae87ed131611ac21988c507ae02e4208840f07f61ecc06b82ff0072133c19182251f351bae2cd8bb31195166e2cd83df0c2e0a044698533118e22c47b1873b0cb21ce432186490e621b7c144887302ca292c7de82e1118a07fc3758e151192116420480ad01ea00b439ac08d0cbe016a375c59b0c2e15bc7ca84cd1199185e14088d30a66231c7b187310d160a242cc887287bf0a24439828111a6166c29988c707be233422a818b1ec61cc4345859887bf087414488730502234c29988c70a06233c7b187310d160f7c445828b036e1bac0e743df8502234c281828910e61cd40c8818d099614cc46380d9051221cc110828111a616143b387651ec6185c397869304ce08241a8866b199e0f741ef85e28e6b0a244398281187e234a375c18b0b31166e14088d30b36233c28188cd066e231418e8533118e185630a8f908b370a24439859b0502234c375888b066e23342668c3e8dd7166c19383390b4a06dc52f86eb11921cd432d88d48e6b14cc463828111a62c8c3978f628dd70c9c19c8a5f0b4a15ec2dd83e308b2409c2ba459b863a231429988c70502234c32d8b3311a9166660b889c8b270ec41e445338502234c144887308522fcc46242818502231c21788cb0b360a24439828f052e222c45882210a66235415c86c1017210ac4624533851221cc2cd829711620a3c44582210502231c2cc85e9085e10ac46588c50e6a02e446486c109223662140c59b051221cc21b88c507ae0a3c44580b901b208842c98281047e235434485950bd21a4c3738265200e1042140c221052e22c406c82810a65166e144887309ba23542f882c50b36166444588c704421bac4628435119603647fd82bf11391bae375843911951bae2f882c50b32231c14488730b36222c26e8da511a90a2646888d30be22344469829509ba2354144888b058a16644638439086e232c462847301b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3302787d00709413c3616e90d31f0d3a2e28b84a49cfb03ec08cc0bb0231111607d844505350dde16e86b10d661a2c39983769bcf3f7c3a54807900e02d4059893e9b570ad47de4d9982c23c925eacdab1a16379a0efc1df18f104667d6811894a3296c28b8a6490b72f54528420584120814759464d8c9a29440ae885a99df043c79242418e520902660c2b51fd125b64b6904298f30ad47ea410b8216114a609c2bf21852c9e15f8fbe95bf304c56d49ad8b0e16044d64ac395fa2b7a514cacb0a2e2b324d1c1651ed9004610480108b17162c660495f870e33ba08ac3b9022925761d9823a92b7118c73e48cb8052232a1acc5a306b124e62d5893886c311641b0485f80be217a4a7c5bb209a3e340ab8040928b0ab478645dd964e1772396c5bb0e5924e62c08ac2926b17c463c4677945207522eac0491f8d0dfe1dd8395093a0dfc7458676870b17541c2492d818a02fc262488186660e9a326c15f02ca20ba252c92d0bd63c3c440895d094a253c49c89350c9a25142c28f630e72190c7fb8c1e8c9b22044ae84a5129e24b4787864d08d6128438087330b62160c6cc464d894a253c496859f127224d4440895d0bd63c3c4d1848512b60ac42c185b10e721cec32186590946193416f492d927224d4440895d12be3c3c4968f6d9e4a434c7e44f0f927224d42528165129d22062f888809dfb0b4c78b4881910231526acc2b31ab122064408b6586662d947ca4c39867a0cbc7ca856f098229546168c389c8739c462a4c618a6a2e6a49ccc611ce224e26c0c0d91b012ac62cb8b3b037a2ac26ccc65b12b52cbe2dc8b2e98a70aac2fc8c529b030afc1148ffa9ab308a43a14c2988be3ea249ec15d1e4920160db8c28894b12942168945086624f421c895d07a617dc4df8805179702d45e54d5782ba3d8c8698f2498fb17dc22f8c7c894b12942fb8541087225742358523091e18644af411981760462691cd811a45349e28b8d269aab28e405d88329aa7124c1734d518b420b4413d4d4f814e08e26a6c3d308750c4e6d2831295a316ec5684bd381b22f4a299ce5b1be203ac68942a382f614ca12dc0fb02ba0acc7f0825b0545183e1148726864300cc190860f00d9352e028804f01e535263b78fc89a8f06dc279800b1fe208e26a2c4cf1f71350e2b88237046a375a413c0b30172209a6a0c2cf207511361998454821711340854d3f8036007c0664d3d84961b6a1d4c3af08b60e441d4421581220b5c14e82148dd30eec3744d3b827e010c09e4cd78206402a637c51d0a322bda5e9c0b301de390c7da4b4b88c62a223f8c5c50fe12c5e2be8f09004e15d2576c4a117a6110a556cafd15dd18b624482e6810b00cc04281110c5a03fa53ac5f71ed9282628e851714e90b26159815d0591248e7d88cf306f6248c6d949e38a362ab239ec35709f706dc27d471d8b6603bc32487388d6f0c2c1c8469983b63b92341c021003a032a340c3cd1ef519fe1018b4a853f0ab414f465d8a2e284a319c1db054114c67e482b909031cec51086590a4631bc16d43c18a2e2bb21dbc045148506b604881ac87430aac17b41438b8a050a09cc14f02710e361cf8077003a0e2a142c2a905090dae1cf8078869b0e8438e42c7805e40ba13bcd99005a0b1a0d6c20120ad06561d98698830b061413b81b8802309740d4400f8842064a006c3910716116c227400b89de3bf2000c00d1aa600041da8d5500160f0466b40018002335c005c00b032900060088d3f0002018469e814d069900060068d53001e00040d68d430c66278a0d8c6250c3e19d2008c00d1aa6003c00081ad1a8600440a2814919ae34f46a580610412278a007c08f012614c2000c00b1a9e00041b38cd6800300040d686331a85000626f800b1a9e06b46a1835f1aae3534000802f1ab2282403280611aa234f40c9814f208d002e0068d53001634ec0a68d3d00c206b46a18053028e34fc04981531a9608240aa86c31aa9002e0068d53076606b46a18053001e34fc049800b081a35540ab81511a9634f4104806120ae414c0758cd706da355c35b8d4c801700346a9800f1a7e024c1d981ad1a86014c0058d4b029e34f4030836b215e06b46a181fd1a8e003c69f80eb03610dae0d690491a85002e0068d53001e34fc1d98093035a350c10490490015003e0068d53076606b46a18011028a052c0a48cd71a7a35546a5808f081a1202006c00d1a8e003c0d8c67f19ad00360078cd70e7a003c66b836b035a350c0078cd7036234fc0488d57001a3512007cd57001e02346a383b70a7a3562007c38d035a350c1b18d4f09ca003c319c2091e1d00061058000871b0f041c68d54878305540a58682835b06b469f81b1028a052c0a48cd71a7a35546a580611a9207040de8d471a8202340ff802d078218ca1c6c3bf06c6353a0d6c38d035918ce6a983631a9e0efc504438d81d634ec6a481bd1a8200b40e08d4702a6352c045838d0cd914c669f81b119ad0f061da8a08876f0edc6ab83c11a86082c271865d1a7603ac69f814b029235546a585d504ba06bc33986330a61197610581471a7e022c00043c1809e015c8279035162e34ec6a5814d028e34f469f8061011619746a4868120950ede1e083b71a9e0d8c6a9504fa09e052469f80eb035b06b466b504f835a335c82780611a7a05140758d3ea09f) (ReplayFast.packedGroup 6 0x160401c80db107e145c42040399f921cbc37387310dbe16040db84df07ae2f340d6828901721d5c2828755043e089c1128c3b07f61c3c6b180390bc6035417f841283230f4c2fb89bf08d618642918f9681df02c401f802701de03ce21980f31ec61ce4324858502860bb4422815d0166307c1bb80f5032230ea0a1caa317962192077c0b1007e009c21980ef01e72fcc54940ef816200fc0138433016e16147b1900d0e621a2c1e981b70bee26fc2d281550506087c0a1403f851608740e78fab007e0a2c0db85a51cae0a1413d81a481630b442944027804e02c405b8bbc8163009c05880b7094a145c4a140b18162009c07780b71d1503be4ac80b7850e1af2013c027016e28f428b8a3e816f02dc013885b016306dc05840b7804e2942058cfc90e5e1b9c7b285811cce162c23982b103bd009e0138fc90e76196405882b114420b6c291820f09f60d8c2a240b19f921ce43248581036e02dc07980b11092036e0598fa702ba03bc10f8db881633f2439c86490e621a2c2c084df04b21bac7b680b1099a206a058c50510961c3405980b10c7e036c07740f39f921ce4324872f0dce3d942c084df0b560f04079843b082a148c23c44158b023d9437383c1036e169427d8b7b068e358c59180d5029a1054209846b0aa62e247d3885088f3288415a865c81e7141442c862f02ba02cc3128c3b01ea412c1a440b788fa03cc05b8479151a27f483782b5203911e60db8fc90e5e3d9472b847920de0df42918d63144218645b5814d056a11ac5c489fa88f3268c4f840b7836e16947e4872f0dce3d942c08e57078202dc837837d0a46358c5918a210c32053415a846b1712281205bc7bf13e61f0405b43c1836e162c23981df8a4613ec5bd83471ac6035420a40f388fa03cc4ff89a3156503ce26f85050e1e405c0868fc90e5e3d940798a0f03be3ffc23c900881e7399c2c590450a4641ba013c027056203cc1e08ac71ec61cec32c8fbc81e71acc57340279cae06dc39a805700ba297c6b180d5004e185c27f8ac71ec61ce432480f28e6b1cd4013861709fe2b1c0db85851ec6307c398872f041e1a2c37381d1031608f460b8553043e358c06a814d082211ac5c48a0d03b2285227fcae7157e219472a8585016613fa013c7351cae06dc1be80270f66306c563c517158d306e232857b0b4a16147b1872f0dce3fec2ba892d08120cc47fb47b395ce2afc50e8e551ec6088c0c590ca8e6b11f460d45e59a4e361213dc235059609ea265ca5b035a290223ec5ab07ea10ea23cc479103906460c8818f03fe1cd2176c0b90b6230ec3d98731099e154c17640b7816e3db20d6c3d7017216147b187310dbe41b205bcf630e7619643978f650e621a2c2c28b47182e207415a90e5099602dc057818d08fa17640d683dd0bc941b68368c3a8997305c2658fc2a0e7064c1b844cd8166133461d437d88ca15cc52f833906f93d762398f5ca0df06dc2d284fb09f215bc496835f14a941b626783faa0d30304012500d92b22a8c8338a1c9ff716941ea856f0ae63484141834701aa104a78ccbf312b139567b187390c92161472b81b702ca307c10781d100ae01740798a5f1b7303546b146f98df20b6a6c2ce5511751ace0b2837705ba02e43598aa30e663d8c2148abe8d7b06dc2d2822f1ded0a1611782850d7a027c13f4721836e36e2120c3d70176090235ece5f2019151e60885471d190aa6100851f20810a4615482908bf703647fd42a181b211e439041718bf605c41d04263857e08a42c08f671ec23094398872f0e761af434e86930cb20f0c150826321ca024433f4bd382be2f4a08ac441022935fe6c28f19072e0e546bf4f199e320e6c6c14d859b0a3c8c1cc8f1a8cdf16e43374143899a08f209cc143027212123b3c14d0ecd38ce06386ce8e0334fc12a41d99c2a1c042c281d899ab054c212467d8b420b445ca44db87b202e4120c24119a9129e2dc8ad882f3168426d8157094d01ae00f8e32806300c40f7817900d6435433e4f0b81863c2a833c0b9168d183e1eb860e853f031c14f857314a9419607580e71609418e1eb8816a0c3031c52a505f88d63f8a33dc4590cf5417616e83b5012a07fc82cd0410a422dc282ac15d0dd93d760b28f8a990708846414f5b85663d747ad5051818e0ab452a904f8ae60942826c31d07f52b96572851d14fd27a64f48521114d412e0b18c1f011a03d2824c15502a62f1264fc2d120751c9e111868b182e327c3934e238b86150235dc5c30b960bea0cac39b00660bfc0ca86bb064526b62c289ac9af3018c02f80651af138767af84088d4b1a9470c83bb1c391a961df83b91c4504de09b829d0d4a405c08047498b7615d41f7c3f107de0092134c74904d1208e0af8822a08f016c465802b0001164e04a8592842f05dc10b465f811a197c03a4d0f9a1e2b9a3b7c76f0b5918a62bd86289ecf3d847b38c10a017042424980d2943f052c2424115822a287c805504388be0f441d546cf850e1b3a81ac57307ca0f9c72f829e96f7159c2b884f887570eac5bd83a6a05f39447294ff78a3e14741404fe18a46162a7efc68b1e1d1ca6394874a9bcf0a6c347863702be3f82583c0b91bcd153e2a78b069fab1214321846b1f893ec60b286ec9f5b05246674fa98ede16ca786c2b51e193c3e37f86b102ca3c3c7de4f7b88e2)) (q (ReplayFast.packedGroup 6 0x9fc28c88cf145e0a444f5465d8bee0f4424789be8ca712446ae463f94ba146c45e463d9392146c4494633894a146c43f419b83363d7a131cfb1149a098c50746299176296431989da8c33250461f899e88f318642a984788c333f248658c548c2f146c43b458b8a36129222bcc3f18a9042e22b810a874317dc31e42ef94b62bdc4858a1d0523076c5d840e185de0a4206ec16b0741009e01380dd01c20cdc2d085eb1a8611541688f8f02aa1212070c0dd016203822b4c14b03c114d605180cc8a5b1be414041798bd605e2295c15505050a0651882810a3222fa287c9d300b1122e24584b080b3124402c44ff817e248a244c19f0e2103ce25f84c10191037601380f317660f4c6a180dd0bee3e4a1a1ce0d08a9037649185a5167606dc0e380dc865b115c24484b0807f00641a1803f065909fe5428521121900fe19785791f2a15bc2b48563007d037606e827e899b146428d8280830f061c39841cb817e2952079c0271246037401380e11f9e158c19b8455124635b40108d43085203cc266827f03961232266c1bf091b0d6c1b840f381c2009c6b6833708aa10a449c818b1ee616ac07983c5099903862d580e1087511ee0c5848c830f0bb423f40e1804e248c6a185a701c213fc7b98287033e17fc13f871102ae0da423d818717ad13fe01385ab01e631545f98a6a89f711fc7eb448d891a315405c8a6a899b315453e8a891a92315c4f688a0891b160461d8c5488ff1b7c1ff8a6a88f33f24398869514d503ce19983cf089a0d0435584bf075201cc81e8c391246350c21d8479083603cc5eb441b9f1a106c6ae447988761aac25f85630ad215bc2bc80e108421c2c5e344158a3212921fdcd2914410cb622a84d906860dea176c7ef0a364342026c57906f601347ca4163804a0dec0a1c32d1f2903ce2d381571f1d036e7cf80a2804f009c0b180b1891e19f2013c16308662a040138163028610b449c847f07a617dc17680b10c7a03cc1fd841501b50fee1fd8a3481e711842fb80f287f724cc83389da828711fc0b182ed004e11e4187848d02860fec41a85210fe90fee0ae83fa8287050c55f44cb98e22882246c8bb0a4228b2079c287045e1d0456c81bb129e03ca20acc2b082911fe0b18027061e3fda23cc42d02c510562c085f7016218f41e88523041e175c74d8c1e861f14dc0584163861e058c013847908520cfe54085b90bd611941e78069066218a4357833f03260ebc1b881350392070c20481891c390c3e187802708fe2b8c23c841514f60f3c240c46300d20cc40c98d37075d11fe187886102c60c3c23f85a10bd6105424684811575123624685a10b0605842f58c1f0902146410786af14d912362d085eb004e2ae4240cf630e721cec3218659040d11fe176830f1b0911e62d5843b082b327c0b14413920a146c578430f8a06009c13c42bb9f3e3ba213cc51f0a2e2432103cfc5200e3eea0b1c2ed0826105410382bb15ce293423c8e33129a10a45598f630e621cec34e8659141e0ad46a48f6d21ca288418781630a4a09e223cc41305762b9c1768a4d040e21642148ab31aae283a15dc207082a160c20982ed0576296c3ee87db02ca16c439887390d16190c1bb88651c66256460f820f08522afc70a8ad707c6287414d8c17015a062c52a836d064e0ce40e88f8b036611ac6ae802486ef16c439d86590e72190c0b28fe30946417460f42bb88260ddc23c8f5d057511e6214820686ef104c23c42078b56081c21d42bb934627fa103c40b082a160c20982ed040e283c57387cd0f9e293454d82b520ce3db46608a21129a05740b1852d0a56216423f86b90d9d081e20a858308260bb41038a5b0fba1f6c0b28cf90b62307c48587390a42084c108864309460ed45b842078b0611e4240837702ca268c7e487a113ea24ac39887390e7633e436786df0c92190c32c8475015a0ffc07a84a305ba00bc15d820686ef268c3d08377103d120623e8bf313e911f67e4873b0cb21cc434e82b51a923db4872830f1442059c287827888f30bb46c244158826009c50b8413004e0bb452b8af313462b82209c50305da009c2098a11149e2ba4154c581056a1f441248f6d198228842d8816307861cec32c82a921c9104e2818027082a104c28180271346147c45444138a060bb40138412882b147c48844138a3e22f21fdc581183e083c5d943c188ae173a1bbc1651f921ce43248d4b0e76196432185811f8a128c60f82dd08ea025415d905885df052474f42ed859616dc013828b043a07840a587250a6d0a261f08424850b343c565427b87d2354a113c3e308b2089608580a108a5077e0a68e40839f2ad45b041ad863a3e420c8cc6f150503ce2588149028e0982064c0c920d103be0a88452816317dc177403f8baa1022013c027036e0d5c39e860d0a6a00fc246849316bd00fe390856f06ae194a013c027016e255201cc20f0c79009e01c80b1007e009c077843301e616045f98a351166063c4138c3a81e728e45208a5b118620cc6aa818f169e20aa077c039016200fc01384330322132c51c4039816200fc01383d300720ac407780f309023f22077c3d30bee055c4df40db9e322a8a01cc0ef0b0206dc058803f004e3f2439c8649032210cc01c81ad01b620ea0d6c2ed01b6212a01cc0b1007e009c0db80ef032210cc7e487390c92) (ReplayFast.packedGroup 6 0x66e0cf819a8c33145c55c46138e621a2c3978d67196d02be61f80af168517b628c8d6e89cf263c290889481e703cc273459b93da22aa079c0f316b90cfe19f8545992e324c28b80df059214c628d88a6867f04842f281cb01be16b419f80df059222ac28f8a18867f1cbc349833e8837106c404452d8be22d92245c5ed09150c662b7831884cf1704133419b9a06066a289c45b12bd13360108eb4828712fc0a143e587ca256a16cc05505b1132e0178cd686330c6400642678b8e144a090c0390b560a646b6826681af16ac14c80df086616cc39c8643094a246448d891f02ca385448e83e301ae295419b8c4c81af39cc2d987390c920434056812b02421c7407a8d871c8e035c465861d01fd12ee7ad8a1888f7037c2d9872f0d26147c23d88be89470f7c3b3447d9386147c44a40af806a1a4c110859b015d11ee44a88ef1ab222aa22bc51b0fdd1096212815d186a216a212c82d02ca216220ec15f12f9106e0b2880e87db059440043e78a3224c21eec6b9168602cc646433f909a20bc6ac882085df02cc40842df80960b92113c0df10d2273c53282c9144d02de1c5822680731f7c05b803884cf196c13342db8ae60f9c1f28e5f04a5099e16980df207e3c5a131c2b91e2d00e607082630cb617dc2f286b9150200e437c426389be196c06f85e50d72098c28b851f1202226c501426385de25b413140c98192397c12b40af815e1a4c06c874304ce05dc10483510cd6178c25d83dd0bcd0a7e55389f914722d4c47241a3968630fc056818b14aa15bc20e419b818e0a7c52a81a303350a9e2928f66850b08a415342818b0a161c4d2427f866e1152103caab050906762b785710ac602ac0c3c15502a612120b8c5870b06270206fc0df0852037c0c3803f02e2067419f418781be0674240843314fa009c0ce817101be17ac13f81871f9e10a40e583371ee6120422a818b0ac6009c2d887390e760a0422b86430cb2081c380427f833a037c2408171004e408c10e81871f9e3f942b18d41078a23240e5846b18ae29f20c3c19d0e42037e0b8827f01be2ecc49185eb07a6008424789bf0e6a10b40ce835b06860c7401381cb030e0b7c0cf84d90ade158c2428153029e02ac05684fa830f05c413f80df1766248c2f583d30042123c4df8735085a06741ad8343063a009c0e581870b61037e2d5843b04fe128c491801905b611ec0b883ed0b3e06742f5841b2076125c06f847d0562109422a836303161524107852d18a9106e1e7846706661abc44083430836064a251c17104fe1cd449180210716009c0ce847b043211a459582af033e3dcc26c831d0ade158c23e81cb004e16c43988a6b050229f436f870b07ee1bac4d08c2513f511f606f849707e30d7c212421987e21254084821888f705c42d58d41087509fe13f847b02e21974540447b9fd62a0423d81710bd6009c357820f20760ac42f286130d7111ee6a0817084ff2a040ce817104fe408c01385eb0d5e10b410781cb091e31f40ad8c1f0bc909fe0b885eb0e1a16ac13f82b1199e10ea13fc027191a179482a86b88397160c31e4171899a05c401f827f151213340b8803f04fe0674013844d0316067c6d0861919a2327201fc4651f9e0cdc01f856f03960dea13fc19d0e7a05c4266867d04fd104e6f082db833e251213fc2db02e209fc23d900e85bf15c411882331bad09fe0b884cd05b6009c0ce8da11246008475a85b10e5e0a0453e827f1eca1a4c62a89690dda11f44c342db82e2133435584bf079e119c44085ab08760aa613d839082e3067429884cd05520f4c0b885f7033a1d542654171973e08742358fed02e10aa6013819d1b421c3416987550d7a3f2451087310e5e1ce434e86930c860b6c1e282a90c52104c27185251f6e2862154c19d0a060aa425181650c7d0b6e7e4873b0cb21cc434e8a210a46151410782df05b618a216fca210a4615141078fc90e7619647f4819d0a060aa43ab815b05be18fa3abc7570f650aa650882a9149d1d5e24e87568f67083c73182df13b91d5e7758e7b02ca27723aac02712da140c46644cd833a133439ec5f707a63e4a390ca8109030f3c21484808ddb0ae4608852509c636b425245318a62140c663453184f22bca266c531151214c43908027033a36842d8872f050229f4349827f099a3d9c15c86ed0a4a138c0b08fb7104113362d8873b0cb2009c38084cd1b3225ba380c80b0a32204a298c721033a009c39a853105de140c38089ca85df0bbc4e345318e6a0f3c39080270a611cd61e78923089a0ccc010906b07511c860ce8f788e1b39c45404677843a19da0cec65b033911e619c83271e11067623c8d6d1502009c23c8d6d079e39c438640c3818606740cb87208e1f12940c78c3f182e25ba23cc65b0e1e1cd44ba8b3b063a062c0cf847915111cd63878a8081870ab43a0825701863c22390c2ad1e163c241284711815a11fa387ce710cb60f3c5fb80270e1b1ae429887018e022942298c5310bc91c2e36f8f9114d514c629886b88e033d84540872f079e3d9437c820f0a8a148c6088cc905dd1be67b0873b0cb23a3416d82ef0a3e226a35ec0270d710e161e183848d731ae4448851711291ae628d851f13851ace118870085e7427c1794529859e14a234acbf30ff919f60cf894509b215c46f0463d8b0a161c4d3427f8c7a))) (q (q (ReplayFast.packedGroup 6 0x2bc06b8121018e066c05a85ec833733cc22f83412086050c012900b0721048605a81210bda07640634121816a035c0b980df0b560a64739841b08ca107206bc0d70cfa031a06bc0b501ae146c4468bf310d9035e06f85ab0532031c61c832f07160a9c77240c78d7202d606f858701ae16b439d86590e5e1a4c7b28731015e068c05a80c70336048412a8f73063a089c23f859b04520acc61280e704c9095606f85870b5a1cec32c872f1eca2a04113c5f708be0f442a382271f5a122a0cdc0af084e048605780d7018e02d406f85870b5a1cec32c87390c8619346128c2305ba0ac44108a13044e3f142cf85eb1b79031e05a81a30072037c2c380d70b5a1cc438480af055a031c090819f09b23dcc2b8831d04aa0764388412181ae068c05a819b055a15f406f8a81024229d416985591951066e06f826301be2a04090851f120222bc50140c781be0f840cd8427018e098e57183ed1431031e30e831d018e066c1568a81185a0cac776818b09a612d413c40b58346037c2c380d70b5a1cc436f88bf04c620bc1488a37016a0ffc18e851f1ee62962148c0d7117e068c2f2819f08aa0cf45184263834619f42f241a381be161c06b85ad0e761964398869d0d1602bc2528221047a068c21482631eb6392c4fb42639c9623820d1c4a51f6a02b445f8e4b18d228dc52c8667146103ce06d80cc81af161c0d1826301ae067c22a831d0522037c079851b0a32076453584fb016a1fb2079c19f01e6146c28c87ed05922272148c1a304c6035c0cf8455063a161c14880df0b5a1cc428d86df1166130c3f54291833e03cc28d8f7484c7037c0d180af0b560a6421480cf08ae372a0d1c0d703463d8439886df04c60ab40cf8f7309b20c742b88e3104a9098e2d580af01ae037c14c8ee50a223c9c5fe82a88347035c131819b0345098e1488f610e621a742d580af01ae33cc06f82991dca098c2888f2718922ff41a083910ca60092131c0df05a610a4131829e8523035c33e85ab01ae33cc06f82991dca0a447bf8c39065e299c1c782a78a223c9a148c9d503b622ca06bc54501ae00e414885170bca146c48282a712150a4654081218bd6129a06bc0df0b0e16b4398868b01ae392c43e40d791ba02bc2f280df0b0e16b439d86590a2e109c298829105663ef447f40af815e035c09082b7133626a45e588130cfa0adc06b847c856f035c19f88ef056e04840ec852114dd0cfe09082b7033e037c01c81cb01ae16b43978693015e0cfc30a831d08a90cfe51b8d5913ed0ade06b8d3301be048401c81cb0b5a1cbc37380af0e62237406c83d7082211ac36f882b056e3232090c0d7015e12940908bf31335048606b84a501be161c2d687310d1631940c581210b560a6422a8b3b07d606b60dc8dde8243035c057847d094a037c2c385ad0e621a2c23d8e4b153d035e09080d7035a1ae40ecc19f089906b609081ad0a3226220d6c0df0242035c01c81d9039616b439886df035a1ae20ecc121015e32f206bc0df0b661cc409080af01ae246c4ca80b90a9e3f6c4b240d7815e035c09085ab0876353465e8bcb0d2a161465e83d70bee037c2d9873b0cb21cbc37387310dbe118435c8549041e0b840ad8b5908d63f4c208834701ce41341a1412183b2048419f819f089a146c28c88c6867f048406b8f610e621a7428b863c83b3048406b8f610e621a7434580af03b2392c30b41d991ae2d4c4f841219ec2076409087310dbe0cfc0d6c1ad1ee50cfe2c380d91ec21cbc37381d907ae104423580af056e2f2c64942b78b5610ec6a685f7137d0766057812111ba068e0cf844d14d5048609085ab053202bc06f8d4d1e523d8439c86490e5e1b9c06f8bcb01b22e3c7078fc100aa0ecc072814d02a6025c7238f170e8a3b92090c5ab0532035c7b087390c921cbc34980af01be35347948d5901b2383c7e0814d02a605540a388d11e2e3cb473982b70f361b0a06bcd9b01be16b439886df015e035c4bb8979024200e452589188243037c06b8979015e25dc1eb8981167e087c6cd85ad0e621b7c41588090242145c209897e8243035c6cd80af12ee2464833896081af366c06f85ad0e6202bc09083d301ae17940cf8f73089a0c7438585191455035e2fb80df015e16ac14c80d701b2383c0aa83df1b9626fc41384ba824302bc7f540d7916a1a644eb40af815e04840e581a3066e10cc06b87950f26260c4d489bb02ca07644d983770cf613fc40940d783460cdc2d580df086602bc19f80d702e618a4232c15d0835035e09081cb01be16b439880af03460cdc34584650336035c6b3851b11263014443433f8a3622220d1c6b9015f0cfc05783370336068c61c8c54897712944388699124d02be0578c97015e0cfc09081cb01be16b4398868b14b222fc30c861d0e1d02be19f81210396037c2d684bb0c7e02bc30c84b908ca184a31fc6190c3918f64758b5313fd184e309895489770cfc09081cb01be16b439d86590e621a7434586190c3a129423d8c650976241a30ed03520c118661988a8087db0acc501433f81be0cfc19b84330c3a0fb430c851b1ee622e43f58bd310e10fb62d5843302e60cdc7b984550532062c7398c3f02ba0fb2314ce731ee60a6230ec0df067e16ac21981730c9a39cc14c819f04fd186628d88b4815f037c2d6872f0c32145c12480af12a5) (ReplayFast.packedGroup 6 0x8361068384852305145c4428782122a0213fc379094909a66d28a0684a70aac568410984fe115419d831d04a6037c26c83eb0ae2158c1348579099a0422134cb6d0b65094e13f803901be29ac62a825504a6146c41b4227844e19ea12dc4910e49095e01c8c5484ab02ec2a68bef0b59094e63687f6844f1a0c05b41d98a4226320cfc2551201066e0358ff082130dec3a4410588b62cba063c0c7033503ce1bd8dd6807300e464480391c4a089a070c46707de0e1c08240c3892a04247514039818600e481740c383b203cc0cf80c3191203820cfc0391c4a316209dc13b15e9042e5818b1281e70a54070c03918b1032619c867a8183053c0a8848480bb1254173403980720172039cffd1b25017602e8f7300ba042c03984890b8e02f61b48f9280e701747b9810b045e017424485c10b42067c143850100961d0403980cd013e0b4413e40738afa012c060840306f615d202ec03902160384540825b0216095c2d38a81045e03842be805d0d9e0ab405e87411d2a0f3c1928353207a384c2de8a2280bb095c540810b004e03842d3822f0afa0f3c02e80730afa03ca02ec3cf00360cd402e837101020322039c3ab045e15f403983af064a09a469f82530d6d09a62be8fd10a02170415d8e5e84af2a0408580e104ae096e814848084af2a040858feb01620c3a079c5bf0b9a03cc7e840c986a603220c8c3650321094e28984c70e59094603982a8849b0ac42e2848481c3038414380ae844f030c14a80e1015e31640ec8226846307342a4422781c2030c14a81f0835b0adc0d6816510b906b615b883083470f3c198901a832f0cfc16f8ce8832b139415140c38186068c0ca81ad032e0f3c77f41ad833e13642b88252832f030c15681ad032a03840cb830704a210e4218817301ca0db458d4197834610dc0618195085216a40d683270b8215f423c82db04a615d40cb84c6835b030c15685cd034606b41e783af20b641ac039801b044d06b606182ad01c2068c7b9873d207e08c477e419581860ab40ca824d034606b42038195818609340708455032a10e40f8419581860ab412b8d3f049a11540d180e105a61734113905b06ce0dbc1d781b9207e3c5c7898ff702e6109473a8d691cba39dc2728194846340fc11842578186093422a80e1086e07c20d1c0c30b8e068c07087df03e106b669f81ac849f05340aa8b88837f0084006413b9436076c48440c9898e3cf2061c0e1018615f405785f705a603240df8a750ac23f344f0813b03921aba119c3ef089d06fe12d80c98192030c2be824f0ada12aa061c0c90186095c0df823304a1095e1948f7284a303840f84233926a2a0210fc3e1121d06fe07082d3019206fc10f80410466119c061830915b214e41d3423384d23f342cb8536843f0c4406141bf81c20b4c064829108ce06fc02086a30186050c0f841bf852203240df8dcd0ac23f320dfc0c901c20a4406180af061641441c38317003a00841b982d303b20f3c1b882330876087c0568257037e0cac29b421f8a460b9429b83ad06b2069c0df824f043e33b412883a501aa11ac1bb42e58a2e2b6a128c9e105a609447888edc852309a43898a8084d303840578c5884b7067c54042518b1a09a42ec85d71a4a29242388c11137908ce0578e52844f06e40e941f1815e40ba064c22708720322085c0e1015d032611380c90216067c064822701c215f405785f71ca232342f283c102ba0cf2085c3d301c215f412b824f03e20a4405685730ada08cc021805d14ea0dc40578c430216096a113c0e105a605cc0648251033e40fc11381c901c240fc169836f1e2e15241c782319fee08c2113cd23044e091c6df42b782be057452942518192093c35981f104a20a42118c2d302e608c2128c05d0ae2075c0e981b904a2159c7e6843a84a30d5c27b853d06e1032621980c88463109473640c981920384118825105ca0dbc1b3836d056e171470942e5885208cc0728173163508c6064819f080e1014118905b06de0ffa118c42907be10dc07082d302e61042064c24f0ae2095c20386ef04ae1014127856d0afa03241b782e48193095c20284070192416c1ff40c984ae101c127823112e60dc40e981b906aa03221e0c5bb0781104605789e11a45096e6bf883913de264453b825b14650ffe1d78a8087db43a456b43e18a362bea1d6c9d1133a26d44b189bc87432be428e8a8a871f171482d836f06da0eba1c0cafd155a2b0c2368ac886ef159c2b99074868f023426540038702000a179c5f905e50d0e25c8f2e867f2f5407688b0867b218c56a8a1b1f3a2a82197cd5f1bf607ac701432b8b460d642628b1685cb14fc0eb42df9a1633d2150c2bf04520a82164d08d122d0ade82784088553118c1d642a7854e138c2728f20854f3afc2708ec8853f008400e80cc85230b9412b42658a2e2712131caef02be21aa12ac51711fd089e127825100923df20f8c2df04ad068e2cb82950589066e5ae833d08c63d548358d92820f11442628eda80b301645cb8387020e0092090c5a12005035e63c8cef0535031e19e867a816b15945ca40af81be02d405789830b661cec32c80c7112a0484409815d05c2083c06b819f03360e84273419b9306204c0ae817303ea3962090c0c70cfa035e05a80af0b5625bc44a80df0b661cc43458299094a3b940f88c16815f)) (q (ReplayFast.packedGroup 6 0xc603283b1072a3dda009c0371ae200cc68980311d86004c72d814b028e3b146f8836306d23afc1bd8ebd081a08ca01bc03d006700c41b78ec2806300cc018905b009500ce01880131cb604ac6d8803300a23afc02a80310026396c0958db100de37c41b68ebd05fe00ec0918e3500c2026c04380371d8e04c4099810d1d7205247628ebb081a257436286c9202e180c2f18f8501fa03fc2ef8b81064612dc115846f087e05f412f855480a30d9c025c031007b004c72d803d205636c201ec0131cb600ce68980e9006500c60188ebd06be35c40098e5b028a38d40a58ec51d7e02740378df1081a025476080311d7a344c0748db1080e012c0a48ebb007a0144044805f185e30c47638085014a04b4097853a814b033414f80a500190276018836d1d7902561cb8114810b3b24153820c80df004c0a38e5a80db027c21e403d80623af41b681d4806335c40188d13073602240098e5b007a1b4c1634033828e37c2018cec7006235c40e48e91073600cc35f8b8105fe11fa019c39b0066022431581f900dd00c66b88eb7073602240098e5b00620f2401ec3b502963b12018c39b0066022436b907108fa01ba009c0131a2600c46f880e71b620d9c1b6803d06de3afc75e8ec305fe0ecc01c809301e238d404e80951ae204441cd83c70a1a01b40428101093a18c41d28eb70c3e164a04ac0311be2039c6d880131a2600f41b68ebd06de3b0c1b38ebf05fe00e404980f11c6a0ecc0288087012a04060098d1306da3af41b78ec306ce3afc17f80931d8e0ecc0e48e9117021afc36c83c8812b018475b809503f63aca078c0a101960344086812507ea35c4036c39b064100c60a680131a2600c471a8db10136043c0aa836f06ce3b0c75f837b012601540a98ebb0e8a3aca018c1550026344c01c809f0d2e3b145c4809f0026344c01c8697015a035421480e5086e10cc763836f004e03c476183810c8e12746a8868b09062542009c15b00ae03b42998db1013e11ec76280310026108438d814d06ca38d437181931d7a3b041b1844106fe3b0a009c05702b611ec76280ed1b6214cc04f808b1d7e04dc71a801302020fd42038b891d7a00bc17f803901961a0c0218d71022201b41908ec107260e22080c039019d004e01c8153021a027c045843d1d7a004c07282591c6a0dec762810d02a63aec045804f02023afc017808b0205004e75d8e3506f6013c20580128207040c11d413780ae056c0a685328063015c0ad847b1d8a03b46d88533013e022c2b98567026e35c4014824704b209d41178ebb087a3af40188ebf06f608140a68e34840b022c08880f71d763b14027823502033acc10281008063027c6178c31029a38d4088806d1d820c442ea8030848f04dc6b8805702b611ec0768db10a66027c0458153029a0f7c38d8e3508163afc1bd8111046b38d475d82331d7a012c20380d1048e00c674880311d6508ce17f9015069504de2b8856700ae056c23d80ed1b6214cc04f808b009e30bc618804302a6053471a813707be1c6c11984290a6908ce1bd840b1d760434009cebf1d661d14186801320a60d2a09bc14d1c6a01840a98ebb00863b1404f8259046a08bc52f80e301960bf408682331d66081414e810113f6110476083111d7e0dec3084101853a018417c829d00c2040409b902520250f1e1cd83c70a1911fe1b38ebe88fb07ac759447b82aa14ca23cc0a30ba911965c98b910b9d06260c483ee85c3195c31b8fa10d6a0b8412141e388ea078a1acc0b30f46057c1ac4461936e0ce4403445f93c20ce44b641a5804600740d24457876a0eec7a8430180721292036c30107321ba4313806c88a315bc2b880aa887b101c5fc4229845224ba213c5ab004e0c9414c442586a6220a20ec2ab0af216e42f78f6e85c307d4170441b9afa02ba209c22105721b02201c16518890ffe05c8beb1e1d0ff636f868b05750fb60598de687d70ad42818f0d1802147c7b586f519e202443b240d78cb2192c32780d687c33f3c21d41818302353a064c0df06721694064423186de08c2064c30f067203242b78331125a2952064c57b019215ac2b983e31c6e01a2064c1b71a4203241b38080819315ec0648574840f0c940c1c3e1040e2afa020c2d30081025604a8b7107262cca035c06b03050f8610383ec878305240a58bc48553369c68480e91bc90946154804304a108de11b8fa4875b113408442cb85160b3416542f38b9a0bca1d5c28b05990e3e7388286870b007c00c81a486f73afc1df8ec4859307bc1644379804e3daa1bbc51915d50d060ab8ed6867717e4353873485970b2c19d416399e60d040b1430b817610f418542cd843a0b342b4872486cb169477b43599f46047a1abc86701762a921a9c8e301761fe219fc68307c90cee10e833b1cd614dc7a1429182960a42064ce5706f9031606280c8867b0f5c2c78816809301240d2433b83c2051c4024339864a02ba19ad073207901c6233807117910cae2fc8f70865315845e84327813e3802192ce71061d0c5e28f889e861f1324540430b81f61c7a184c0390a2e129428f87f71156225411485871f4d0b9e28b88aa85bf11ac158812085b71cc439d868b0d3a196406b42bb8176090c26883fc856f253442c87a313710ab628f851d10e508ce22e823284cf173413342a38072351a14ac0390d8d) (ReplayFast.packedGroup 6 0x2ee01c8129048e10bc05d84350ef504a6020826c824f1de45d18798824719e43d2404180821dc41038041812e05bc02041138172104a020c04102260a3c030806500be32146c1829f1c890106089828900c2019402f804105a6048c09387a90f120ae40a741278512044c09182d300820184032805f031e1e5c1598e491b16049c09485f1060a099a0c7c2890226048c169804100c2019402f82b5029f392414f8d8a8247018403287990f6e1ec43c582bf21561a8432786410e9a111c7df8c130f5e11ac48187ac82270184091846b022632240a787990f1642ac86f8b26829f00e46448113024611ac0308063029e1ddc0d58774829f048c23581131912053c0c780fd0f120594462418f80c2018c77a81e70b1216340c5818f04922cec3c8414f80c2018c0da876082270a2409181510fae32243d487b7205a15dc030805f05a61e5c1598d650be2044c0b28e2e82470a240308063029e048c3b687630ec219e434e86b11b55048e091825f8a361e92091c2910512048c0a7806100c60a9434e86b10a3636ac3da414f8ee6146c3f141238532053c09182a704be0a32153c2b9057e1e62146c78b056a1e2212fc05f00c60a320a7c28902461ea43db805f00c6053c6bb82b3051a1e5a091c12304be0a7e09481270d450a761cf8076853301840318e3f0be215dc42f902d00c2018c1c68e3d053212740898e2c85331db4148c51b0fa50a262bb806100c616e401c8595051209d41488bc510be38fc1688269029238b4006838d0e060e4471e83e3093a01bc080878f19061f1a148c275051216542bb806100c60a442dc8039092a0a4e71b8da507210a461478e3884eb054413a428d851e35d2144c06100ca018c71d8d790bd216e42bb81270252173a13ac14f1789099e3ee85170fc5097e816814d00c62e9c338815118b505be04b803902dd06d63af81ab8b1a3bd20b7c5f3086a10bc0b781ab0ef505be0b780011d161e0a0b7c0b905221d84000816e83571eac3dd879d17461a7c3318d5918ee1e320b7c0b90a3e0a443d04097812e10e40b740bb8356195c7d086e1036a02ec5dc41b590561df20d5c06100be1aa20b7c09702de00043ec409784ea097c04b87cb00c2019401c878504ce1f0c0d5815f0eb619bc3f284470dee193c0da41ab84be09d404b87cb00721e1413387c3007209d412f80970f961e140d587e50cde1d6c1f687a68357018403285d2812f00e41448097051a0a4c21b843103550a4e37b864f174610dc3ce428d886e1dea04bc26700ca10c4146877d012e1dd2144c77f05121f1421587bd01721e7c148c4af17450a263bf8289086e1ef2144c72b0f3d06ae030806503563d643dd427584be1f543e484310f8e0f6c03080650072112408086f70c9e2e8c07e4267817211da12fc24704be00e4030805f04ce040407e875317461a8431b8293086e01ba133c26704db1d3c28d875884cf0a3402f82670a3612941ac879484cf0a3402f875d06b21d7a12fc2ab0bea15dc56842478ee2081e28d87e0836b2e8c3d3416f8a2e1f82024c21d0706097c123821d0bf2075c0ea8fab036a0bcc32d85b70a9213cc27786d504da39ac0f0814b028e05140b782ab0b960b0410e80490876099c1b4840b169a034c5ee897508c233846e18dbb1b820d1c6e24049828e05bc144829107c201241038b0e84db0b0410e815302921aec1d18b1b05561a0c133840108f1097e10e85f90a8639e433b82cd0a6d091e42b8c891cf219da0f2c1e50ea106ee0dd8100847b26140b289bc8217042c154403d85a600f211ac23d020108ce2f0902683bf12440ef8fca845f12fc18d420d84da0bea102c46103f72e0c5c285ce8067378c019857483f3029c5ec41cf8292287a0ddc29b01f902660dd809903f2146c0e741f991d223d20ddc8f30a363e2204cc47308e2278c04c417d864a22420adc5070c4504de01c82988267009c2d74131804e16ca04ec5f112ea0274412412f8e523ed2019c0a70065038601180e080b3116c02c40fb81760f6407d8445200e3a1a096c0b31a5504560138f868223149458f410f89720cf2081c76f01f904062c5887a81fb229428d8a12816b02d41e98f98811302241e340b5890e05140a480b5081d03be50080d912e1025e3328dd8812b02cc42e400181de00041e985f70659020e04183bb07863d1a041cf45077a3d2a03ccc7716fd00ce13580e4805300e4157400181fa17dc07783d3085a10e44c58bb30866025426480392046033c03c8101000200cc02f8cbb038e07340e08299097e12f44e983ad06b6248c05880970206020c01490471f72186c6e98ddb1b5e13a46db410399ce336c1648cde806737246e38dcb1b4619d406f8032820300e417640fd81de3e5c5d99023091e14dc59d8439037607240e3815702aa0d0420840f19d0a0b5c79b404b815e012a04ac3d10bee0ccc5fb842d012a1132077c4a90bee12b42a480ef038e07241608305043a00e40b682ae81df12b42fb8541167614dc24781490d362e52066c46b0df5032e07b8678814b05844ef85b305623f5439c40438086028409280ca813b0d7c55840958a9207247ca8e13062a1232043c56f09aa1022042c2b506f101be46d851b153901460a681551bc6113a025c21f13c2235478b403d93c239b201dc15108a2009201bc0ef093100ce36c86610a15)))) (q (q (q (ReplayFast.packedGroup 6 0x362b983110019002e1df83b508d603c40548f1f1e72002c0818153026602ea081c46b084610c40818137119214da081c26f0265002e0818cb9001600240a683190c1a37aa005c4190012002c05382a2820732e4004814d0632040c768827109e600ca081c1a71a4202ee1ef81471ba203b474140a981e20eec1da807d08420d7c0548f231e360c440c9802f038a137c08d801281530d7c210800907760ed403e807f022e137c27884ed09ea02a46618f411daa00cc0178259079502a61da83bb0012045c1aa84f509be10840a6835f00fa01fc2358f8d1886003422d8b8900a202a40a38103022a3a3c05d8d3d01da377208ac25909be06bc339862f0229040e76c8ecd1cc2009c0768db51a7a3a5c267815b020503c600483bb077e0ed41e1846b0239003e00483bb077e0ed41e1846b001e03c4715811d9e563d4c7a4811708420c440a6800d0aca15bc6f1827109f103c6007811d05aa0efc1e1807d00fe051c1b183691e423a1479f802f00b6186c80c815301e23c1c0b780ed1ba905be0e08ed302ba09645aa81c71d5505760ae83de823b003c1df83c306c6387a04bc1c71c09003e1df846b012e003c08e816f06c637fa0b7c16f02f30d8c352416f86c6049e6fb81eb03d2356c0a18de8823b003c04b83bb077e049c08e83631df504760a3815306c604747374143808a0a72093c00f012e0eec1df846b028e049c1b181431cca3a0473481eb13a60e7c6b5414386c6050c0a7c14d0631050e78181530239049e0a7836300120b540a98147077e11ac5fd81270012050c0a38bfb001237ac135815d886204da0a7c00905aa054c1dd83bf029e0d8c08e8c6b02ba10646f581f9054618320aec0090287050c1388d20823b0b5c08e8f32829f0d8c0a983bb077e053c78182d71e65053e00482d502a60efc235811d18d6049e0938deb029e050e0a185b5026d053e2358133824214da093c15304d604dc5e28536823b0b5c08e838d1b1104760f58ee6801f025c1dd83bf076a047409381330012003c08b8f22824f01f403f812702673c140a98f3505ae051c741412789be0b540048057084213d427884ed06be049c017805b0c36188c80c8609026607540a1c2c3006504ce12c81af1db2009c28441279e02054c798814705ae39fa08ec2d51c06382c7108e1b024e137c27a8df5023a406430d807502530d7c70b41279c522edc701800906be064c70b8431083e105c03a81370c46009c304850b0992133c6f68295008a0cba04bc2d507760efc1da807d00fe14f404b8e0b1c42386c093835f0382385c2188df5005e04dc094805b04b21c52094c17b1bf5049e188835f038a064c70b8df509be00bc091c05b0c36406408ecb491bf5025e29e83bb077e0ed403e80971e3e3c8c210831103260d7c0e284df1e36004c017811b80b6186c80c8b491dc5025e29e800907760ed403e81c1038e025c210835f0176045c0818f9b0229045e210819306b6330c010835d0e35045626f80df0a11040e02d8349005e3a9205dc14d00120ed403e846b08ae333476c8eb103260c6426f84f10066096413b40978a7a0efc1da8f390a7a3aa402b8ef103de363c1a6837080cb201c013846080c70404757823480c3040c080405f849602b40c58c5901be30dc62a40418082145c02f87310175017e01c869d022d0106020805f05aa02bc032806100c6025c3f181150e621a7409140658082037c03287190e6616ca032c11b029e010406f806500c6312477c411b8082017c16a80af012e046c124811d0a96154409987310d3a2fdc02f80630fba3b843d0411d8082017c16a80af012e046c124806500c61454291811d0fba049c3988114824f017c03080630d3a19e43d0411d8082017c16a841a823701940318bcf0a361dca04bc04100be0b54057803901761cc434e87170cb6092408b80970a4605e204bc06500c604a202fc0410236017c06f8097023a30343c84097864a025a08ec04102360454013805f012e049c3ee405f8082037c04b8fe702ba017c031811d161635ea08ec11d00ca018c0a183911df10576020806500be037c0848455073a011c6cb411d823a00e404b828b0091047604b811d0bf215e4129806500be018c7f3815d1af60dac77c415d81be010208ec041012e0c9408d811c824f31844c98248823b3d843c8411b812e046c398869d0072049c08e414f8a321ee2093c69d0a2e045a08ecbad0f05046e09380390e621a7408e85790e2e0194031800102362e6c6308523022e0924094c4b90a29046e398869d174604042fc86f10caa0184032805f0f0e111c3bf825302361d42093c25f0ec1047634e868b00c2018c01c811d17460a143ba411d8072010403280630eee1e24632818b08aa3f9c06f8109073a3be208bc4a517461e9204bc0bb012e1cc205dc04101be16ca04bc69d0072049a020c041012e00e43bc8129048e02ec32b8fa10f4632243c540bb8082025c01c877900be04a405980610239010602080bb00721d7205dc0410252091c030805f02ba02cc08b86571f421e8c644875e808302ec01c8129048e01040ae814f020207942f886450c6e1c1c35a8ff8829f04a40ae80bb048e018402f80b3022e195c31b8fa10d6a1e8c121814f03ea35ca0a7cc890f1d02ee05d8129048e018402f815d0166147c08b86571f421e8c64480010f21) (ReplayFast.packedGroup 6 0x16e47ca857503020fc200cc039008e11ac2f885ab0002027400c84dd1fde00a424a8151028614b40788cbb1246053c0ce8cb1015a04bc1d2827f12610066023815502a233cc2f88001086e10c429689230932312400c802107de3b2c067803b1f063822023c079013a013410e80390be2000421b852d017a13742ca8b671892050c0a78cb104ea248c05b8047033a02b405540bd991203e40264079809a02742f88bc500f2071c05e845480f317c416285631f2a0da462e8bc5013a14da026c5f10a920dbc02685f1178101362f88c5f00f216d414b8543030a11547ca856f097e1abc585804d1d1214dc2f884370d5e150c0c38001007216ac09c814301e202b40a78cb1015704bc1f384a4809b17c421b854318be33cc03c81851f2a15c42b780391fea36cc22a85b5019e063c824804d04ea02aa0c7c5f118be3fca0c3c3c10a6d01e62f881d500f2075a0c2c5f106d21522094c0df182e090c26b8519025105ee292808482f31684168852b090904462c48110814b168401380a482df23b428d8ac082bb04ec057414f94d600e40ae814f0201057662480b7044205740c58455063a37ca0aec2210ba2136c024415b892e3354667414f8b2a17c40a783ff0a5a29aa0a7c0390a5a31520a1c05900520004296813b007231542ca85eb0bda260c4dd83ff1335016609d80af043e016444b851b1399016601c813b015e33cc2f585b90af2053c0a1831d08aa3e546d9818b0966056c0ae8c650d1205bc65b83d918b2016447d416f863a11540c58c650d123e542598db3029e33cc28d8039027602bc2f585b90af232dc29083d9150e2b6c02cc059055e3eca0aec0391941056e0a78143063a3e542598455031600e409d80af194216441108c650d12056c28d8cb707ae23c20adcac507ae179a0a7c029027602bc67641438b2204ec057814f0442050c087851b14c62b1451283d702b63e42087c8f1021e244a0a1c14f044233142c8813b015e050c13d815d12260d0c47d415d827602bc0a78221198a050c13d85910a36298c5128adb07b20fdc0adc7270dba1b9435890870c963d6c6324143805204ec0578142829f00e409d80af1941050e1ab851b06a504ee2f58c770002327c014843a816f0864491402980da017c01f85eb1f9e16e42bc8923005203042e78405033901b62ca805f0b4202bc2b18f8118b1017e19b866f00be116433d83e3044a2ff439a80b680bf0b3c3378bff00be0944063405f827617ac0008a1f0b6e19bc7f3853d00da078422a8f95086e017c043413b8ac63e52099c1090316037c7d48f4e8253279412a8818808301041f5412780820b62091c04116e1005e0208016823b010415e411b808218e208bc04120ad045602086908207010482040e5838e3f3205dc51b13650126015804901762b7c2ca897b0b2a10e421b85eb0072039428b8a4512922b2c1ff8a9481cb00e407284a4817702ec078c0f10ac616543558c5881e3332c023c0390a5a011c62a40e5959a291c1ff8a96808f10dc2968a69000210c42f5800d01ca3c3c02380fc81cb28ec39589d881770b3c2f580bb01bb087406e40bb9a8239c405d843718b102ee05d897b1a9a3f9a05dc0390ac616842ca84d91f9e252c42a89b5155e062c54c8221048102a61b48f9480db1cd416785ef0b9a11a417b8fcf0ac6287a024c06d0072012420a89368093012450480a903160424539851915a502a611180df17c501b603680a2814f3a2c4a440a39c9e025e47b80838a362b4a036c73508ce1aac1e78c0911010126505851913cd011e2f4859507fe1cac554402b91fa146c56e400f80720a5c024400d81722faa005c00b03de07cc623400b982a07ac60c4009801e002c015800d0a7a0022019c5c30b960bdc1614009877e11ac1dd804706c601b4004856504e6108c0a681bf01c900261df846b0776011c1b1806d071a020c0048097029a09c418c8033083237ac05382a30309025e1b1809709fa14e40c38536812f11ac1df83bb029e011a041cb6318a207ac635406d9df63b7c59b81e902863a82023c04706c63c72023c363008e027c6e7814701da3a02023c3631e06054c799804700da00241b18f03196a10642118eef03d607a46c68ea7008a3f1a03ece01019d011e004836300fa10642118eef003a32d40f581e91b1a3a9c023822f052901f60a98f3300db05340728e4d04b209c476782f11ddd0036015800b077e11ac03e800d077e0f0c1b18f0700da37540a380ed1d0901b65308d9103d63bca006c3c3077e002c015846b00fa00347908f4d043a051c74280ed1baa29846c88039038e01b47558f3f1a8a009c0ae407d86c6020a015c00b07760f0c0158e271c220e346b08dfd203e07ac04b8dee8057002c015846b02f100ae00583bf001a049c29e8dfe801b0d8c005c00907760efc1da83c300fa11ac0058e0b1c4238ac70d800d1b3a00ac05d802f025100ae1888bb703260d7c20f8417085210c401580a31e7a17541228ded1bf2357c0f78dfa8057385c7148bb7063237ec06f80a10baa37b422a84cf027500361da83c31c560efc70d83bb1c422edc004807d08d600ac00680ed1bca02a405dc4df09ea048c6fa40a98622064c1af8f3d13a60c64604845b015211341db83a88153312c00d8a43075d003605683b5077e386c1dd8e2100ae11ac00681450215)) (q (ReplayFast.packedGroup 6 0x47404881471621007e0088d9e80271984342821b05aa04da005c01100162d6c5a881e916ad004600f85c90af2170c2bb857b0afa030400981c1038e073403e8011019e01945bc8b7d16ea2c14016808b01d6016c055861b02a610ec80c8b870412085c0aa8b8b06c612c2008c0c10026073400f85c90b8615dc2bd857d021a00445888031029a2c2483280a1024a10ec21e8b010d02126c1e98b2d06e22ce4258808908960ec459a4031802607340e080111632014c0608b11038e2c5403e801f0b9215e42ad85570abe172c2e185770af615f42ae88e7027e34ec0568c21013e2c2421d849b01520f4c59c84b108d602c427e835f02ae2cb41418b29099e18b412e8209133226c401883a4816315e42bb857d06b62cc4272821f02de009c21380d9138102a60498b39079a01da008c0c10026071c0e0801f0aee15ec0548be117ca02c404f8b990876004404783d31805004601681770aee0d2430d901900222fd4171813704b21ab45f440b18b92172c5ba813d01d205345cc40a9818217242e580eb01da02a409e814d16dd02a6060801301d6022c0e381c1003e15dc2bd809f173a10ec0168349093618843028ba1011604342bb816905aa04dc12c86ad1749027e2e485cb0af615f40a6832680fb17242e585c30af615f46058b41016a03b45df8465029a01f2009c0c100262c945f885c90b96170c2bd857d015203b40a681fb00fb027c03e4013991e007c2ad8557038607240098c1d06ce320427284fd0b9215e42e58577043e05bc01380b109460db45d58c7f01b2133c4e040c18186007c2e485570abe170c2ae81490296051c0a281cf04fa322c22780b102da0302061c1c10aee0bac09b85570abe051c0a48282818315e42bb80b6817b15e42bb845f18f502de1c08339030502a60548baa816b03ac0e68b40816317242bc85cb0b8615dc2bd857d019e081200fc21d0af215dc0f88c4f003d02ae2bc85770af615f45df806516dd02a659280eb17e102760bb87150691007e04e801f0392073460e8013191e0d9c1b78c810c02321a04ec01f0aae157c2bb821d013a087c054818b03a60b0c0558b4101c62efc14180eb0292302a055c21d003e15dc04e821f0152062c0e982c301562c642ab855f01c60a0c5d0814901d62f92055c21d003e15dc04e821f0152062c0e982c301c615dc04e821f09c6007c10e80a90316074c1618c9f0b8602c40558b448163007c2af8557043a15dc04e821f0152062c0e982c3050602c45e1853d02ae2edc5dd8149207206c45cc40b1803e157c2ab821d0aee027410f80a90316074c161828301d602c40a48c0e8163007c10e8577013a087c054818b03a60b0c64f85c3015714f47c940a98aae157c05480ab0586071c58a80e3173a0a0c075814917c102ae2e485790b96170c2bd857d03a62c94009838509ca1b6c640903303f5027604e80df0153309c0e38c8e813b087400f818b03a60b0c0138c4104b2102c04e853d19a6082c5aa86730d9a0d8c1a78cbe813b05dc5a0857b00da15e47118ccd0a46023c1a4861b0c4a406430f81a9171a01fc7b58c6f0791007e0e081c30b9215e42e585c30aee15ec2be8b25013a06e400d801f01a207ec23090310b92172c3b3409d8382070c59280e30abe17fc5d580eb02922fc204ad011108501062c081310e5e3d94398868b004e305c40e8c01010a01040c681e280db01b4030407997e62372036c06d0b56327c21d406d8162018202fc5950b420184817800100bd005e30f801680bf017c2d08061804202ba02fc59519da018403c805f08b616542ce821f00da030c0b1405f80be025403085650b2a167c04e8ac507ae17f431d83f900ba0d5a04ec05f012a16542cf857f0ac6146c11088f120c60c747ca902e812b017c2ca859d043e16842cf857f0ac626744d589cd07ae12e44b88223102e0c747ca826480f3165462c406180be16542ce821f0b42167c2bf856319b2018403c8a911356088404a881709722b1204aca71063a0c7c7ca8abc80f301842ca85a100f236544c840798b2a33b42e8804900f2017c2368a7880f301842ca837714fd01b625a84b915e901860308595205d01862b186aa80bf165401c893f0b3e251c2d089250b3a087c2bf856300be255c7ca84a5063a12e4114906280bf00e42ca8bb4808f16e40cd81b8807702540804021804217bc10e86ae8043008402f8047004204240d08199007617bc06080391fce033c079819d0151011e167802102120aac2f7816b05e900ee023857f01be167c2d687310d16008403685a10b3a158c01c803b0d5604240c58128808f15fc06f85ad0e62008420e806d0b4216742cf8039026600ea010c5ef00420b3c06e4021875600e401080ab0a52037c2e88049064a05c4030838f0072062c214804680c30c942d584610b5a1cc434586df187a0272023c0df0b5a0184398868b0de2011c4018079125502ae29480df00421744024803907560c940b88e71050e062c21983250b5611842d687310d161b7c121809d8e9624ea03ccfdd1285013601c85b90525008624a8020808f305c61f896a8043008422e82ab0bde0ca446440218e4a008401c83dd12a900ee0e584a50c66146c25c886d10de21dc307887480430eb402f80b50b5610ec12d849107d2008419d859f0a1e274c0ef83630fe100862cf85790072) (ReplayFast.packedGroup 6 0xcc423180b70b621cc434586f1005900be01c801d085210cc019802b002201a41b9802f0c0e1202017c03d005e1c1413180370075010e19c800b050225ac5a38920806710cc019403d81fa26f455b82a115dd00ce0158429007a126400e803f016e39c41698032807b30e400e8061205d00ce09b845f1e2900b615b8c57078a0e9c1b984431eae154c4a18fa7109500ae0158607066219ec01680328077208c07e403782be360440a402d88660cc433d801d08c610a402881a318a604ac057813713c20b4c01e8e07047a03bc06c8edd158a076c478402b80120cc433d8433003a118c21483e30b7600e401685a90056012406280bf034600dc0218b8902b2055c1c38537004a3fc473883711752012a016c02d034500de1f183310cf6118c1cf84530072010a017c947109e0fb4500402b87c6064c01b8360803b00ac0138463066201a4017804f006600ac09887310d16009c2318331007210cc034802f009e007401d402f8b7a32441188080803b002419883cf187200ac2148463059600e40388069034604c439c8649009e02b405f8043026a1004597802f049e03845c4837d004a055c08381b30a6e0072017cf8d0bca0594017404f801219ec20485650ae638da01dc0ad037500be07a805706e100ae1658039005600bc21984370852013c1c0849900220cc423181ad02e6014c2048da907aa00ec576837300d1014e01c802b009e0cc419f846300e5013e0158049866219ec019cffd034500be004802b08c600e416582af165d00b6198867b0072010c24a8b88805710dc01f902e803b0cd45d482608027006c00e84c68023004400c80a28023332c008802b00da00a404b8011199600ac03680290a3e00b2008c013199602bc008851b1146004c45b8ccb004e3c34098873b0cb24394048876b010a080400885270205004666581310e7619643978f650e6e18d4398869d0d16009c12c8581002600440868a47141623e48728085103a084410983c3007200bc25281e9182d00c660b8223003d00be15a8ee1054a1544116822b01fe1944812860b022a046c297805509d500b647c851711ed004e009832511ee004c19280828027332c010802b01be004c807818b0676008e7568f4e803f1cec32c87310d3a3c9487290371dc100460088433005a007c0088023005a004401c8001129100b6017801f009200e418481310e76196401687ff127a24a2016c01f0a3e00445f9843311b1007e00f84390021007e00f8ade804700045f98a94803f0004008c039005a0064053802d1912007c01685f100320044727859510a62b2c4d88fdf0f45004600f802d00560044428880d04420ae420985fb004610ac4234011805600cc016804f135e00444d0842b132e0ff43588030802302cc008404f80562f7c00f4033803e00b400c885317be26c2018c02b003e26bc4068d9912cd007e00f802d0032393c522402d805a00be00f8a470a3622da016c01f007200b40808851159e02bc0988031005e00aa018c01f02ba28a2017c2db01f900b60168a0b0a36228a016c039005a1ffc4a58161003e02bc06f8f0d005617ac052402d844600b40c58c170d1e1a2c32186b1005e21540b08d990d1a00ac15882b3136a4014090402f982e192c39d801f026202ba016cccb050e1134016802f10a6147c3f9402f82621cec32c87390c860b6c7e28fbb05be00aa016c01f00160c244d8401f8596007a006c00d0dfd008e05980b91079007e00f801300460084184802b1362214c2c08fd88047007c0078ad5001e0b9200fc01f001e332a00fc0210026037c04a80bb111d004e01c858b10f100465e986f30dfe1a2c14d896680170964057400980120dbc00f40098016055c004400b805a156c2ab800b09fa00442bb80231652318c64c8c33011a07f40ea8ca709ca087c013833900261412011c0530012124c0088bb30b86157c2e5800b0012008c0a58b5f05ee00c2011d03b00a5002e004815100162c340118011164200242ab855f0b96170c0ab815502962ca458882f7006209f40de802f1629008e008800b1642002432d802305a22c940de814b02a22ca458a8b11161a00be10a8b1c804715ec036801100162c8400f83cf0aee06e400d802302fe050458e838b162a2cb459a807703d22c041cc88d2801715ec00f83cf0af215dc2be802f006601b4027865b0372087c00d817f00ee002c44b88e311a624244418221063e043a027c033005a155c2e1855d02b500ce01780090022172c2e1815702960bdc01980bc806315e42bb845e805f007c00480110b96170c0db802f02960834004814b02aa00442e185430a460f3c1e983c508d600c40138bbf01d6302a018c5770af200c424f86fd1eca17741d040318af215dc572402f993e00c2016c363003d0026016801f002215dc2bd836306d200246398caf00ea188c343802f16ee3532017c01118e6054c651866d028e301a004c01106d20d8c2bb857b1a9a102c5bb80d502a600246338c6b005e0bfc1df834b0d9a189402d808b028e2fb2004c009077e013c64a823b16e601d2027c3bf011a07fc0934009811a013c6568c9900ea07fc847865f0012045a029c01f006315dc2bd8d4c805b007c2bb857b1a9a00b400f836316ed00b659e80111642007c2bb857b1a9a102c2108b3100aa0efc1b48b2d0476054c3668b2903fe))) (q (q (ReplayFast.packedGroup 6 0x1201ac393006a3a4c767903907621b4a01ac393006a01fc1d8803b1d4d00d609183c904061b6474c908f2071005e63a8016802700442ca9049005a196c1ad8c750052009402385b90072006401b81d1175e14f42468275004e00241e08013098e0d140ba8393007e005e0208043002e341468d8d150126080c0914017802e34d468e8d071a2e1394049867e802f0c0c0228cff19ee343466e8093013600d400b83c8808b01142728196808b222c365905320021b6403d83508087347c68c8d3119f633946888d391a5e0c0c04d8035032901060208d31077234ba020c3b3076234b201fc01100320094014802d0b7200e432d8595006e011c0e88baf0a7a009c13a835b091a004c1a2839300120f048248007000a01fc08583b307623a9c767803b9c3219a404e825d04663cca003c08f0215001601d800507921b6436b908f0cc21b4402d8007032e000c28b806c800b3ac474e8e971d52080c002403b8692189430f83c9021500de01d81a5070a08e4263804c806700442ca85eb04620b12016c431002100a621b8010804f165421880190cb600e42dc8043087a308424640258022009400c8a80804b012422d80110b2a00e42dc8f3b079e1374072802d055e070402e80710311004600080390022008e28d80368023008c2f5851b004200c4029804b0052107402f88c900c2017c01c807500d62f9c07d80410922004200fc439004d000600f8069004a019c02b8001004e018c0b080310072129402780ad018e008200fc001007e0082000c01f004a019c019807700220084018845b00aa0ad40008bf706661aac22683cf00e60ebc260818b008a16240798d5d08d6176c3a3868b182e0c02000c055004200040318065004a019c00f803300d23664358868b1f5e0c0203bc30100ca2c1c02a400b8016329203ac00b084901ce005821e80db002c285406b80161fe2034c00b10cd019e0058a6280cb002c552406380162baa030c00b11c5016600588c080af002c489405580162892029c00b1159012e00588968083002c47840378016220a019c00b15fd0096005902f001600942fc86a718b100c60058c58804b002c5128039001612940128867044602cc11f868f0c8618dc0008aeb02be0fb408f801118b2019c22c83751ed100960058867044602cc11f868f0c8618ec31b801f15fe2a945258ac500022bac185812d1fc6004407b80cd18b1007e0058a25001600e42528223003e009c575802514c6219c05983ed047e004434786370c8634ac07b803120be1c92018c00b004e2bac00f8867007212942dc89cd17a62b142cf84910e461bec025838a804f0004010402580160084012800115d500960058a250072129400f886702c20094552835700be3ebc73e81190e7e1a2c00880f7158a1ac45cb8491049a0b72012c0290041007e00f80238042196c02c4021801640ba00fc00b18b2002c20e902e8017009400f800b050d007e010818b003e0094018815d004e00cc01b80411f2a021c5a5802304ad010619b8024806f00cc01881310e621a2c0c580ad0486095a019c00b004900c600f80ae804300940058a80803f0b2c0128433003e10a4012401f804226b4012801f01be16b4398868b075a062c19b800b007200fc7f3822700c60f14544809919c5007e00f8025001600c40ec817c8063007c012800b13d20094010800b032208742fc82bf07f500960198031075a062c61f80248063037c01b803117e60092018c06d006232cc472403182620094020851b059632c401889f6808329ac01988e1059632c45fb889f02f6237a01bc06d006e226428d89ce806f009401983ad03163ab40578e711e9d00c6398868b006100ce03c802580722554019806d007200dc098873b0cb200041658025020100de057803906763152019c033000200e44aa40338072390c0198039094a146c4374033807201b464e80391936160401c8101003e0ad473385b119823dec7b68a210e621cec23584750022059c34e865908ba3574872820112461e044a1810301a607b4065402b86561aaa012c4a50a3632ac43788711b32221200fc3250072009400f851d0016014a00fc025061204c439886df0d1600cc28f85170082007c3f482bb10dd007e01283090066147c098873100da145c020868b003e1fec7d78884803f009418480330a3e04c428b80410e76196400f88711b321f9a00fc025061204c4398868b0a3e088c60b83fd003e1faa012c4c900aa1a2c19c8131004a147c01c8d270a2e255448a80311155009628f82e709920ce4187806d019216842f580390b7204c439780550d1609e44aa8583096a0a6c7e180ad07aa0f94616803714be0094015817880ab1cc409883388067132418481310e76014401c82af00aa00cc4aa85170a3e13242f28c8d122a035c455405580721474029c309050e062c09887310d16147c2cc82ac80a3147c264819e808332c403688750ed223940208316809f07dc1708bda809b0fcc00e400980120132023c009008d012e00482688093002408240438012036a01ec009062500ee004806a806f002411b4033801230a2017c009105100b600482e8805700247f8401d801215d2005c437003a00bc005833b015d002e01c801d005e0ce4019842900560084021800b05de2482015c01d085210cc0178339050200cc01580390022) (ReplayFast.packedGroup 4 0x34004402182ca11cc2508b690dfa083c7b28fe10041002e005806e801f003c8104021801e150a00ec00b151d006e0058aa68033002c46e40178006000455f40118016000c0038005138e00444cc8001134a100c00f89b8802b00144aa400d82ca0034250401393722f9c559400980121792000c43100010046004897e801f17c4000400b886e0002004c00f0001001e6448000800b0064000c03100421cd40158007000a0024000800300150016002805880130014029400186662fdc000845500e6062c08840078072008c00040058a360002001c0031912008409d8003806600442ca85b90072196c00c8025005200b401b804703a241241e08baf001214f4013827500260d6c246800718ea0c1c1c980050082010c00b8003012633fc0bb8cfc8007005409183c90dae1b4400181dd19d634040738cde800b004400c8025005200b42dc80390cb6165401b804703a22ebc29e802700260d6c2468007060e0f048248004802700442ca80390b7200f40178370800f004401680250b2a00a432d80470b7200e400c803703a22ebc13a853d004e00241e0904906b612341f98013003a08e400d8175068a0e4c00b8005800e042c1c980110b2a412463a802d004a00a432d80470b7200e400c803703a22ebc13a853d004e00241e080350766)) (q (ReplayFast.packedGroup 2 0xe0018011001e002c00389ce802300240018001158d003e01c80150006002c641801a8017145c004c039000a000c00f80150012002c5738019002e292c0b2800e801700140048015001602e400981130021004e0028015003e0004003801280170014004801f0002002c010801c801b00142398039002a) (ReplayFast.packedGroup 0 0x50032001c00180090002003428f851711dd001e004801f00a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29459 : (runProg 6 (evenMask 217) (s29459,get4 s29459 0) p29459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h86 h93 h100 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u85 := (R (R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93) u117 117)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29459 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4945,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),(R Z5557 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2166 108),Z6328,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5204 u86 86) u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1392,(R Z5739 u117 117),Z1392,Z1392⟩,⟨(R Z2425 u15 15),(R Z6542 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3545,Z7468,Z3545,Z3545⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z5294 u86 86) u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6781 u85 85),Z2665,Z2665⟩,⟨Z3760,Z7707,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),Z5438,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6128,Z1894,Z1894⟩,⟨(R u57 Z3019 57),(R Z6994 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4289⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4975 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R Z5579 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2224 108),Z6368,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5226 u86 86) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5777,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6584,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3595,(R Z7524 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z679,Z5321,Z679,Z679⟩,⟨(R Z1734 u36 36),Z5986,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6833,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3825,(R Z7753 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u84 Z906 84),Z5473,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R u121 Z3057 121),Z7062,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5017 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5624,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,(R Z6442 u116 116),Z2310,Z2310⟩,⟨Z3425,(R (R Z7341 u85 85) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z476,(R Z5245 u86 86),Z476,Z476⟩,⟨Z1571,(R Z5807 u117 117),Z1571,Z1571⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R Z7591 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z703,Z5381,Z703,Z703⟩,⟨Z1757,(R Z6022 u116 116),Z1757,Z1757⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6887,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z3875,Z7803,Z3875,Z3875⟩⟩,⟨⟨(R u84 Z1001 84),Z5494,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z6228 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),(R Z7129 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4563⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1361,Z5646,Z1361,Z1361⟩,⟨(R u126 Z2390 126),(R Z6496 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3486,Z7418,Z3486,Z3486⟩⟩,⟨⟨Z535,(R (R Z5273 u86 86) u117 117),Z535,Z535⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5838,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z6738 u28 28),Z2619,Z2619⟩,⟨Z3710,(R (R Z7646 u28 28) u85 85),Z3710,Z3710⟩⟩,⟨⟨Z774,(R Z5418 u93 93),Z774,Z774⟩,⟨(R u100 Z1848 100),Z6072,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2954 121),Z6916,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4199 u86 86) u93 93)⟩,⟨⟨Z1044,(R Z5519 u93 93),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z6294,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3257,(R Z7192 u28 28),Z3257,Z3257⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4953,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1146 7),(R Z5561 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6340,Z2187,Z2187⟩,⟨Z3324,(R Z7251 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z338 7),(R Z5209 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1424,(R Z5749 u117 117),Z1424,Z1424⟩,⟨(R u79 Z2431 79),(R Z6552 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3563,Z7476,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z638 79),(R Z5301 u86 86),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1689 65),Z5962,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6788,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3776,Z7718,Z3776,Z3776⟩⟩,⟨⟨(R Z859 u85 85),Z5455,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6136,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3029 57),Z7002,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1248 57),(R Z5586 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6400,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3373,(R Z7285 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5230 u86 86) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1539 126),Z5789,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2493 108),(R Z6596 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3610,Z7547,Z3610,Z3610⟩⟩,⟨⟨Z687,(R Z5332 u93 93),Z687,Z687⟩,⟨(R u100 Z1741 100),Z5994,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2840,Z6850,Z2840,Z2840⟩,⟨Z3840,(R (R Z7761 u28 28) u116 116),Z3840,Z3840⟩⟩,⟨⟨(R Z938 u20 20),(R Z5477 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1973 u118 118),Z6192,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3069,Z7079,Z3069,Z3069⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5022,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1326,Z5630,Z1326,Z1326⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6452 u85 85),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3437,Z7364,Z3437,Z3437⟩⟩,⟨⟨Z486,(R Z5260 u86 86),Z486,Z486⟩,⟨(R Z1579 u15 15),Z5816,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2560,Z6672,Z2560,Z2560⟩,⟨Z3647,(R Z7596 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5391,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1777,Z6032,Z1777,Z1777⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z6891 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z3883,Z7826,Z3883,Z3883⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5499 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6240,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3205 126),(R Z7134 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4623⟩⟩,⟨⟨⟨Z267,(R Z5053 u117 117),Z267,Z267⟩,⟨Z1367,Z5709,Z1367,Z1367⟩,⟨Z2396,Z6504,Z2396,Z2396⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z548 12),(R Z5278 u86 86),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1643,Z5846,Z1643,Z1643⟩,⟨Z2632,(R Z6746 u116 116),Z2632,Z2632⟩,⟨Z3719,(R Z7654 u85 85),Z3719,Z3719⟩⟩,⟨⟨(R Z782 u15 15),(R Z5424 u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6084,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u121 Z2958 121),Z6937,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4213 u86 86)⟩,⟨⟨Z1077,(R Z5536 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R Z6302 u85 85),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3291 126),Z7208,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R (R Z4923 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4960,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,(R Z5567 u93 93),Z1184,Z1184⟩,⟨(R Z2212 u44 44),Z6348,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R Z7256 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),(R Z5216 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1431 84),Z5759,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2439,(R (R Z6564 u28 28) u116 116),Z2439,Z2439⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z654,(R Z5306 u86 86),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5970,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2729 54),Z6801,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3795,(R Z7735 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z884,Z5462,Z884,Z884⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6162 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z7021,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4989,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),(R Z5604 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6412 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3380,Z7301,Z3380,Z3380⟩⟩,⟨⟨Z446,(R Z5236 u86 86),Z446,Z446⟩,⟨Z1553,Z5795,Z1553,Z1553⟩,⟨Z2504,Z6620,Z2504,Z2504⟩,⟨Z3615,(R Z7559 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z692,Z5341,Z692,Z692⟩,⟨(R u100 Z1749 100),Z6002,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2850 u56 56),Z6869,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3859,Z7771,Z3859,Z3859⟩⟩,⟨⟨Z943,Z5482,Z943,Z943⟩,⟨(R u7 Z1981 7),Z6204,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5029,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1337,(R Z5634 u117 117),Z1337,Z1337⟩,⟨Z2345,(R Z6466 u85 85),Z2345,Z2345⟩,⟨Z3447,Z7385,Z3447,Z3447⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5264 u86 86) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u79 Z1598 79),Z5822,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u54 Z2579 54),Z6708,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5401,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1791,Z6046,Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z6895,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4059,(R Z7835 u116 116),Z4059,Z4059⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5508,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u120 Z2070 120),(R Z6256 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩,Z4653⟩⟩,⟨⟨⟨Z291,(R Z5195 u86 86),Z291,Z291⟩,⟨Z1375,Z5723,Z1375,Z1375⟩,⟨Z2404,Z6512,Z2404,Z2404⟩,⟨Z3505,(R Z7447 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5283 u86 86),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1653,(R Z5853 u117 117),Z1653,Z1653⟩,⟨Z2656,Z6758,Z2656,Z2656⟩,⟨Z3735,(R Z7668 u85 85),Z3735,Z3735⟩⟩,⟨⟨Z800,(R Z5429 u93 93),Z800,Z800⟩,⟨(R (R u100 Z1867 100) u116 116),Z6104,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4247 u86 86)⟩,⟨⟨(R u54 Z1083 54),(R Z5542 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2128 121),(R Z6310 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7217 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4928 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4968 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1206 u56 56),(R (R Z5573 u93 93) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2219 108),Z6358,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,Z7272,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z389 1),(R Z5221 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1443 u76 76),Z5766,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2448 u103 103),Z6574,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3579,(R Z7505 u85 85),Z3579,Z3579⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5314,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6813,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3805,(R Z7742 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u84 Z894 84),Z5467,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z6174,Z1931,Z1931⟩,⟨(R u121 Z3047 121),(R Z7043 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1282 u93 93),Z5616,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6424,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3386,(R (R Z7333 u28 28) u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z456 12),(R Z5240 u86 86),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1560,Z5802,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6634,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩,⟨⟨Z699,(R Z5369 u117 117),Z699,Z699⟩,⟨(R u100 Z1753 100),Z6010,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 Z2912 120),(R Z6876 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3863,Z7782,Z3863,Z3863⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5488,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1990 7),Z6216,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7112 u85 85),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4531⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5036,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1341,(R Z5639 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6476 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R Z7409 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z503 12),(R Z5269 u86 86),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5831,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6725,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3691,(R Z7625 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z754 79),Z5407,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1805,(R Z6056 u85 85),Z1805,Z1805⟩,⟨(R u121 Z2950 121),Z6900,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4107 u117 117)⟩,⟨⟨Z1025,(R Z5513 u93 93),Z1025,Z1025⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7160,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4687⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z5200 u86 86),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1388,Z5731,Z1388,Z1388⟩,⟨Z2413,Z6532,Z2413,Z2413⟩,⟨Z3521,Z7455,Z3521,Z3521⟩⟩,⟨⟨Z605,(R (R Z5288 u86 86) u117 117),Z605,Z605⟩,⟨Z1657,Z5862,Z1657,Z1657⟩,⟨(R Z2661 u116 116),Z6773,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,(R (R Z7676 u85 85) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),Z5434,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6976 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4263⟩,⟨⟨(R u54 Z1095 54),(R Z5550 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6320,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7232 u85 85),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4935 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z5558 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6330,Z2171,Z2171⟩,⟨Z3320,Z7243,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R Z5206 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z5742,Z1393,Z1393⟩,⟨(R Z2426 u15 15),(R Z6544 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩,⟨⟨(R Z625 u15 15),(R Z5297 u86 86),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6783 u28 28),Z2668,Z2668⟩,⟨Z3762,Z7712,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z847 65),(R Z5439 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z6130 u28 28),Z1895,Z1895⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4977 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z5580 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2225 108),Z6380,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3357,Z7280,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5227 u86 86) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5778,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6590,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩,⟨⟨Z680,(R Z5323 u117 117),Z680,Z680⟩,⟨(R Z1735 u36 36),Z5988,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2825,(R Z6839 u28 28),Z2825,Z2825⟩,⟨Z3830,(R Z7754 u28 28),Z3830,Z3830⟩⟩,⟨⟨Z910,Z5474,Z910,Z910⟩,⟨Z1963,Z6184,Z1963,Z1963⟩,⟨(R u121 Z3058 121),(R Z7072 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5019,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5625,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6444 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7347,Z3427,Z3427⟩⟩,⟨⟨Z483,(R Z5246 u86 86),Z483,Z483⟩,⟨(R Z1574 u15 15),Z5810,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2547 121),Z6654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7592 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z704,Z5384,Z704,Z704⟩,⟨Z1758,(R Z6024 u116 116),Z1758,Z1758⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6888,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨Z3880,Z7818,Z3880,Z3880⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5495 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6230,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z7130 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5045,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5648 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z6498,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,(R Z7425 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z538 79),(R Z5275 u86 86),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1637,(R Z5839 u117 117),Z1637,Z1637⟩,⟨Z2620,Z6742,Z2620,Z2620⟩,⟨Z3713,(R (R Z7647 u28 28) u85 85),Z3713,Z3713⟩⟩,⟨⟨(R u12 Z775 12),(R Z5420 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6074,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u121 Z2955 121),(R Z6920 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4203 u86 86)⟩,⟨⟨Z1046,(R Z5520 u93 93),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6296,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3258,Z7196,Z3258,Z3258⟩,(R Z4719 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4955,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),(R (R Z5562 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,(R Z6342 u116 116),Z2189,Z2189⟩,⟨Z3325,(R Z7252 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z339 7),(R Z5211 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1425 84),Z5752,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2433,(R Z6558 u28 28),Z2433,Z2433⟩,⟨Z3564,(R Z7477 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5302 u86 86),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),Z5964,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6791 u116 116),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3789,Z7720,Z3789,Z3789⟩⟩,⟨⟨Z864,Z5456,Z864,Z864⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6142,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3030 57),Z7003,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1253 57),Z5599,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2271 108),(R Z6404 u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3375,Z7286,Z3375,Z3375⟩⟩,⟨⟨Z436,(R (R (R Z5231 u86 86) u93 93) u117 117),Z436,Z436⟩,⟨(R u126 Z1542 126),Z5790,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2497 108),Z6600,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3611,Z7551,Z3611,Z3611⟩⟩,⟨⟨Z689,(R Z5334 u93 93),Z689,Z689⟩,⟨Z1743,Z5996,Z1743,Z1743⟩,⟨Z2842,Z6857,Z2842,Z2842⟩,⟨Z3841,(R Z7762 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R Z940 u20 20),Z5479,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u118 118),(R Z6194 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R Z7080 u116 116),Z3071,Z3071⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5023,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1328,Z5631,Z1328,Z1328⟩,⟨Z2336,(R (R Z6456 u28 28) u85 85),Z2336,Z2336⟩,⟨Z3443,Z7371,Z3443,Z3443⟩⟩,⟨⟨(R Z487 u76 76),(R Z5261 u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u79 Z1585 79),Z5817,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2564,Z6680,Z2564,Z2564⟩,⟨Z3649,Z7599,Z3649,Z3649⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5395,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1787 u36 36),Z6036,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3885,Z7831,Z3885,Z3885⟩⟩,⟨⟨(R u84 Z1010 84),Z5502,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6244,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4643⟩⟩,⟨⟨⟨Z268,Z5056,Z268,Z268⟩,⟨Z1370,(R Z5713 u117 117),Z1370,Z1370⟩,⟨Z2401,Z6506,Z2401,Z2401⟩,⟨Z3500,Z7438,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z551 12),(R Z5279 u86 86),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1649,(R Z5848 u117 117),Z1649,Z1649⟩,⟨Z2637,(R Z6752 u85 85),Z2637,Z2637⟩,⟨Z3722,(R Z7655 u85 85),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z787 79),(R Z5425 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1857 100),Z6092,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2959 121),Z6939,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4221 u86 86)⟩,⟨⟨Z1079,(R Z5537 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2123 121),(R Z6304 u85 85),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7209,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4924 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4962 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1196,(R (R Z5568 u93 93) u117 117),Z1196,Z1196⟩,⟨(R Z2213 u44 44),Z6352,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,Z7259,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),(R Z5217 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1433,Z5760,Z1433,Z1433⟩,⟨(R u79 Z2440 79),(R Z6568 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3572,Z7494,Z3572,Z3572⟩⟩,⟨⟨Z657,(R (R Z5308 u86 86) u117 117),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5972,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩,⟨Z3799,(R Z7736 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R Z885 u20 20),Z5463,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R Z6164 u116 116),Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7022,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),Z5606,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6414,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3382,Z7314,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z452 12),(R Z5237 u86 86),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1554,Z5796,Z1554,Z1554⟩,⟨Z2507,Z6628,Z2507,Z2507⟩,⟨Z3616,(R (R Z7568 u28 28) u85 85),Z3616,Z3616⟩⟩,⟨⟨Z693,Z5346,Z693,Z693⟩,⟨(R u100 Z1750 100),Z6004,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2851,Z6871,Z2851,Z2851⟩,⟨Z3860,Z7776,Z3860,Z3860⟩⟩,⟨⟨(R u84 Z945 84),(R Z5484 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z6208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7101,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5030,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1338,Z5636,Z1338,Z1338⟩,⟨Z2346,(R Z6468 u85 85),Z2346,Z2346⟩,⟨Z3451,(R Z7386 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z492 u76 76),(R Z5266 u86 86),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5824 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R Z2584 u58 58),(R Z6710 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3666,Z7617,Z3666,Z3666⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5403,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u100 Z1793 100),Z6048,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2947 57),Z6896,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4095,Z7836,Z4095,Z4095⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5510 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6260,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z3230,(R Z7156 u116 116),Z3230,Z3230⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R Z5197 u86 86),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1377,Z5726,Z1377,Z1377⟩,⟨Z2407,Z6522,Z2407,Z2407⟩,⟨Z3506,(R (R Z7451 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z5284 u86 86),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨Z1654,Z5856,Z1654,Z1654⟩,⟨Z2657,Z6759,Z2657,Z2657⟩,⟨Z3737,(R Z7672 u85 85),Z3737,Z3737⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5430 u93 93),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1871,Z6108,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4251 u86 86)⟩,⟨⟨Z1088,(R Z5544 u93 93),Z1088,Z1088⟩,⟨Z2131,(R Z6312 u28 28),Z2131,Z2131⟩,⟨(R u126 Z3302 126),Z7221,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4929 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4970 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5575 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2220 108),Z6360,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5222 u86 86) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1458,Z5768,Z1458,Z1458⟩,⟨Z2454,Z6576,Z2454,Z2454⟩,⟨Z3589,(R Z7506 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5318,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,Z5980,Z1706,Z1706⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6822 u85 85),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3820,(R Z7743 u28 28),Z3820,Z3820⟩⟩,⟨⟨Z899,(R Z5469 u117 117),Z899,Z899⟩,⟨Z1937,Z6176,Z1937,Z1937⟩,⟨(R u121 Z3048 121),Z7047,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4381 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1288,Z5617,Z1288,Z1288⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6428,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3388,(R Z7337 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z459,(R Z5241 u86 86),Z459,Z459⟩,⟨Z1562,(R Z5803 u117 117),Z1562,Z1562⟩,⟨(R u57 Z2524 57),Z6636,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3632,(R Z7588 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z700,Z5376,Z700,Z700⟩,⟨(R u100 Z1754 100),Z6012,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u120 Z2913 120),Z6884,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3864,Z7784,Z3864,Z3864⟩⟩,⟨⟨(R u84 Z997 84),(R Z5490 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6222,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4555⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5038 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1355,Z5642,Z1355,Z1355⟩,⟨(R u126 Z2382 126),(R Z6484 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7413 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z519 u15 15),(R Z5270 u86 86),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5833 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6734,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3696,(R Z7637 u85 85),Z3696,Z3696⟩⟩,⟨⟨Z758,(R Z5408 u117 117),Z758,Z758⟩,⟨(R (R Z1817 u67 67) u103 103),Z6058,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2951 121),Z6910,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4115⟩,⟨⟨Z1032,(R Z5515 u93 93),Z1032,Z1032⟩,⟨(R u57 Z2095 57),Z6276,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7161 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4689⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5201 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨Z2415,(R Z6534 u28 28),Z2415,Z2415⟩,⟨Z3522,Z7456,Z3522,Z3522⟩⟩,⟨⟨Z609,(R Z5290 u86 86),Z609,Z609⟩,⟨Z1658,(R Z5864 u117 117),Z1658,Z1658⟩,⟨(R Z2662 u116 116),Z6774,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,(R Z7690 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),Z5435,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,Z6116,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6980 u85 85) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4275⟩,⟨⟨(R u7 Z1132 7),(R Z5551 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6322,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3306 126),(R Z7233 u85 85),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4936 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4948 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R Z5559 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2175 108),Z6332,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3321,Z7247,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z5207 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1421,(R Z5743 u117 117),Z1421,Z1421⟩,⟨(R Z2427 u15 15),(R Z6548 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3547,Z7473,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z629 79),(R Z5298 u86 86),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u1 Z1677 1),Z5958,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6786,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z851 65),Z5441,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z6132 u28 28),Z1897,Z1897⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4307⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4978 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1244 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨Z3359,(R Z7281 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5228 u86 86) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5784 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z6592,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3608,Z7541,Z3608,Z3608⟩⟩,⟨⟨Z683,Z5325,Z683,Z683⟩,⟨(R u100 Z1739 100),(R Z5990 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2836,(R Z6842 u28 28),Z2836,Z2836⟩,⟨Z3833,(R Z7756 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R Z915 u86 86),Z5475,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1965,(R Z6186 u85 85),Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z7076,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5020,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,Z5626,Z1317,Z1317⟩,⟨(R (R Z2318 u46 46) u61 61),Z6448,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,(R Z7356 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z484,(R Z5258 u86 86),Z484,Z484⟩,⟨(R Z1577 u15 15),(R Z5812 u117 117),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2548 121),Z6656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7594 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5386 u117 117),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1763,Z6026,Z1763,Z1763⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z6889 u85 85),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨Z3881,Z7820,Z3881,Z3881⟩⟩,⟨⟨(R u84 Z1004 84),Z5497,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,Z6232,Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7131 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4591⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5046,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5649 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6500,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z7427 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5276 u86 86),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1639,Z5841,Z1639,Z1639⟩,⟨Z2623,Z6743,Z2623,Z2623⟩,⟨Z3715,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u12 Z777 12),(R Z5422 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1851 100),Z6076,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4209 u86 86)⟩,⟨⟨Z1047,(R Z5532 u93 93),Z1047,Z1047⟩,⟨(R u121 Z2117 121),Z6298,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3259,Z7197,Z3259,Z3259⟩,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4958,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R Z5565 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R Z6344 u116 116),Z2207,Z2207⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R Z5212 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z5754,Z1427,Z1427⟩,⟨(R u79 Z2434 79),(R Z6560 u28 28),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3566,Z7478,Z3566,Z3566⟩⟩,⟨⟨Z652,(R (R Z5303 u86 86) u117 117),Z652,Z652⟩,⟨(R u65 Z1694 65),Z5966,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2722 54),Z6793,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3793,(R Z7721 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z873,Z5458,Z873,Z873⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6144,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4985,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1254 57),Z5602,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6408,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3376,(R Z7295 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z440,(R (R Z5233 u86 86) u93 93),Z440,Z440⟩,⟨(R u126 Z1545 126),(R Z5792 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u108 Z2498 108),Z6602,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩,⟨⟨Z690,(R (R Z5336 u93 93) u117 117),Z690,Z690⟩,⟨Z1744,Z5998,Z1744,Z1744⟩,⟨Z2843,Z6863,Z2843,Z2843⟩,⟨Z3854,(R (R Z7766 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R Z941 u20 20),Z5480,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1975 u118 118),(R Z6196 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7089,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5025 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1331,Z5632,Z1331,Z1331⟩,⟨Z2342,(R Z6460 u85 85),Z2342,Z2342⟩,⟨Z3445,Z7377,Z3445,Z3445⟩⟩,⟨⟨(R Z488 u76 76),(R Z5262 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1586,(R Z5819 u117 117),Z1586,Z1586⟩,⟨(R u54 Z2573 54),(R Z6682 u116 116),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3651,Z7607,Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5397,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1788 u36 36),Z6040,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3886,(R Z7832 u116 116),Z3886,Z3886⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5504 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2067 100),(R Z6248 u85 85),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3209 126),Z7139,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4649⟩⟩,⟨⟨⟨Z269,(R Z5193 u86 86),Z269,Z269⟩,⟨Z1372,Z5719,Z1372,Z1372⟩,⟨Z2402,Z6508,Z2402,Z2402⟩,⟨Z3501,(R Z7444 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z557 12),(R Z5280 u86 86),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1650,(R Z5849 u117 117),Z1650,Z1650⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨Z3724,(R Z7661 u85 85),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z788 79),(R Z5426 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6100,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u121 Z2960 121),Z6940,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4227 u86 86)⟩,⟨⟨(R u54 Z1080 54),(R (R Z5538 u93 93) u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3293 126),Z7210,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4926 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4964,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1203 u20 20),(R Z5571 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2214 u44 44),(R Z6354 u85 85),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5218 u86 86) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1435 84),Z5762,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u79 Z2443 79),Z6570,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3574,Z7495,Z3574,Z3574⟩⟩,⟨⟨Z663,(R (R Z5309 u86 86) u117 117),Z663,Z663⟩,⟨(R u65 Z1701 65),Z5974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2745 u61 61),Z6811,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3800,(R Z7738 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R Z887 u20 20),Z5464,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6168,Z1925,Z1925⟩,⟨(R u121 Z3045 121),Z7024,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),Z5611,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2280 108),Z6416,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z453 12),(R Z5238 u86 86),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1557,(R Z5798 u117 117),Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6630,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,(R Z7572 u85 85),Z3618,Z3618⟩⟩,⟨⟨Z695,(R Z5348 u117 117),Z695,Z695⟩,⟨(R u100 Z1751 100),Z6006,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u120 Z2856 120),(R Z6872 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3861,Z7777,Z3861,Z3861⟩⟩,⟨⟨(R u84 Z947 84),Z5486,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u108 Z3107 108),Z7102,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1339,Z5637,Z1339,Z1339⟩,⟨Z2347,(R Z6470 u85 85),Z2347,Z2347⟩,⟨Z3452,Z7387,Z3452,Z3452⟩⟩,⟨⟨Z493,(R Z5267 u86 86),Z493,Z493⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨Z2596,(R Z6712 u116 116),Z2596,Z2596⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5404 u117 117),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u100 Z1794 100),Z6052,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6898,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4097,Z7841,Z4097,Z4097⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5511 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3231,Z7157,Z3231,Z3231⟩,Z4667⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5198 u86 86),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1379,(R Z5728 u117 117),Z1379,Z1379⟩,⟨Z2409,Z6524,Z2409,Z2409⟩,⟨Z3517,Z7453,Z3517,Z3517⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z5285 u86 86),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1655,(R Z5858 u117 117),Z1655,Z1655⟩,⟨Z2658,(R Z6762 u116 116),Z2658,Z2658⟩,⟨Z3739,(R Z7673 u85 85),Z3739,Z3739⟩⟩,⟨⟨Z811,Z5432,Z811,Z811⟩,⟨Z1874,Z6110,Z1874,Z1874⟩,⟨(R u121 Z2964 121),(R (R Z6972 u28 28) u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4255⟩,⟨⟨(R u54 Z1089 54),(R Z5545 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2136,Z6314,Z2136,Z2136⟩,⟨(R u126 Z3303 126),Z7222,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4931 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4971 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5576 u93 93),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2222 108),(R Z6362 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,Z7275,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5224 u86 86) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5770 u117 117),Z1461,Z1461⟩,⟨Z2463,Z6578,Z2463,Z2463⟩,⟨Z3591,(R Z7507 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5319,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,(R Z5982 u85 85),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6823 u85 85),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3823,(R Z7748 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u84 Z904 84),Z5471,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨(R u121 Z3055 121),Z7048,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5013,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6432,Z2295,Z2295⟩,⟨Z3390,(R Z7338 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z472,(R Z5242 u86 86),Z472,Z472⟩,⟨Z1564,Z5805,Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6644,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z701,(R Z5378 u117 117),Z701,Z701⟩,⟨Z1755,Z6018,Z1755,Z1755⟩,⟨(R u120 Z2914 120),Z6885,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3866,(R Z7785 u116 116),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z998 84),Z5492,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z6224,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3195 126),Z7122,(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4559⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5040,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1358,(R Z5643 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2384 126),(R (R Z6488 u85 85) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,Z7414,Z3470,Z3470⟩⟩,⟨⟨(R u79 Z531 79),(R Z5271 u86 86),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5834 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6735,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3707,(R (R Z7643 u28 28) u85 85),Z3707,Z3707⟩⟩,⟨⟨(R u12 Z770 12),(R Z5413 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1845 100),Z6060,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2952 121),Z6911,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4191 u86 86)⟩,⟨⟨Z1036,(R Z5516 u93 93),Z1036,Z1036⟩,⟨(R u57 Z2097 57),Z6284,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7165 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4691⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5202 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1390,(R Z5734 u117 117),Z1390,Z1390⟩,⟨Z2418,(R Z6536 u28 28),Z2418,Z2418⟩,⟨Z3524,Z7462,Z3524,Z3524⟩⟩,⟨⟨(R Z620 u15 15),(R Z5291 u86 86),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z6779,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3758,(R Z7691 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z833,Z5436,Z833,Z833⟩,⟨Z1888,Z6118,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6986,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4279⟩,⟨⟨(R u7 Z1135 7),(R Z5552 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6324,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z7237 u85 85),Z3317,Z3317⟩,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4950,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z5560 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2177 108),Z6338,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3322,(R Z7248 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5208 u86 86) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1422 84),(R Z5748 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2430,(R Z6550 u28 28),Z2430,Z2430⟩,⟨Z3550,Z7474,Z3550,Z3550⟩⟩,⟨⟨Z632,(R (R Z5299 u86 86) u117 117),Z632,Z632⟩,⟨(R u1 Z1678 1),Z5960,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6787,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3764,Z7717,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z853 65),Z5442,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6134,Z1902,Z1902⟩,⟨(R u57 Z3022 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4311⟩⟩,⟨⟨⟨Z35,Z4981,Z35,Z35⟩,⟨(R u57 Z1245 57),(R (R Z5583 u93 93) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2269 108),(R Z6394 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3372,Z7282,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5229 u86 86) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5785 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),(R Z6594 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3609,Z7546,Z3609,Z3609⟩⟩,⟨⟨Z686,(R Z5327 u93 93),Z686,Z686⟩,⟨(R u100 Z1740 100),(R Z5992 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2839,(R Z6845 u28 28),Z2839,Z2839⟩,⟨Z3835,(R (R Z7757 u28 28) u116 116),Z3835,Z3835⟩⟩,⟨⟨Z917,Z5476,Z917,Z917⟩,⟨(R Z1971 u118 118),(R Z6188 u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3060 121),Z7077,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5021,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R Z5628 u117 117),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6450 u85 85),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,(R (R Z7360 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z485,(R Z5259 u86 86),Z485,Z485⟩,⟨(R Z1578 u15 15),(R Z5813 u117 117),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2556 u117 117),Z6664,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R Z7595 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5388,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6890,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨Z3882,Z7822,Z3882,Z3882⟩⟩,⟨⟨(R u84 Z1007 84),Z5498,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u36 36),Z6236,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3203 126),(R Z7132 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4595⟩⟩,⟨⟨⟨Z247,(R Z5052 u117 117),Z247,Z247⟩,⟨(R Z1365 u28 28),Z5652,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z6502,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,(R Z7428 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z547 12),(R Z5277 u86 86),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1640,Z5842,Z1640,Z1640⟩,⟨Z2629,Z6745,Z2629,Z2629⟩,⟨Z3716,(R Z7653 u85 85),Z3716,Z3716⟩⟩,⟨⟨Z778,(R Z5423 u93 93),Z778,Z778⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6080,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4211 u86 86)⟩,⟨⟨Z1049,(R Z5534 u93 93),Z1049,Z1049⟩,⟨(R u121 Z2119 121),Z6300,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3260,(R Z7200 u116 116),Z3260,Z3260⟩,(R Z4921 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4959,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,(R Z5566 u93 93),Z1182,Z1182⟩,⟨(R Z2210 u44 44),Z6346,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,(R (R Z7255 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z341 7),(R Z5214 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1429 84),Z5755,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u79 Z2437 79),(R (R Z6562 u28 28) u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3569,(R Z7481 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z653,(R Z5305 u86 86),Z653,Z653⟩,⟨(R u65 Z1695 65),Z5968,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2723 54),Z6800,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3794,(R Z7734 u28 28),Z3794,Z3794⟩⟩,⟨⟨Z882,(R Z5460 u117 117),Z882,Z882⟩,⟨(R (R Z1922 u69 69) u117 117),Z6160,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3032 57),Z7017,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4343⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4987 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1265 121),Z5603,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2274 108),(R Z6410 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3378,Z7298,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z5234 u86 86) u93 93),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1547 u86 86) u93 93),Z5794,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨(R u108 Z2499 108),Z6618,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3614,Z7554,Z3614,Z3614⟩⟩,⟨⟨Z691,(R Z5338 u93 93),Z691,Z691⟩,⟨Z1746,Z6000,Z1746,Z1746⟩,⟨(R Z2848 u56 56),Z6864,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z7770,Z3858,Z3858⟩⟩,⟨⟨(R Z942 u20 20),Z5481,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1976 u118 118),Z6200,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7093 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1336,Z5633,Z1336,Z1336⟩,⟨Z2344,(R Z6464 u85 85),Z2344,Z2344⟩,⟨Z3446,Z7383,Z3446,Z3446⟩⟩,⟨⟨(R Z489 u76 76),(R Z5263 u86 86),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u79 Z1589 79),Z5821,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2576,Z6688,Z2576,Z2576⟩,⟨Z3661,Z7612,Z3661,Z3661⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5399 u117 117),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1790 u36 36),Z6044,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4055 u86 86),Z7834,(R Z4055 u86 86),(R Z4055 u86 86)⟩⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5505 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6252,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7152,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4651⟩⟩,⟨⟨⟨Z270,(R (R Z5194 u86 86) u93 93),Z270,Z270⟩,⟨Z1373,(R Z5721 u117 117),Z1373,Z1373⟩,⟨Z2403,Z6510,Z2403,Z2403⟩,⟨Z3503,(R Z7446 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R (R Z5281 u86 86) u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1651,Z5852,Z1651,Z1651⟩,⟨Z2652,Z6757,Z2652,Z2652⟩,⟨Z3733,(R Z7667 u85 85),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5427 u93 93) u117 117),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6102,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u121 Z2961 121),Z6953,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4235 u86 86)⟩,⟨⟨Z1082,(R Z5540 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z6308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3294 126),Z7214,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4927 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4965,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5572 u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2217 108),(R Z6356 u85 85),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩,⟨⟨Z387,(R Z5220 u86 86),Z387,Z387⟩,⟨(R u84 Z1438 84),(R Z5764 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u79 Z2446 79),Z6572,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3575,Z7496,Z3575,Z3575⟩⟩,⟨⟨(R Z673 u30 30),(R Z5312 u86 86),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),Z5976,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6812,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3803,(R (R Z7739 u28 28) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z892 84),Z5465,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6172,Z1928,Z1928⟩,⟨(R u121 Z3046 121),(R Z7025 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4367⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5008 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R Z5613 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6420,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3385,Z7326,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z454 12),(R Z5239 u86 86),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1558,Z5800,Z1558,Z1558⟩,⟨(R u57 Z2516 57),Z6632,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R Z7578 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z696,Z5365,Z696,Z696⟩,⟨(R u100 Z1752 100),Z6008,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6873,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3862,Z7781,Z3862,Z3862⟩⟩,⟨⟨(R u84 Z952 84),Z5487,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z6214,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),(R Z7105 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4467⟩⟩,⟨⟨⟨Z141,Z5035,Z141,Z141⟩,⟨Z1340,Z5638,Z1340,Z1340⟩,⟨(R u126 Z2377 126),(R Z6472 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z7405,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z497 12),(R Z5268 u86 86),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1614,Z5827,Z1614,Z1614⟩,⟨(R (R Z2607 u116 116) u118 118),Z6713,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3690,Z7620,Z3690,Z3690⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5406,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u100 Z1799 100),(R Z6054 u85 85),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2949 121),(R Z6899 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4099⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5512 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2086 57),Z6268,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7158,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4671⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z5199 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1381,Z5730,Z1381,Z1381⟩,⟨Z2412,(R Z6528 u116 116),Z2412,Z2412⟩,⟨Z3519,Z7454,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5286 u86 86),Z599,Z599⟩,⟨Z1656,(R Z5859 u117 117),Z1656,Z1656⟩,⟨(R Z2660 u116 116),Z6766,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3741,(R Z7675 u85 85),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),Z5433,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z6112,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6973 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4259 u93 93)⟩,⟨⟨(R u54 Z1092 54),(R (R Z5547 u93 93) u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6316,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7231 u85 85),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4933 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4973 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R (R Z5577 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u108 Z2223 108),(R Z6364 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3353,Z7277,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5225 u86 86) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R Z5775 u117 117),Z1464,Z1464⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6580,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5320,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1729,(R Z5984 u85 85),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6824 u85 85),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3824,(R Z7749 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u84 Z905 84),Z5472,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨(R u121 Z3056 121),(R Z7051 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6440,Z2308,Z2308⟩,⟨Z3422,(R Z7340 u85 85),Z3422,Z3422⟩⟩,⟨⟨Z473,(R (R Z5243 u86 86) u117 117),Z473,Z473⟩,⟨Z1566,Z5806,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6646 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z702,Z5380,Z702,Z702⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u120 Z2924 120),Z6886,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z3868,Z7802,Z3868,Z3868⟩⟩,⟨⟨(R u84 Z999 84),Z5493,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R Z6226 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),(R Z7128 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4561⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5041,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1360,Z5645,Z1360,Z1360⟩,⟨(R u126 Z2388 126),(R Z6492 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,Z7417,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z532 79),(R Z5272 u86 86),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5837,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,(R Z6736 u85 85),Z2613,Z2613⟩,⟨Z3708,(R (R Z7645 u28 28) u85 85),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z771 12),(R Z5414 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6068,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u121 Z2953 121),Z6912,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4195 u86 86)⟩,⟨⟨Z1038,(R (R Z5517 u93 93) u117 117),Z1038,Z1038⟩,⟨(R u57 Z2099 57),Z6292,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3247,Z7182,Z3247,Z3247⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5203 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z5736,Z1391,Z1391⟩,⟨(R Z2423 u15 15),(R Z6538 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3525,Z7463,Z3525,Z3525⟩⟩,⟨⟨(R Z621 u15 15),(R Z5292 u86 86),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5871 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z6780,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3759,Z7699,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),Z5437,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z6124 u85 85),Z1893,Z1893⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩,Z4283⟩,⟨⟨(R u7 Z1137 7),(R Z5553 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6326,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z7241,Z3318,Z3318⟩,Z4944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29459 ok29459)
