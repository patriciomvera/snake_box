import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
private def s22110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905279020367883) (lf 57349) (lf 57349)) (node (lf 1324114368627269638) (lf 8486511179185817124916) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5436465227) (lf 675616916899020812) (lf 5436465227) (lf 5436465227)) (lf 2040053)) (node (node (lf 1663115) (lf 1144030862645379156) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 9150593972437638709312) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 999881587628425238) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 10403111059) (lf 981870486714007580) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 9372063005305799114848) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 7674755358550294872112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440961)) (node (node (lf 516127) (lf 8486421102795223040044) (lf 516127) (lf 516127)) (node (lf 14295802051) (lf 1103489673596534846) (lf 14295802051) (lf 14295802051)) (lf 108203214782563297027211302) (lf 3506553))) (node (node (node (lf 1204359) (lf 112155286781963) (lf 1204359) (lf 1204359)) (node (lf 101166882275492) (lf 1008918473160097850) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714443) (lf 6124994653782087483412) (lf 16040714443) (lf 16040714443)) (lf 2089207)) (node (node (lf 7527046280383705464964) (lf 1144034161180262490) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 9150566957436944203852) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 7453376408669798318116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 117110136283269) (lf 8265096193911231774748) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559213) (lf 1103492968507588616) (lf 12953559213) (lf 12953559213)) (node (lf 140202699579599) (lf 8781541999571487998020) (lf 140202699579599) (lf 140202699579599)) (lf 3211601)) (node (node (lf 4362313745) (lf 8412724198492798189612) (lf 4362313745) (lf 4362313745)) (node (lf 12027736550504854511622) (lf 6051162634893771505672) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040878251) (lf 85765799510027))) (node (node (node (lf 2483200005) (lf 963875882433953856) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 1035951066443415610) (lf 3288703019) (lf 3288703019)) (node (lf 123709085556881) (lf 7305649325995941199894) (lf 123709085556881) (lf 123709085556881)) (lf 1810621)) (node (node (lf 1302663) (lf 1144039658738401380) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 9371954912317672259668) (lf 1466515) (lf 1466515)) (node (lf 1558297154224209946) (lf 7453376409769309945894) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173)) (node (node (lf 188425) (lf 9371981903129110954012) (lf 188425) (lf 188425)) (node (lf 1144019871287591070) (lf 134700107366420) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1859683) (lf 3539291)) (node (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 12175202411205714526218) (lf 8191029983444245594120) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1958095) (lf 1144000076588236828))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 8043735284817523802176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 882806692101259286) (lf 14430134419) (lf 14430134419)) (lf 17249067233)) (node (node (lf 663569) (lf 8412490002516081475612) (lf 663569) (lf 663569)) (node (lf 12819308711) (lf 9371981935014948159574) (lf 12819308711) (lf 12819308711)) (node (lf 15101305037) (lf 7453367404769078444074) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 1286173) (lf 1026915279751823404) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1103492970520854566) (lf 13624713411) (lf 13624713411)) (lf 6778560549) (lf 3342697)) (node (node (lf 125905692565667) (lf 9371864822732938641460) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996941) (lf 765686710423339016) (lf 5167996941) (lf 5167996941)) (lf 974931) (lf 98965106671668)))) (node (node (node (node (lf 548869) (lf 1026919680415924276) (lf 548869) (lf 548869)) (node (lf 1892519) (lf 9371972909123995729972) (lf 1892519) (lf 1892519)) (node (lf 5302214727) (lf 828753600296828940) (lf 5302214727) (lf 5302214727)) (lf 2023543)) (node (node (lf 81000833945388945089052676) (lf 1008923970718318603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 9371972915721065496640) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 7453376403172240179226) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 7527136358968959959068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 1103458883646619656) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862875) (lf 936857586492899398) (lf 140202833862875) (lf 140202833862875)) (lf 3195205)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 1103490773510832196) (lf 15369609413) (lf 15369609413)) (lf 131407143297191) (lf 3416479))) (node (node (node (lf 1597579) (lf 119852807700491) (lf 1597579) (lf 1597579)) (node (lf 101166882259080) (lf 981901273039798330) (lf 101166882259080) (lf 101166882259080)) (node (lf 1712209) (lf 8191029990041315360788) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 647185) (lf 1026943869671735392) (lf 647185) (lf 647185)) (node (lf 1450129) (lf 9150593979034708475980) (lf 1450129) (lf 1450129)) (node (lf 1843415) (lf 8191291207615796346916) (lf 1843415) (lf 1843415)) (lf 3195163)) (node (node (lf 954862087049461892) (lf 9371900838335818137628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12684992669) (lf 1103512759717183496) (lf 12684992669) (lf 12684992669)) (node (lf 9371954918371161194654) (lf 8781587036667273412678) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3375445)) (node (node (lf 794689) (lf 9150611975841031946284) (lf 794689) (lf 794689)) (node (lf 15503909063) (lf 828743704423596040) (lf 15503909063) (lf 15503909063)) (lf 15973564586) (lf 954848892238331932))) (node (node (node (lf 10000375941) (lf 1008911878976176192) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 1144039658134208570) (lf 3288703013) (lf 3288703013)) (node (lf 1712273) (lf 7305658333195195957270) (lf 1712273) (lf 1712273)) (lf 1720444884563640414)) (node (node (lf 1695903) (lf 1117019159478976523) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 9371981933915436531796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 936839988938145830) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691421873) (lf 134702523662358) (lf 106115691421873) (lf 106115691421873)) (lf 15369789635) (lf 3375457)) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 6493992579054663139336) (lf 120410282221763) (lf 120410282221763)) (lf 17114718383) (lf 918828887084204039))) (node (node (node (lf 1122313) (lf 1144026464598868044) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9150539929242110165056) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 101165136936982) (lf 1744981) (lf 1744981)) (lf 2105569)) (node (node (lf 14026940557) (lf 7084360458003596869660) (lf 14026940557) (lf 14026940557)) (node (lf 12819259559) (lf 9150593986731289870426) (lf 12819259559) (lf 12819259559)) (node (lf 14832738461) (lf 8781541985277836836906) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 1279038238836817932) (lf 7896071249239915102252) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1103490771766001706) (lf 14161600707) (lf 14161600707)) (lf 134155788370084) (lf 3482023)) (node (node (lf 15369347237) (lf 9150539922645040398388) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (lf 1666396739890462770) (lf 864790093561856052)))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 918839882200645690) (lf 12416589991) (lf 12416589991)) (node (lf 7449731143) (lf 891813890684928012) (lf 7449731143) (lf 7449731143)) (lf 8523800679)) (node (node (lf 112710479126669) (lf 1117010364392734806) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 8412670172889455689804) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134471) (lf 7010528450110397169700) (lf 14430134471) (lf 14430134471)) (lf 3293453)) (node (node (lf 5704687637) (lf 8412580074508629049372) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 1103472077786349576) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 936859785516154954) (lf 123710025162911) (lf 123710025162911)) (lf 3211591)) (node (node (lf 14966579355) (lf 9371900847131911159852) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 1103503967784779846) (lf 15369543813) (lf 15369543813)) (lf 1071983720075411622) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 126450682773515) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 1144030862041055290) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1513262256791060496) (lf 828753600833699860) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 25233924200)) (node (node (lf 1187979) (lf 1035951068926492768) (lf 1187979) (lf 1187979)) (node (lf 3557187619) (lf 9150621000632472748108) (lf 3557187619) (lf 3557187619)) (node (lf 16711950549) (lf 855785095410728998) (lf 16711950549) (lf 16711950549)) (lf 3375389)) (node (node (lf 5838659603) (lf 8412697168098940895260) (lf 5838659603) (lf 5838659603)) (node (lf 11732417495893935505438) (lf 1103464382010146836) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1843297) (lf 8191291228506517274698) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 2617548835) (lf 9372062976718496792620) (lf 2617548835) (lf 2617548835)) (node (lf 1712327) (lf 6051207670890045292552) (lf 1712327) (lf 1712327)) (lf 827437) (lf 1008892087766876188))) (node (node (node (lf 13221666949) (lf 1116998269764829248) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 7896125303430559924288) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 7305676347593705472022) (lf 6107619411) (lf 6107619411)) (lf 141304358887647)) (node (node (lf 1140957193) (lf 1144050653854679160) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 9371927891819419615318) (lf 103915996881045) (lf 103915996881045)) (node (lf 999920078253801626) (lf 7305703380186586021930) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162411)) (node (node (lf 120407194837147) (lf 8412526040109193527340) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027620231151792) (lf 1103512760656707606) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15504007331) (lf 3514795)) (node (node (lf 55528894275619) (lf 9371810779537410097204) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 7674584199774221926408) (lf 14698537163) (lf 14698537163)) (lf 17248936113) (lf 954857684640038919))) (node (node (node (lf 1138699) (lf 1008922871206674443) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 9150548936441364922432) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 7674737329858134196246) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3187075)) (node (node (lf 936845489248239752) (lf 8412526031313100505116) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16577454231) (lf 9150621008329054142554) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701911) (lf 7231979457584931782704) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 990878240020267148) (lf 8486367059599694495788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 1103503966308384816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135) (lf 3473779)) (node (node (lf 99517413499013) (lf 8412679166894570913844) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 101164197412872) (lf 114912724033677) (lf 114912724033677)) (lf 2007219) (lf 918833289358835764)))) (node (node (node (node (lf 1204357) (lf 1144013269854748683) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 1035933474257109050) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 7674737324360576057356) (lf 14966989007) (lf 14966989007)) (lf 16712130775)) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450159) (lf 8486466156383682871372) (lf 1450159) (lf 1450159)) (node (lf 14967038103) (lf 7305766427282834440228) (lf 14967038103) (lf 14967038103)) (lf 3244303)) (node (node (lf 117110136283283) (lf 8265060165114212745244) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 134702523547656) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202699612375) (lf 7674728344649111994430) (lf 140202699612375) (lf 140202699612375)) (lf 3162443)) (node (node (lf 999903581552459926) (lf 9150548925446248644652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 134704133898320) (lf 1630279) (lf 1630279)) (lf 197919140266084) (lf 123154362793995))) (node (node (node (lf 4630585349) (lf 918839882200645639) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1144031961552699450) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712335) (lf 6125057705276382412822) (lf 1712335) (lf 1712335)) (lf 2105565)) (node (node (lf 1695889) (lf 1035953265466703883) (lf 1695889) (lf 1695889)) (node (lf 1482931) (lf 8412697198885266473044) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 936849888703545382) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 14429708439) (lf 9371954881531346681884) (lf 14429708439) (lf 14429708439)) (node (lf 17114341567) (lf 1103486372243030036) (lf 17114341567) (lf 17114341567)) (lf 15101321425) (lf 3359067)) (node (node (lf 3422904355) (lf 1008905279020417076) (lf 3422904355) (lf 3422904355)) (node (lf 1712265) (lf 828744803935240200) (lf 1712265) (lf 1712265)) (lf 69826438291503) (lf 1116978478555529244))) (node (node (node (lf 73735) (lf 963882479503720524) (lf 73735) (lf 73735)) (node (lf 103915728511117) (lf 8486421113790339317824) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 7305703369191469744150) (lf 14295916739) (lf 14295916739)) (lf 1153061708849987774)) (node (node (lf 139273) (lf 7084324429206577840156) (lf 139273) (lf 139273)) (node (lf 9002857884217955877012) (lf 8486529212276024311894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 101166479114282) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 8043492070650799079562) (lf 954857684640153644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 134701181108260) (lf 4765294659) (lf 4765294659)) (lf 6778806309) (lf 3178857)) (node (node (lf 10773348927598900822020) (lf 8265060178308352278580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 828755799051681800) (lf 44535388921925) (lf 44535388921925)) (lf 15973613744) (lf 1026915282369413164))) (node (node (node (lf 614411) (lf 1035944471588290644) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 9150566950839874437184) (lf 7449600047) (lf 7449600047)) (node (lf 14295916693) (lf 7674755344256643710998) (lf 14295916693) (lf 14295916693)) (lf 3350935)) (node (node (lf 10134659219) (lf 864776894657544220) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 9150612004428334268512) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825364451415) (lf 7674728336952530599984) (lf 69825364451415) (lf 69825364451415)) (lf 3309887)) (node (node (lf 990895282651824268) (lf 7896125292435443646508) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 11953868503918561476612) (lf 134704134553680) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 56631493189671) (lf 3408249)) (node (node (lf 8412526040113556504708) (lf 8412697181293080428596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769868) (lf 6051207673089068548108) (lf 990906280989769868) (lf 990906280989769868)) (lf 1859795) (lf 963869285364187188))))) (node (node (node (node (node (lf 90117) (lf 1008905281906409524) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (lf 2007269)) (node (node (lf 1155085) (lf 981902375571374166) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 9371954901322555981888) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 828753601236353050) (lf 52232641470535) (lf 52232641470535)) (lf 3211529)) (node (node (lf 12013723795) (lf 1008892084880883740) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 9150621013826612281444) (lf 1515701) (lf 1515701)) (node (lf 105785658228184424395685918) (lf 8191291214212866113584) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3522881)) (node (node (lf 778271) (lf 9150503889449974857772) (lf 778271) (lf 778271)) (node (lf 15369543875) (lf 1103490773108179006) (lf 15369543875) (lf 15369543875)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 1335431) (lf 116557292929082) (lf 1335431) (lf 1335431)) (node (lf 96768164659336) (lf 1026932871938015290) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 828744804740546580) (lf 14966972615) (lf 14966972615)) (lf 16577781975)) (node (node (lf 7527046286980976582794) (lf 1026943867054456839) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 9371927886321861476428) (lf 11879686289) (lf 11879686289)) (node (lf 15101255893) (lf 7674737337554715590692) (lf 15101255893) (lf 15101255893)) (lf 3326231)) (node (node (lf 810733704834072708) (lf 8412670146501176623132) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559197) (lf 1103496267042521096) (lf 12953559197) (lf 12953559197)) (node (lf 140202699579551) (lf 7674755370644922777670) (lf 140202699579551) (lf 140202699579551)) (lf 3244369)) (node (node (lf 6510092317) (lf 8486511174787770613804) (lf 6510092317) (lf 6510092317)) (node (lf 14430036163) (lf 6493884492663606050824) (lf 14430036163) (lf 14430036163)) (lf 16040681643) (lf 864776899422322716))) (node (node (node (lf 4630814725) (lf 963875882702389312) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 1117015860944044090) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 7674584207470803320854) (lf 14027432081) (lf 14027432081)) (lf 140753864720572)) (node (node (lf 1433735) (lf 1144039658134208523) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 9150611997831264501844) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 7674737338654227218470) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941)) (node (node (lf 172041) (lf 9372062967922403770396) (lf 172041) (lf 172041)) (node (lf 1581121) (lf 1103472078725873686) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3162463)) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 675614717875765256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1958063) (lf 810742494416699403))) (node (node (node (lf 1237127) (lf 1117004865827602439) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 8265096213702441074752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 891813891356016662) (lf 14698569923) (lf 14698569923)) (lf 17249067201)) (node (node (lf 5436219409) (lf 9150359765465805717532) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 9372062999808240975958) (lf 12819308695) (lf 12819308695)) (node (lf 15101304989) (lf 7453376411968333201450) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 1946378261) (lf 1116987273641410604) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 1103496269055787046) (lf 14161584323) (lf 14161584323)) (lf 13134550210374361710628) (lf 3285391)) (node (node (lf 125906229436579) (lf 8265096207105371308084) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 7010555456314998652936) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 98959939239947)))) (node (node (node (node (lf 286731) (lf 1035926879402246196) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 9150620987438333214772) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 6494019602851450667020) (lf 6375989323) (lf 6375989323)) (lf 8523817079)) (node (node (lf 81000834017446539126980612) (lf 1026938371845161046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 9150620994035402981440) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 7674737332057157451802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178765)) (node (node (lf 1220629) (lf 7822284264148849655836) (lf 1220629) (lf 1220629)) (node (lf 2039993) (lf 1103463281693196296) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 999907981276201030) (lf 123710025195679) (lf 123710025195679)) (lf 3227973)) (node (node (lf 6375858207) (lf 8412670155297269645356) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 1103503967650562116) (lf 13758931077) (lf 13758931077)) (lf 135805189808295) (lf 3359103))) (node (node (node (lf 1335443) (lf 123154362794042) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1008922871206674490) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 675621314945531924) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 206716307161192)) (node (node (lf 647199) (lf 1035951066443415559) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 9371954907919625748556) (lf 12953460881) (lf 12953460881)) (node (lf 16711950551) (lf 828755801064947750) (lf 16711950551) (lf 16711950551)) (lf 3244315)) (node (node (lf 7822230220957683957892) (lf 8412679153700431380508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864795044384964764) (lf 1103464381473275916) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9371954918371161129118) (lf 999907975907491910) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391829)) (node (node (lf 6510092305) (lf 9371972904725949218860) (lf 6510092305) (lf 6510092305)) (node (lf 8486466157489704943750) (lf 7305577260705321746440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15168258218) (lf 963856091224653852))) (node (node (node (lf 11074117765) (lf 1026926277217255488) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 1117019159478976570) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 7674593214670058078230) (lf 1728595) (lf 1728595)) (lf 1720444884563640382)) (node (node (lf 1695919) (lf 1117019160754192486) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 8265123247394833252438) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 999890383721447462) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 7822230229749414133804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 1103496267982045206) (lf 869299194305118384) (lf 869299194305118384)) (lf 15369789603) (lf 3408225)) (node (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 828752500516749320) (lf 13758980291) (lf 13758980291)) (lf 17114718439) (lf 918828891043889196))) (node (node (node (lf 1188959098322862084) (lf 963886877550231636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 9371900858127027437632) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 855766399552307222) (lf 46734814781461) (lf 46734814781461)) (lf 2105537)) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 11879456905) (lf 11879456905)) (node (lf 12819259543) (lf 9371954915616207143002) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 8191291210914331230250) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 86322065875085) (lf 8043645201829859950636) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 134702523875376) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436) (lf 3359091)) (node (node (lf 12148056197) (lf 9371900851529957670964) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849541) (lf 792708308187611144) (lf 121509793849541) (lf 121509793849541)) (lf 2023669) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 954868679756480570) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 101164465848332) (lf 7449862223) (lf 7449862223)) (lf 8523800663)) (node (node (lf 112711552868493) (lf 1144031962157006934) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 9150539935839179931724) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134423) (lf 7010555471708161441828) (lf 14430134423) (lf 14430134423)) (lf 3326221)) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 1103473177297993736) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 1071971072872398928) (lf 140202833862863) (lf 140202833862863)) (lf 3227975)) (node (node (lf 12819095703) (lf 8043744281021662281772) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 134703462809670) (lf 125908377247941) (lf 125908377247941)) (lf 1108012517094375590) (lf 3506559))) (node (node (node (lf 1089541) (lf 136348502523962) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 981902372551442490) (lf 11745468587) (lf 11745468587)) (node (lf 14027448525) (lf 101165002719252) (lf 14027448525) (lf 14027448525)) (lf 16712130745)) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 3557187603) (lf 9371981929517390020684) (lf 3557187603) (lf 3557187603)) (node (lf 2040021) (lf 882806693175001126) (lf 2040021) (lf 2040021)) (lf 3391773)) (node (node (lf 10256777031044682629126) (lf 9150566931048665137180) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732696719070832476190) (lf 1103472078591655956) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6510338129) (lf 1071978764487688286) (lf 6510338129) (lf 6510338129)) (lf 3359063)) (node (node (lf 2885984291) (lf 918833285130829876) (lf 2885984291) (lf 2885984291)) (node (lf 1630345) (lf 6124994647185017716744) (lf 1630345) (lf 1630345)) (lf 630829) (lf 1026906486276390940))) (node (node (node (lf 13221798021) (lf 1116998268757737483) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 8043699256020504772672) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 7453250300183650320406) (lf 5839151123) (lf 5839151123)) (lf 140203773386943)) (node (node (lf 139277) (lf 1144050653250650123) (lf 139277) (lf 139277)) (node (lf 9002857885867424759972) (lf 8412724221582542372950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 990912328639266970) (lf 7674638261661448142890) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195179)) (node (node (lf 120407060603027) (lf 9150395803058917769260) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231119024) (lf 1103473179177041956) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859779) (lf 3391845)) (node (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 8191093033839028895752) (lf 14698504387) (lf 14698504387)) (lf 16040730801) (lf 981879282806915079))) (node (node (node (lf 106507) (lf 1008922874092453972) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 9371909865326282195008) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 8191246163922941165590) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 1812111379) (lf 8486313007608072929308) (lf 1812111379) (lf 1812111379)) (node (lf 16577257623) (lf 9371981937213971415130) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701903) (lf 7305766433879904206896) (lf 69825498701903) (lf 69825498701903)) (lf 3211583)) (node (node (lf 990895282651873428) (lf 9150449846254446313516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 134702926594110) (lf 1613893) (lf 1613893)) (lf 61029942616103) (lf 3506547)) (node (node (lf 125906229502117) (lf 8486466143189543338036) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301325) (lf 855758702970912776) (lf 121510062301325) (lf 121510062301325)) (lf 2023651) (lf 954862086109429812)))) (node (node (node (node (lf 1335429) (lf 1144013270727770164) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 954875276826345530) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 891789699013197836) (lf 16040730831) (lf 16040730831)) (lf 2040055)) (node (node (lf 112711552966797) (lf 1026940568519524363) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460911) (lf 9150548943038434689100) (lf 12953460911) (lf 12953460911)) (node (lf 16577650887) (lf 7674701308757696561188) (lf 16577650887) (lf 16577650887)) (lf 3260687)) (node (node (lf 99516339626117) (lf 8412634117704157593628) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814563866) (lf 1103486371437723656) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099679) (lf 7453376422963449479230) (lf 122610245099679) (lf 122610245099679)) (lf 3195211)) (node (node (lf 532511) (lf 8265123224305089069100) (lf 532511) (lf 532511)) (node (lf 56630687948871) (lf 1103512764549021776) (lf 56630687948871) (lf 56630687948871)) (lf 197920146923622) (lf 126452897726475))) (node (node (node (lf 1409392645) (lf 918839886160166976) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1026940568519524410) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 6493992586751244533782) (lf 15101206733) (lf 15101206733)) (lf 2105533)) (node (node (lf 1302667) (lf 1117018059967332359) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 8412724220483030745172) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 999900283486847014) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 963857191810515078) (lf 9150611967044938924060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200686117023) (lf 1103492969312894996) (lf 140200686117023) (lf 140200686117023)) (lf 15101305041) (lf 3391835)) (node (node (lf 11208532131) (lf 1026919677798334516) (lf 11208532131) (lf 11208532131)) (node (lf 114362498449544) (lf 7010438362724686807048) (lf 114362498449544) (lf 114362498449544)) (lf 1648378493358686254) (lf 1116978477548142603))) (node (node (node (lf 188423) (lf 1008918475777507404) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 9150503900445091135552) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 7453277321781414592534) (lf 14295916691) (lf 14295916691)) (lf 1153061708313116862)) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 9150611998930776129622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832853197) (lf 7231979454286396899370) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 981871590655615114) (lf 963864884029112364) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 1103512761596231716) (lf 5033730115) (lf 5033730115)) (lf 55531981545509) (lf 3211625)) (node (node (lf 11611185315) (lf 8412634130898297126964) (lf 11611185315) (lf 11611185315)) (node (lf 5436448843) (lf 7231889363602151653384) (lf 5436448843) (lf 5436448843)) (lf 140753461969072) (lf 1035922479140667403))) (node (node (node (lf 1155211) (lf 1035944469373550603) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 9371927879724791709760) (lf 11879702699) (lf 11879702699)) (node (lf 14832803989) (lf 8191264178321450680342) (lf 14832803989) (lf 14832803989)) (lf 3449251)) (node (node (lf 10403094675) (lf 918820090991296540) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 9371972933313251541088) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451407) (lf 7453376415266868084784) (lf 69825364451407) (lf 69825364451407)) (lf 3350935)) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 134705074077790) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029808136231) (lf 3424633)) (node (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 828744804203675660) (lf 990904631520952460) (lf 990904631520952460)) (lf 1859763) (lf 981883680853491723))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285319) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9371954894725486215220) (lf 1368227) (lf 1368227)) (node (lf 6376005711) (lf 7305604284502109274124) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 42334217805837) (lf 981902375839809622) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 8486529200181396406336) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 7305703371390492999706) (lf 47834326425623) (lf 47834326425623)) (lf 3227913)) (node (node (lf 14161207443) (lf 1026906483658801180) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 9372063007504822370404) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 936856486981271620) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 2080595991) (lf 9371864818334892130348) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1103503967247908926) (lf 125907840311491) (lf 125907840311491)) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 1204363) (lf 116553870163979) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 1117004865827602490) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040714439) (lf 7305586274501646270484) (lf 16040714439) (lf 16040714439)) (lf 2023655)) (node (node (lf 7527046286980775231620) (lf 1026943869403299936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460881) (lf 8412724216084984234060) (lf 12953460881) (lf 12953460881)) (node (lf 1761493) (lf 891802893152731172) (lf 1761493) (lf 1761493)) (lf 3408153)) (node (node (lf 954848892909928580) (lf 8486457122796149047324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058221) (lf 1103503963624030216) (lf 12685058221) (lf 12685058221)) (node (lf 9371954918371161194702) (lf 8191264204709729747014) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3260753)) (node (node (lf 532497) (lf 9150593961442522431532) (lf 532497) (lf 532497)) (node (lf 15503777987) (lf 828739306377019400) (lf 15503777987) (lf 15503777987)) (lf 15973761226) (lf 918820095219302428))) (node (node (node (lf 9463472261) (lf 981890280943468608) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 1144037459110920250) (lf 3020251173) (lf 3020251173)) (node (lf 1843409) (lf 828753600967917590) (lf 1843409) (lf 1843409)) (lf 2089087)) (node (node (lf 1695879) (lf 1144039659006836836) (lf 1695879) (lf 1695879)) (node (lf 169328347856932) (lf 9371972926716181774420) (lf 169328347856932) (lf 169328347856932)) (node (lf 12765570287405265141786) (lf 8191246172719034187814) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162407)) (node (node (lf 153933104447496) (lf 810742494819418156) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592305) (lf 1103473178237517846) (lf 4362592305) (lf 4362592305)) (lf 15504023779) (lf 3277151)) (node (node (lf 12013854883) (lf 7896071253637961613364) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8781325793804024987656) (lf 120410416455883) (lf 120410416455883)) (lf 17114718439) (lf 94561892663307))) (node (node (node (lf 1368199) (lf 1117004865827602443) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8412670166292385923136) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 909828289865531414) (lf 14698569875) (lf 14698569875)) (lf 2105593)) (node (node (lf 9731940489) (lf 9371720694350722990108) (lf 9731940489) (lf 9731940489)) (node (lf 12416508055) (lf 8412724223781565628506) (lf 12416508055) (lf 12416508055)) (node (lf 14832804045) (lf 7674737340853250474026) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 1946378253) (lf 7527136367765052981292) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 134701315325990) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3309935)) (node (node (lf 12148121765) (lf 8412670159695316156468) (lf 12148121765) (lf 12148121765)) (node (lf 5436448781) (lf 7231916385199915925512) (lf 5436448781) (lf 5436448781)) (lf 811059) (lf 98965375107124)))) (node (node (node (node (lf 548875) (lf 1035926877187244043) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 9371981916323250487348) (lf 12416508069) (lf 12416508069)) (node (lf 7449731147) (lf 7010528436916257636364) (lf 7449731147) (lf 7449731147)) (lf 8121147495)) (node (node (lf 81000834017453136398098442) (lf 1035945571099918422) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416622125) (lf 9372062987713613070400) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419007622332438) (lf 828753601907441700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195149)) (node (node (lf 3557007381) (lf 7896071240443822080028) (lf 3557007381) (lf 3557007381)) (node (lf 12953526453) (lf 1103464381204840456) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162959) (lf 108864000032838) (lf 123710025162959) (lf 123710025162959)) (lf 3342661)) (node (node (lf 10671579287) (lf 8486457131592242069548) (lf 10671579287) (lf 10671579287)) (node (lf 15369674949) (lf 1103492972668338246) (lf 15369674949) (lf 15369674949)) (lf 1108016365720846534) (lf 3383707))) (node (node (node (lf 1597587) (lf 123154631229498) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1026937269984591930) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010252525584) (lf 7305604288900155785236) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 206716307161192)) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 9150611993433217990732) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 828759099599880230) (lf 2040023) (lf 2040023)) (lf 3277083)) (node (node (lf 954862087519248516) (lf 8486466129995403804700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 8781650087062056714310) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424597)) (node (node (lf 10625756967207314882576) (lf 9150620983040286703660) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1630405) (lf 8191020976244990836744) (lf 1630405) (lf 1630405)) (lf 130857051963562) (lf 981870490002604060))) (node (node (node (lf 13221601413) (lf 1035933476472012864) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 1144040757645852730) (lf 103915728511147) (lf 103915728511147)) (node (lf 5839167571) (lf 8191102048734865047574) (lf 5839167571) (lf 5839167571)) (lf 1720444884563509310)) (node (node (lf 7600842271574581133446) (lf 1144040757645852683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973740181) (lf 8412697199984778100822) (lf 101716973740181) (lf 101716973740181)) (node (lf 999920078253867210) (lf 8781650069469870669862) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 7896017206044386557996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545776) (lf 1103503964563554326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1892579) (lf 3440993)) (node (node (lf 8338730055520019054755) (lf 8486367063997741006900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 7231862342004387381256) (lf 14698520779) (lf 14698520779)) (lf 17114718415) (lf 918828887084204043))) (node (node (node (lf 1122437) (lf 1008922871206674439) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 8412679173491640680512) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647172) (lf 7674728322658879438870) (lf 186922681647172) (lf 186922681647172)) (lf 17248821441)) (node (node (lf 14026940553) (lf 8043591149838238384156) (lf 14026940553) (lf 14026940553)) (node (lf 12013854871) (lf 9150612001129799385178) (lf 12013854871) (lf 12013854871)) (node (lf 53332690034775) (lf 891813893100847152) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 121506572181645) (lf 8265006130714777223212) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1103489672657010736) (lf 14161633475) (lf 14161633475)) (lf 134155788124324) (lf 3391859)) (node (node (lf 15369412773) (lf 8043744285419708792884) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 882806691161735176) (lf 112713566560397) (lf 112713566560397)) (lf 2007267) (lf 864790093830291508)))) (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 963875879145439290) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 7305766414088694906892) (lf 14027448523) (lf 14027448523)) (lf 7986798679)) (node (node (lf 95118293049477) (lf 1008926172358901850) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 9371900864724097204300) (lf 11879702701) (lf 11879702701)) (node (lf 14967038151) (lf 7674638258362913259556) (lf 14967038151) (lf 14967038151)) (lf 3162383)) (node (node (lf 99516339626131) (lf 9371810766343270563868) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 1103475376321282056) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 122058139566174) (lf 140202833862815) (lf 140202833862815)) (lf 3293511)) (node (node (lf 14966579351) (lf 8412679162496524402732) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 1103512763877933126) (lf 125907840311429) (lf 125907840311429)) (lf 1108016365720617126) (lf 3539327))) (node (node (node (lf 872488965) (lf 136347495383051) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 1008923970718318650) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573325) (lf 7453376399873705295892) (lf 123709085573325) (lf 123709085573325)) (lf 1153058410315284664)) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 9372062994310682837068) (lf 3959840803) (lf 3959840803)) (node (lf 2040033) (lf 891813892429758502) (lf 2040033) (lf 2040033)) (lf 3440925)) (node (node (lf 10671546515) (lf 8412724189696705167388) (lf 10671546515) (lf 10671546515)) (node (lf 12953575599) (lf 1103473178103300116) (lf 12953575599) (lf 12953575599)) (lf 193520556818512) (lf 3424599)) (node (node (lf 3422855203) (lf 954862082686664756) (lf 3422855203) (lf 3422855203)) (node (lf 1712325) (lf 6272568599774962565128) (lf 1712325) (lf 1712325)) (lf 1957999) (lf 1035913683047514123))) (node (node (node (lf 7231862348606289805445) (lf 1144019867529101376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 8265060184905422045248) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430150867) (lf 7674611229068567592982) (lf 14430150867) (lf 14430150867)) (lf 1153061708850118878)) (node (node (lf 3288473613) (lf 6641602571436743295004) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 8486511197877514797142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999919527894007962) (lf 891813892698193962) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 120407194820755) (lf 9371756731943835041836) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620096901296) (lf 134702523777060) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1859747) (lf 3424615)) (node (node (lf 10773132750418740527108) (lf 7896125296833490157620) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 828753600028393480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17181819088) (lf 1008900883591462956))) (node (node (node (lf 221195) (lf 1026937269984591883) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8265123235300205346880) (lf 4228243495) (lf 4228243495)) (node (lf 186922681532436) (lf 891795196571336726) (lf 186922681532436) (lf 186922681532436)) (lf 3318163)) (node (node (lf 1812127763) (lf 9150395794262824747036) (lf 1812127763) (lf 1812127763)) (node (lf 855785096216887446) (lf 9372063002007264231514) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701855) (lf 7674701315354766327856) (lf 69825498701855) (lf 69825498701855)) (lf 3244351)) (node (node (lf 990895282651873420) (lf 9371810775139363586092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042086981) (lf 134703463465030) (lf 55531042086981) (lf 55531042086981)) (lf 57731273252903) (lf 3252619)) (node (node (lf 125905692565637) (lf 9371909858729212428340) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769924) (lf 7305577262904345001996) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023635) (lf 954862082686615563)))) (node (node (node (node (lf 1597573) (lf 105562176487482) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 963882476215304250) (lf 12416589961) (lf 12416589961)) (node (lf 13893198023) (lf 8781541968785162420236) (lf 13893198023) (lf 13893198023)) (lf 17114783975)) (node (node (lf 6346382602072256233604) (lf 1035947767908483083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460909) (lf 9371909871923351961676) (lf 12953460909) (lf 12953460909)) (node (lf 14430036119) (lf 7453367401470543560740) (lf 14430036119) (lf 14430036119)) (lf 3293455)) (node (node (lf 117108525670533) (lf 9150503880653881835548) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202699612367) (lf 7674737351848366751806) (lf 140202699612367) (lf 140202699612367)) (lf 3244363)) (node (node (lf 532509) (lf 9150566939844758159404) (lf 532509) (lf 532509)) (node (lf 12027664488512300269574) (lf 134705073422430) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 197920146923620) (lf 810733703893778460))) (node (node (node (lf 2483134469) (lf 954868683179196480) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 1117012562409111610) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712333) (lf 828752501456273430) (lf 1712333) (lf 1712333)) (lf 2007261)) (node (node (lf 1433739) (lf 1117018059967332363) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 8486511196778003169364) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 101166210678822) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326241)) (node (node (lf 188437) (lf 9371972895929856196636) (lf 188437) (lf 188437)) (node (lf 17114325167) (lf 1103496267847827476) (lf 17114325167) (lf 17114325167)) (lf 17248821457) (lf 3440987)) (node (node (lf 11476967587) (lf 1035926877187293236) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (lf 1958119) (lf 1116978478823964700))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 9371864829330008408128) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 7674638250666331865110) (lf 14698602707) (lf 14698602707)) (lf 17249067257)) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 5435957257) (lf 5435957257)) (node (lf 12416606375) (lf 9371972927815693402198) (lf 12416606375) (lf 12416606375)) (node (lf 14832853149) (lf 7305766430581369323562) (lf 14832853149) (lf 14832853149)) (lf 3309873)) (node (node (lf 981870491076804746) (lf 981879282807029804) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 134702523793446) (lf 5033746499) (lf 5033746499)) (lf 7047258149) (lf 3228009)) (node (node (lf 12148056227) (lf 8486421107193269551156) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 7453250292487068925960) (lf 44535388921869) (lf 44535388921869)) (lf 17181573296) (lf 1116987273641295883))) (node (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8412724209487914467392) (lf 12819243183) (lf 12819243183)) (node (lf 14295802005) (lf 936831192845123606) (lf 14295802005) (lf 14295802005)) (lf 3514795)) (node (node (lf 12013707411) (lf 954848888547131420) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 9150621011627589025888) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418639) (lf 7674737344151785357360) (lf 69825364418639) (lf 69825364418639)) (lf 3375425)) (node (node (lf 253979) (lf 8265060173910305767468) (lf 253979) (lf 253979)) (node (lf 11953940565910645915652) (lf 16443179112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 108203214782563847118798886) (lf 3449251)) (node (node (lf 1324083581831888902) (lf 9371927873127721943092) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 990906280989720716) (lf 7305586270103599759372) (lf 990906280989720716) (lf 990906280989720716)) (lf 1728691) (lf 1008905279020367879))))) (node (node (node (node (node (lf 286725) (lf 1026919677798285323) (lf 286725) (lf 286725)) (node (lf 1433767) (lf 9150611980239078457396) (lf 1433767) (lf 1433767)) (node (lf 7449747535) (lf 7453178237092054122508) (lf 7449747535) (lf 7449747535)) (lf 2007221)) (node (node (lf 80999653353768227677749252) (lf 1008923973335646294) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 9150611986836148224064) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 7674638252865355120666) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 12013756563) (lf 1144000075715264540) (lf 12013756563) (lf 12013756563)) (node (lf 1581241) (lf 9372063008604333998182) (lf 1581241) (lf 1581241)) (node (lf 123710025195727) (lf 909835988728627270) (lf 123710025195727) (lf 123710025195727)) (lf 3178821)) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 134702925938750) (lf 14295867589) (lf 14295867589)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 1335435) (lf 117656804573242) (lf 1335435) (lf 1335435)) (node (lf 101166882275464) (lf 1144026463994478650) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040845519) (lf 7674521155976508391444) (lf 16040845519) (lf 16040845519)) (lf 2023639)) (node (node (lf 385041) (lf 1026943867054456843) (lf 385041) (lf 385041)) (node (lf 1581233) (lf 8486511192379956658252) (lf 1581233) (lf 1581233)) (node (lf 16711868629) (lf 8781541981979301953572) (lf 16711868629) (lf 16711868629)) (lf 3162395)) (node (node (lf 954862087519248530) (lf 9150539909450900865052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058205) (lf 134699302060040) (lf 12685058205) (lf 12685058205)) (node (lf 8265145767599913156766) (lf 8781560015069509140550) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342673)) (node (node (lf 794641) (lf 9371954890327439704108) (lf 794641) (lf 794641)) (node (lf 15503843527) (lf 6124985639985762959368) (lf 15503843527) (lf 15503843527)) (lf 15973761194) (lf 954848891969896476))) (node (node (node (lf 10000343173) (lf 1008911878707740736) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1117018059967332410) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7231871356900223533078) (lf 15101206673) (lf 15101206673)) (lf 69826438225983)) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 169328347856916) (lf 9150621005030519259220) (lf 169328347856916) (lf 169328347856916)) (node (lf 121510733373595) (lf 8781541983078813581350) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 1269787) (lf 7084360466799689891884) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 1103475377260806166) (lf 175926223028272) (lf 175926223028272)) (lf 1876195) (lf 3318163)) (node (node (lf 15235080355) (lf 8043645206227906461748) (lf 15235080355) (lf 15235080355)) (node (lf 13893214411) (lf 6272631650169745866760) (lf 13893214411) (lf 13893214411)) (lf 17114718415) (lf 864785695515344940))) (node (node (node (lf 1630343) (lf 1117004867103031372) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 8486457142587358347328) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 936849887629803542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018049)) (node (node (lf 11879456909) (lf 810733698726395932) (lf 11879456909) (lf 11879456909)) (node (lf 16577405079) (lf 8486511200076538052698) (lf 16577405079) (lf 16577405079)) (node (lf 14832803997) (lf 891806191687614506) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 1946329101) (lf 7822284272944942678060) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 1103512761730449446) (lf 13624729795) (lf 13624729795)) (lf 134155788370116) (lf 3342703)) (node (node (lf 11611185285) (lf 8486457135990288580660) (lf 11611185285) (lf 11611185285)) (node (lf 121510062301387) (lf 7453277314084833198088) (lf 121510062301387) (lf 121510062301387)) (lf 679987) (lf 864790088797028359)))) (node (node (node (node (lf 286739) (lf 1035926879670681652) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 9372062981116543303732) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 7010555458514021908492) (lf 6375989319) (lf 6375989319)) (lf 8121147479)) (node (node (lf 95118293082253) (lf 1035945568885194763) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 8265096220299510841420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248573974) (lf 6494019616045590200356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260685)) (node (node (lf 5704491029) (lf 8043645193033766928412) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184565) (lf 1103466580228128776) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862871) (lf 1071965575314260038) (lf 140202833862871) (lf 140202833862871)) (lf 3162439)) (node (node (lf 12819095707) (lf 9150539918246993887276) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 1103496271203270726) (lf 14295801989) (lf 14295801989)) (lf 1108016365720846502) (lf 3408255))) (node (node (node (lf 1597603) (lf 125351036928011) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 1117009263874179130) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1513262256791076880) (lf 7453178241490100633620) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 25233924214)) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 9371972922318135263308) (lf 3959857203) (lf 3959857203)) (node (lf 1843413) (lf 7305703377987562766374) (lf 1843413) (lf 1843413)) (lf 3293467)) (node (node (lf 1237015) (lf 8265123215508996046876) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1103492968776024076) (lf 69823350956091) (lf 69823350956091)) (node (lf 9371950412022486253726) (lf 1071965570348154950) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490133)) (node (node (lf 1335331) (lf 9371981911925203976236) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 666607518621007880) (lf 13356277897) (lf 13356277897)) (lf 827469) (lf 1008892087498440732))) (node (node (node (lf 11074183301) (lf 1035933474257109003) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 7822338327135587500096) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 828755799991205910) (lf 6107603027) (lf 6107603027)) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 1144040758518464614) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9150566962934502342742) (lf 101716973625493) (lf 101716973625493)) (node (lf 999920078253867162) (lf 7231916403891613597738) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247)) (node (node (lf 85232590957989897477251082) (lf 8264952087519248678956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027620231151800) (lf 134700241584150) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15504007363) (lf 3490145)) (node (node (lf 1351717) (lf 9150449850652492824628) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 7453223270889304653832) (lf 120410416439491) (lf 120410416439491)) (lf 17248936145) (lf 918828891312324652))) (node (node (node (lf 1187977) (lf 1008922873824018516) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 8486466149786613104704) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647124) (lf 7453376400973216923670) (lf 186922681647124) (lf 186922681647124)) (lf 3162371)) (node (node (lf 14027202705) (lf 8264952078723155656732) (lf 14027202705) (lf 14027202705)) (node (lf 16577454247) (lf 9371972930014716657754) (lf 16577454247) (lf 16577454247)) (node (lf 69825498701915) (lf 101166881767472) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 846763051944411276) (lf 8412580083304722071596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 1103490772168654896) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3424627)) (node (node (lf 15369281669) (lf 8265105214304626065460) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849485) (lf 909828288926007304) (lf 121509793849485) (lf 121509793849485)) (lf 2007251) (lf 918833285130780683)))) (node (node (node (node (lf 1138821) (lf 1144013270459334708) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 1026926274868150330) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 7453376395475658784780) (lf 14027448519) (lf 14027448519)) (lf 17114800375)) (node (node (lf 112710479093893) (lf 1008926169741606923) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 8043744298613848326220) (lf 12953460911) (lf 12953460911)) (node (lf 16577716439) (lf 891813892295540772) (lf 16577716439) (lf 16577716439)) (lf 3211535)) (node (node (lf 117108525670547) (lf 7822338307344378200092) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 1103478674856214536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 130854232637544) (lf 122610245099727) (lf 122610245099727)) (lf 3342663)) (node (node (lf 14966841503) (lf 8486466138791496826924) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1103496271471706186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66527500755045) (lf 105562176487435))) (node (node (node (lf 2483101701) (lf 139647037456442) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 1035945568885194810) (lf 11745452195) (lf 11745452195)) (node (lf 15101206735) (lf 8781541973183208931348) (lf 15101206735) (lf 15101206735)) (lf 2105589)) (node (node (lf 1433745) (lf 1144037459715145824) (lf 1433745) (lf 1433745)) (node (lf 3959840787) (lf 8486466160781729382484) (lf 3959840787) (lf 3959840787)) (node (lf 136354475983060) (lf 909828290939273254) (lf 136354475983060) (lf 136354475983060)) (lf 3490077)) (node (node (lf 14429642899) (lf 9150593952646429409308) (lf 14429642899) (lf 14429642899)) (node (lf 12953575583) (lf 134702523645972) (lf 12953575583) (lf 12953575583)) (lf 123710025212113) (lf 3490135)) (node (node (lf 2886000675) (lf 981883680853540916) (lf 2886000675) (lf 2886000675)) (node (lf 1613961) (lf 6493929528659879837704) (lf 1613961) (lf 1613961)) (lf 69826438291535) (lf 1035913685531148316))) (node (node (node (lf 1105927) (lf 954875280517398604) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 8412634137495366893632) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 7010555464011580047382) (lf 14698586323) (lf 14698586323)) (lf 1153061708850118846)) (node (node (lf 5435957261) (lf 774704901707366428) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 9150593984532266614870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 936849888971980842) (lf 15101305051) (lf 15101305051)) (lf 3326251)) (node (node (lf 711654513434574986) (lf 918828887084318764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 1103490771363348516) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3457383)) (node (node (lf 10773348923200854310916) (lf 8043699249423435006004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 8191102041038283653128) (lf 1679437) (lf 1679437)) (lf 17181819056) (lf 1008900883859898412))) (node (node (node (lf 352267) (lf 1026937272601968724) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 14832804051) (lf 8781541974282720559126) (lf 14832804051) (lf 14832804051)) (lf 3326211)) (node (node (lf 3422773267) (lf 9371756723147742019612) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974287270054) (lf 8486529217773582450784) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 52232909938767) (lf 7453367408067613327408) (lf 52232909938767) (lf 52232909938767)) (lf 3277119)) (node (node (lf 8117414155484147122316) (lf 7822338316140471222316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412128261) (lf 134703731900490) (lf 46734412128261) (lf 46734412128261)) (lf 61029808365639) (lf 3375481)) (node (node (lf 125906229436549) (lf 8265123228703135580212) (lf 125906229436549) (lf 125906229436549)) (node (lf 936861435992506508) (lf 7453151215494289850380) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023603) (lf 954862086377865268)))) (node (node (node (node (lf 1138823) (lf 105557411708939) (lf 1138823) (lf 1138823)) (node (lf 828759099600830600) (lf 981896874993221690) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972619) (lf 909804097522712588) (lf 14966972619) (lf 14966972619)) (lf 17114783959)) (node (node (lf 7526974222789667537028) (lf 1117012562409111563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450157) (lf 8265123241897275113548) (lf 1450157) (lf 1450157)) (node (lf 16577650839) (lf 7674728330355460833316) (lf 16577650839) (lf 16577650839)) (lf 3326223)) (node (node (lf 117110136348821) (lf 9371864809538799108124) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559221) (lf 1103490769484300296) (lf 12953559221) (lf 12953559221)) (node (lf 140202699612319) (lf 8781541996272953114686) (lf 140202699612319) (lf 140202699612319)) (lf 3178833)) (node (node (lf 794653) (lf 9371927868729675431980) (lf 794653) (lf 794653)) (node (lf 12027736546106338197510) (lf 134706147213416) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040878283) (lf 810733704162213916))) (node (node (node (lf 4630618117) (lf 954868683447631936) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1026943867054456890) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 7010501420816051503126) (lf 15101206733) (lf 15101206733)) (lf 2007229)) (node (node (lf 1695883) (lf 1117018061242564708) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 9150593983432754987092) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275482) (lf 1071957877524906022) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178789)) (node (node (lf 1543675913) (lf 9150620974244193681436) (lf 1543675913) (lf 1543675913)) (node (lf 17114325151) (lf 1103503964429336596) (lf 17114325151) (lf 17114325151)) (lf 1153045214564942032) (lf 3490139)) (node (node (lf 12013838499) (lf 1144013269854797876) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 7674521149379438624776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2089199) (lf 1144000076319801372))) (node (node (node (lf 581639) (lf 1026932874555457612) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 7896161332227578953792) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 792716004769005590) (lf 14430134467) (lf 14430134467)) (lf 2105599)) (node (node (lf 401425) (lf 8264916049926136627228) (lf 401425) (lf 401425)) (node (lf 12416606359) (lf 9150621006130030886998) (lf 12416606359) (lf 12416606359)) (node (lf 15101305045) (lf 7674701312056231444522) (lf 15101305045) (lf 15101305045)) (lf 3375413)) (node (node (lf 981871590588432522) (lf 1008900880973905964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1103490771497566246) (lf 13356277955) (lf 13356277955)) (lf 57731139018789) (lf 3309929)) (node (node (lf 15369281699) (lf 9150503893848021368884) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (lf 974947) (lf 1116987274916986924))) (node (node (node (lf 1400971) (lf 1117009263874179083) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 8486511185782886891584) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 8781587010278994346006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 14161191059) (lf 963856087936090140) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 9371981940512506298464) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364418591) (lf 8781541988576371720240) (lf 69825364418591) (lf 69825364418591)) (lf 3408193)) (node (node (lf 253975) (lf 8412634126500250615852) (lf 253975) (lf 253975)) (node (lf 13758931139) (lf 134706147819630) (lf 13758931139) (lf 13758931139)) (lf 108203214755541699262988326) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 8412724202890844700724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 7674521151578461880332) (lf 1695823) (lf 1695823)) (lf 1108019663920054450) (lf 1008905281637974068))))))
set_option maxRecDepth 524288 in
private def p22110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16403541fd80ba07f2045c073011508be03b822e829b01d40a6439f80be0e7a043c073010d0f0603c83c0873b017c1ce43a180be0e820a7c075029d080602e82008267016c09943bf80f20efa044c07301110236039808c846301dc11843c380f20f0a3aec77d0edd1d563be87548e6b1df439a46b38f121aca3a8c7750eb91b0e3ba86c28e331e146f8466f8f0a19ba382c7850e311c0e38287028de31c1437846e78e0a1b9a3a7c7510e9d1cfe3a8873e8e5f1d4439746b78ea21ada3abc7690ead19de3c686768df71bec3b347618df61d82393c6fb0e4d1c3637d870c8e8f1d1c3b2475f8e8e1d7a3a2c7630e891aee3b186ba8ce71e1c33947098f0e1c22360c7870d8117a63b985e88ed71dc42f446778ed617a2009c677002519ce33980128cdf19bc0094e0180ba38026b1c07f1ac51976300865c84a301fc12843d581020f52052c07b0149028603d80a08ad3180c2b442d78c0e0b5a16cc60705b108e603f8238838701fc0e1409f80f6027a04ec07b0139028e03d80a28277018c09d456d8c0615b22b5c6030ad511fe302847e85ab181c16a42db8c0e0b6a169c60705a518d6300863482b301f40ac415780fa055a0aec07d02b9106e144841a8527154c0184171868a09ac149416f82e219040b74bf78772177236dc16502c62fda148c26b05211b4e36d86d28def13e427b86f706650eae03383aa9b4714ac29686f588ba134a32dc5bf06a7197c32d433184ea01740c3833106a6368a364c275030e0c546d1833306a71b243ba86f486970d4c31d834a932713c44c94e0d887a0fd2353c7850d4d382e016839683ff01740ff469b8832176a057c69b015d105e0778417019938260778419019937ee0338dfa9c0f0ec42ee4d8b8e1e1a0234ac0af1b161a52702c2990199380e1ae83c29c0309bc6d14dff8e221c6e3c3871a9bfb01fc13d80cc9bf7127409d4df980b202bc34a87850d0201ac0038da48e270a8c0664699815e1a5434c87850eea1a04389839d001201aa6fbc44301991a7e34f80ae9beb02bc34a87850d0201aa6f9c5330a5137c634a80ae9bdf191c1a284bb14f536966d281fe8def1bdc057476d8f121db42f44d53809e354a198c315066137b6299842e8def1a6c3b186f69bd7064c17b471780c6065424c813a8297061c03a814a8e171dd438546f98df61c5a0a5c33102961be43a386ae9b7336e405746978d2e02ba6d6c315015e36b40a54529815e10bc29486949bd30b841a8422d862a08b26f3c45109da12fa6f2c4ed15f5378e0c78de184fa0d026efc0770459377619783468dd71e243754dbd8e4e1bec34946d58daa1d1c348425780f6039c12b8dbc9bb7113c6cf467d8cfa1cba6ecc60b0c59375e3c7873b8f121cea3bdc77d0ef51a7634e80ae8e6f1cdc3a887928e571e243954dd5827a0b1a37ec2af058d1ba637e86e89ba7364c1624dd18c2613c43264dcf855e0b126e6c6e70e0a1e0c317478b8f1a1e2c6af4dc9933a13e44cc441b883603326dbc0e51b6d1b2e1578dc88407017434d86cb015e16dc1014dab845e02bc6d586d28da31e143684dcb832e0332342c7750d09372616281c70631371e3c686e89b8b364c3164dc38da61b6c1484dc1855e36566ca862c9b7f037c338468d8f0e1a326dec04b013936ee36387870da536a602e8da89b731a543c2868a9b6f01ec022809c8cf31c5c05786790d3d36d634c80ae9b671dd43894db18cea0a426d4c1b703fd19c605786950ce21b6414846db8f0e1b6a36ec081082a033233ac6750db91ab63b186ac8d8b36a43624daf8f0a1b12354c7870d511c3e3c2870e9b5b1aa46d5c7870d2d056e03e815a9b531e143404da7854e0d52366c6750d99369636680af0cea1a720afc07d02bd368e0db81fc82bf04040af4d3d9a7a18aa6d0c07d02bd35063058d409ae3197c2e28656838f35c437441c5838a071c2ff4d9f88de3676397862f0cfb19f43c04d9b8c16357c33fc67f0f1536661538d978cd617726c7c72f055e19f437282c69abf182c326467b8c56357c3bd867b0e02363a6b4cd690dd136561638d938ef21b863c486e09b0b181c6c24d918ef619ec38083468cff19fc3bb862e9b1f10a42ed8d8d85160d1a6c5c6710e3e10b26c4c44d08dd361e19386429b0b0ae416a40cb832e0d04065852c9b07042c1634d818c02199431a4d7f8bce0b1a6bec60b0c5d35ee0df80308dfb19fc37e4d798e5a11ba6bbc44f097d35d622884be9ae71e2c6b8c78d0dbd35be26d86428edf1dbc2f44d6d8886176a6b5c6b50e5b1df439647398f1a1ce26b4c78d0eed1cce3c687328dc71df43714d6785560a6c0664d658646190a6b1c28304711c1e00987070f0a19ba6b0c4db079a0fd26afc62b1abb14d43bd877d0e99159e30185668cbb197431a4d5b889a11b2128c1bd04a208e2292c3670a493566303830d063e0b4a6abc6631aab0c8432146a18ec61a820dfc1bf038217fa6a9c2cf024535462ea85dd04fe353e21380cc88cf03fc23347438f0a1d0a6a6c0f90249352e27083fc8a531e1438f4525810210741ea41f78a52032429241e383ee078c0184d4989d2351e19486429a8b13a432141c3838608e23a9c7890ea5350e2708642886f10dc223c447019935063168d3f8c9634f63bb8d3b8f1a1e2a69cc60f0c5d34de22c845b006134d627684510979) (ReplayFast.packedGroup 6 0x122a187c6b51192094444e87db109e199c19184c5119a01d403c84ab0962223c43d861309f21b34744873f02221e4c406864d061e0cb41a747db8d6a232426288cd00ea01e40d488af095612c4447887b0c2613e4366873f0f261934197883084a32cec19487db0b6216cc45c8861079a39cc70c8e9b050a094259dc4dd0d6a23243008b3a9cdf026c1314e5183d239ca59dc6650c852cbe07480a08e270f3472846b5898a233435a87791af91ad639d8e7f11721314466807500f216bc43086b51cde136c74688ae8d6b1bac73f88b90b621f6c38985af10c21cec35a807900e63a1444e8e871cfa21ec74f86430c0e2cec597880d0136044c3da4e9f8dd61314466807500ee19ac755884e9cfb39fc45c873b0b5e218435a8e7d070e11fa742c4c5119a01d403c86cd1d1621ec74f88ae9d071134395846c9cff39fc45786691d0a1de439d8e7f115e39bc30186431d0a1de4375873b1cfe22bc74188611cde1ddc69d84c5119a182c03a80790e261f6c21f853f09d6192426085b5113a0f3474d4ead88ae11fa755c8311d530cbc18d4e839d0a1de4741873b1cfe22bc73786031d393a0e37587131d0539fe73f83731c5539fe74287790e7601d435a8ea910f61cac37580771cfe11b2754c4c5119a01d403c8e7d1d16227426c838d08fd3a9e31384a09d4b189c17c4ea3863e190a16bc2b905ad3a8637686e30df93a7e3028e9d8cd2190a743c5af1d0d3a6e2d888b91d33151c2d24e87879a218235ac10b0d6a3a1c43d4e9189b60f3426646b5821601d40398e910f6a05a435a877b1d093a4608584c5119a182c08f880d0c5e1de43708e909d2f151c74ac38d0acd3a4e15682c69d231bf44184e8f8c761752746c89d1d1713bc2604e7d80ea01e422584571cf93a2603a80790d9a113c6bccd790e793a1e03a80771d0a1de4375872b08de39fe2f38e7e9d0b13146be88cc9b4f19ac6d3474d8cd6190a3a5c74b0e9a1cac3bd846f0bc218ba262c65f09893a0608e847e9ce3152c2a480309cdb11bc08581789aaf115c266479b8c06190a389c07500ee0c9473644c58b7e355c45784c510c214de21f85d4852b0a5438944c59aae22bc74085150f3601c429b84c50bd617cc32185b30fb6169c119824d088e176a262c657065a13143a086f11ce114de6ab88af0a2614543cd80710a6e176c310865704fa03341518e838b661f6a740c5bf1c9539fe18e88309cfb130c44e44c59aae22bc22284c49cf3172406644c59aae22bc73784c50a7d143e21f853e898b01d403c84eb0a12143c44e888f08a2131273bc11302d139be03a807909ae137c73b4d579aae39bc377873f1cf239ee0cf87b49cf301d403c84e709ba39da737c62100ea01dc2df8e6f0cad39de44e86cd10f539d62df86569aaf188403a807900ee39d43da88311cee22e42d785b110c21f6c2df86550cae13ac196831b0dde1cfc0d184c1109e22746ab83cd0bda169273bc8311cea1ed43018e770fb6355c0d1884e9cef188403a807900ee16cc43085470b7e169432a8e770cad39d6418862100ea01e403980771cea22e42d785b110c21f6c2df83290136195432b8643165e39de275832d079a0c6c44e86ef0e7e130273ace7510f601d403c80770c06190c1938329101a1f6c15785b3063a218437785470b7e1cfc2d286cd079a227273ac6210c0a190c19487db0b6616c443088b90726151c2df856b0cae169c14182509ce7151c2b44e6f865a39ba738c07500ee39be18d88309cdb20c44068e6b855e0c72734c29d0699399e6f3873d1ccb1dec31744478832111a366c44f0985017602e87151b661b346da800b03fd398e26d84d28ed715f43ab876a86670c541994e618d1a1c4272fcd8b00d5397601c80db00d5396e2a685a49cb3138c0bc4e57808a027a72ac51708ba1332729c18d0202055a083c10702ad394622e84d70a0a1332045c0d7007e0f8c04542938aaa0a4a6f9c03700d534c60c18df29a4734c4202840f1a4534c669884031a49161e01680fd01fe0eac2c1c5830b0e17fa6f9c4051be5393e30386429c9b139c3214e4b8c421952724c5bf0ba90da616f82e706d60da42ff4dad80ee09c46d64e47824a391619382d29c8713841fa46c58d8a07fa720c12909ce05d271fc5130cc238b271ec44f097938ee04385b3011138e636281fc9c6f0ae41694e3588460eaa719c4050e3138c60318193019938be2e886429c5b173432a4e2b8a8e159a714c5bf0b51389e27286429c4b0ca41304e2384fa065c7044e21832e353a70fc359073938762e080cc8837064c031841a9c370bc417585fe9a9f0a246a74e198a8e16aa70bc2af062d0fce1f1808882db03a40b683f3013d385631d85dc9c2700ac0fc4e11822a0774018469d8d3a1b340fe4e0f8b56151c2aa81f886bf0d7c1d54e03837e07e26f8c06b0d8a38026f6c6530681370e1ac839e9b63187c32a4da5888a17726a9c43d0bb91df6133877c87e303a41f880a08f0b36c4343436584ce1e121b1c36506c617fa0c4c1890e311e36203842c8f13198430f850f0ca91e1e133823d0f0b06cc3becdc3045d1dd617e813a8ee703e46a942fd8c4e0bda17ac2f50bee0bf23b8c68500d51dbe02e8da4840709dc101476981c610b2364c05d0d9108b603b822c8ecf03742154765880a37b23b1c0791c05105e033841680d7)) (q (ReplayFast.packedGroup 6 0x36b60c38dac866709c41994587884a161a3b4c4070ed13d8e3078f629a9f01ec6a74edf89b63b7a772c6051dc932562088c9487e7035c1f94da58cd23692116c27104593dae070876482e3037c0b8476388121d8a3a8c4010ea10bb60c882ec9e9300ec7a44f2189d23c82262c66b098937ee0808dfa9dd3198c7b547d98b661f62140c65f1dd105b6024816c83870a040e14f739ede20ba7b8c7710ec93dbe03a80771cd53db62138285019919f633e8d389ed70ce477a4f698bfa0bea7b3c427032e194c2954f658a320c227b1c44d09193d8630a860f0c262c1a7afcac706ea2ac26a7c06101ca353a7aec1b104ea07f272bc0e51cad34f60238d4c8eb7115c267412d832204b22a8c55100611d663058d3d0c911d461ad83d9077d1c3e021855f06f51666725834085db107c265852a83ff154c1e585a4838b138c1948e9c814f020403182f305da07142ff836f0061002620185750aba06c42cc875b0eb21d44360870f1b5e1c8c1cf81ff0012029c0eb85b3085914a613580e30a513d6e026809c9eb306043c54f5789ca11fa7aac5ef0bd61282236c44f08d919fe33f86489ea736443184f518b7a16427a7c4cb02b13d3626d83f89e970cbc3c5453d8d1a021a29dc53b0a793d260b380d301113d1e31382fe9e8b139422a847e8a7b14f43214f438cd214fa7a0c7110e360f0279fc1b103f93cf603380630bf217cc2504f3b8e621b9c1654f39836e1dba6d4c26f1b511e2e3c58dd89e6f008400a86070c0a04a279ac7f90dfa209a6e6cdcd0df93cce197882a9cfb008400a866b0c8639f419181229e6315142b44f058c0e3c122cac6e1059516462ca85f30b2131860a08c609e5f335411f8cec980b059c0b18c049e5b19f46ad4f2b8cbe190a794c65f0f353c9e30586489e4b0f342d24f238cd63592790c09b07f93c1e30e8f069e3f0cbc6af4f1d86ba0efa761cec30c613c6e1858c2980c601846144f198646393278bc6810e1e0e7278ace6101113c4e30d8ee09a67044423a4ccd865a0bfa614cbc11752018c0308bb9827a2ee2611c021002a04941938128978305040a18c228187197425684b301860304062852d004200545d6830502512eb6031806118522f0409e8bac9853018c0a081431851030e32e80c297af01845eb81411899332e6958ccb198a15c46664d2b9a6634ac2b98d2c9a6715d42bd8d329e23019c68540c381860304032806305ea186c76783409e1f1c0c3ca473586521cd232ec30b0cb92eae5d58575175d3c360d4884c9e17221c784c1a910813c1e03380650b8a1652782c3271a893c0e26e86429e03019403182b905f53bfe03380650a8a164a32ec6170cb93bf6032806306720bd277dc1111b1137ee0c68dfa8ee31dc4391471d8e161c7277cc65f1c5916362a6858c9def0d841ea4ef58c42195a0c2c18501ea04ca779c36f0bfd3bc626585249ddf05ac09643c589b60f1472a4eed9dda043408889229ddb23c408789e49dd73bac3ce81110f4d3bae087810d0fe53ba62e2861d0ca93b9e306862a9dcb1154757c6270bfd35563368d548bc317842f18eae9dc7138c29f4e8d8c420ce47464ee186263b3a76fc3cd07f53b762a285669db713bc25e4ed98652026c12f439181220fe21c1c383072200c2705c0191c151b16362806a9daf3364609823f19dd3b560878d889ae318746b84ed38b6222fa768c08100fa13742684ecf8cce18d275bc4e11d6d17a62f4872f08d93b362d888a89d7f139c1918ebe9d9713a41fc485f8b66217a764c5b50c953b1e2de85d69d8b020403f8e189d871de437086fc9d831f643e74ebf8c0a1d323ecc08100fe1f6275ecdcd058d1f662d78e190fb13aee0f4825c9d6b0c8c03d807d1d693ae63bc86e11b9d3ade040807b087e0fe275ac4e302e9217e040807f0b62217a74dc44f08dd1fde040807d09b23a6a3cfc79f021e04343fb479f8f3e04443d44eb38dca1cbc6c44eb1889e0444757c46f1d570b1c751c6e70e61390603d8025002e01f4720816e9d3f01ec03f825e9d37115c2694e8d8cc6196273fc3251cfd3a16190807b00fe3a1242fce1910bd3a1e040807f1c513a1614e825e9cff07941304e7d8c0e3a8a73dc4ef097d1d763ae8790898b0c842624ddf8b7e176a33cc6790739375e30f86589ad7013405041c98392072c2ff4c958af60e8259dc07908161c620eac1b103a9233606d80dd1929232602488b981ce093c05048af8c22192a44ec27b049606f411c488f960616c44d6478b8f161dda43dcdd7097d1bee25d83be8daf1bec36b4861809e04a2347c6ad0d1e0222427c6730d0520c602980308fb7153c369c6250bfd0a3e133828f0da6377a3dac267036608f4117473d882215c41cf470185720c9c16a46e38dc61c0239ac4e9013605e235ac44d1ba211bc3968790898b0a741aa44b189be190a255c60b1bb50c2622e84ce825b03ec0ab4127825a006409342518612094443d430f8712159a128c2510f6a1ad4464807500e60c3c45784ab111e043c22681691ad611ba187c2511cf50c2612887b50d6a2324258819f115d0946128889d0d6a232426288cd00ea01e43ed884f0646199c18788af1d161cfc3c9873510f6129c4478dd1065a0c241a74735898a2334277807900ea3a2c39e87350d6a23242278e89106212b44474831898a2334309880d827a) (q (ReplayFast.packedGroup 6 0x216c6ad838710dd4336443856706e60e346ad886ea197019c03285911e0e16d445b8d41065a4116033806500c6189482285fb05fd432603380650b210cce0c383329a4713ac6915041863e4102706c4e51c19431e3368ee29a9f065c6a74bb989ae2ee2823c4dd208d42de33084d7216d3aae77d82af1d55431608686fca18711440a484bea18340bc6b850bf8ace3fe41c150bd82261bf285dc2af1cf3043475e45c78b8e39e27dec27d1f7942e633084b0a16f142429f50b580fa01ec0ba43fb80f602041fd50b380fa020426950b185f2083417f4f93a0ce3e4a1cac395202542be3018f22a15b0394050505189ba4142855c2f5041615a4854c5fb0be60be2853c205039939661918e58a14b065c1a05051a0a2134c72a81910199411631285928a97152c0f0856895d305e40ba80fb10c12b5e0288128959f2b5c5678ae888bf117c1b8501d8c4e40727b0cf612089428e4f1846d13ed4276193817902ea045484e4f9b865e3e6c6e74bc18b8642442ed4bb98a0a0c225d4cbc117722ea2850c5bd0b4d178e2f1864ca13f08f470b509d80fa00c284dc63b02f142160409084a1330cbc18c5097a0ce3aba84ac4190a59411e0a990469d5f117475750939b461342848c27b04fe169a847c5471e6216f4846c89d0b4d422e13d8238a1130cb46a05087831a04ea1f9c03f07e542161b080309a47102c691436d86da0f52841c2fb05ee064c09d50218c0641f43018f932041110605a8440a1030cb475249fd93fa134a6b9cd731b9d41fe2a38e990b5606f4839507d85723aba3bac77505e941ee0a884cea0f341cc74c4a2f94d20cbc517507785f641d608285fe9f27189c7c950738b5641c62e18238857b045401842bb85760af40185067857e419a1f8c04d07e141be16f85fea0db127c24985fea0d7117482850699ad218c2833c2c1006134fe3058d3e8c9f1924327861114960cbc545467f8c1619fa567c4f1159d419645b88a109da224a831c38320c3189c23082c10bfd417e2718e9c9e8f3d9c29581f7032a3d1a457c64f115e2bc42778afca0bb28c46e789ea9d97026c765505b8bfa0bda82cc32f062d415e09c8ea6a0ab03f407f85fea0a70b0417b505189ba1332827cdcf065e071a826c82b09e2209a825ceb91bb1321e67a8315190d41260478174a08f119426750458c1a2b82821c4e31aa933363098ccca0830c346d34fd18c161e3c7e8503f8c261cdc324503d89d63b8a297c71b0e41110605c852e886b110421a80cca077158423650398b5e275a81bc5af130915463358d6706a9153e31185ff0a9e1542706c3871c1933363998d3b08a213e4245864d025e333239bc737091540d607086949b3310f46cc50339ba239967328790a06307740f58030874b1894104854f074a164a3edc45f0fb536f66de842aa05f197c2e282810bae388c2ea47058e0a1a2a816c2a9089217623a2c0af0e8a140243dc61308a213e443d864ca057051c0b9499389de264a6fbc4331bed40a62ee821907753aae0888eaaa04f05cc0ba9025809204a27f1c5670ad20ed47f15023817214b269fcd3f0c5d399e3078e66a043117c0f1501f88be0e8c1b8501d88be17fa80dc3830acd3f6e0888fdaa03310a42758534a02f044474d5015897e13ac32c4d5d9aba18ba369c6030a8a1b4a73dc44f1cf5404e0f7856c93fb107c29649ed93da27f427689f493db13c427789ec9f5337647d450118172149a0bbc07d00f605da807c371006140362d085fea017182c75e50098c4a08242a2858e9b07112c2f38d82a00f13c43ac5005871a3b726c1cd8308fd400e6db83baa00304341654d939b260b2a7ffc3930acd3ed62778fb49ffb0124073809c95af13e42778ad69ff713e45694ff98a96077c2b44f958c5e073c7ca4ab38c1618345594ff780920ff27facd910c593fce2da828b0bb53fc66ae8dd89a6b34d43154fef822211ba7f6c29f1b493fae21e8f209fd304447cc4fe78b6a176238ac75f0e293f9627886489fc7085c2ee4f3b839e0dcc79d4fe1855217726c6c32d1b193f7e53285b112cd3f7631282fa9faf19947eb4fdb9d563bea702c2a91c093f6621e85d49faf186c18586349fab10a42da85da814b012c0524fd385161762779c36d1de53f4676485d49f9f1084066409f8096027a7e6c4130ce13f2e145825a9dcf165c7734fc982263e662f08f989f8f105421085da9f8b35fc2394fc3853e17727e0c3751ab53efe305861116053ef614485da9f77187c2ff4d358ef21cec69a4fb99f2a18ba6c9cd930c613ede0cf89109f6b13c45664e658c1639927d9c30705e93ec6129824f043d3ebe0a48e6a9f5b063c1a04fab805a00740944e6d81360ca473686309f533b9c5064fa788be00c27d2c29f04c512ae08584aa9cdb13a43bc872b1cd93e8e14a85da9f43044c7ce41c7838e385a7cfc32f1bb235a470b4f9d8dfa364c6ec436f86de0d842b34f9b9ae6192a7ccc62f1eeb1de4370872b1ee93e5e6e986309f2b16543bc4f9388c217fa7c8c7310e060d1a7c7c461026e3a9a7c6c4ef0f153e2e07186949f0711347c14f89821e376a6cfc44d1b3d3e1e73581c71b9d3e161978a469f07044c6cfc60f1b3d3e061c583fc9eff10f41c483ba9efb15d43ac4f7b865e1b2a7bcc1e90ad93dde0f485689e773cec23a4f759afe11ba708c1eb1c21) (ReplayFast.packedGroup 6 0x13f405748698456385a427cfc70b821692221c4431b95211e1e984cc906f0c046c2483386420a8433583509057014c84248179e5a35f23fcc57b0ae634323f0c0591be91f56204835d07391efe079817d0299072e11c81cb0b491e762a385a68f3316fc2eb475b8b7e169a30cc4d90eb515de33183230c0a39320a5c5770c3222443fc848502960314060806500c61e7433187bf0672196429382ff208a0ab4446860d1d7a39e408887ab10d613743cc47bf890a198c0108015024604a479b8f188f3b15dc785479980ca018c17f85fd109d18662bb8485036a030c27581a91d1a21022bcceb30df915de06080c50aee149c27580c3036a1e6425b84d903521fa4428881d0c1e15e41c3838d0c3220ea3ccc485060e3bf22bbc4851d1a15dc0da84ed00c601843ea8533033e06a43d1884509ba2074755883d09662144307876d0af2050c09e83b5177d1db63078dcc8af318a46e684b702163ab22bbc0c3090a15dc74688468aef15dc30781b51d1a2eb40858dcd035220722bbc1b51d1a1f52242c1b50af218a43cc8d390eee34ec24288171ba212dc0cf86050f3a139c3f0832f1e461fa2242c5790f32052c3df8577036a0314060852d090a0c1c3b64577836a0c1c3b684f10cfe16d48648f0c890b34e43bb8d3b0c1e019c032806309e2374433f832d0b6a0bfc1568d2b00ce01940318cc5189a15dc24286768f7f06d4307862900ca018c41984b705f620dc2fe82ad1b9a39e408587bf09ce20aa419cd390eee34ec03280631ba2209e19682f48f3315e43fc87990216224c3058dcd104d1e662bc80c5018214b45d686290f3212dc22b84d9109d15e62bc8891029606d47848ecf036a15e444883131e1115e641980c5018214b40da8f1b0af22eb2423c1b503522142419c1b5004200540948833096615e2419c021002a04a409184e71e6e042c0da80c311a2204441986fd0dbe34ec6e8832f1cfa2142319c2af201518662d7884a829718cc0a587ff0c2f06d442880c30c2e186442a880b89e221020a5c6330ffe052c3138840829718cc3ff814b036a13c431088548fff06a40da414b836a18cc0a586271e11052e24087ff10d218cc0da86090be617d43ea81b50c5e067c3bc86eb1b3619fc13c85b5018a191406084810a5a06a43d1814b09ce21142678147103a169c1158e6a8fff18cc0da86210ed91f560d487e88edb06a442a46338c12189c3b687d50ffe18843198881112622842288d390ef21ddc3708733091604f4405414b9a72067c3bb87330ef21b842288e67091604c409e86fd029518ce31386210faa1db42fa863309b222044498d390ef21b8442348818ffe1db403280631f660cb46cd486f8dd62162319c6270c6521a631484b690b705246f34859855e0c62427c47f070e0e3442c85af11151ffe3ea81b50eda189c2fa86210f321ffc2788d390ef21cac3708efb11021364423c80b021620ae23f8387071a21a42d788c090171bf441b47ff8c4e1db43ea8621112618242fa862f0ef21b84375904d0dfa044443588930f3213ac032806309b2133c0a3904d055e0c641968fb28fab18840da86270ff20314060852d102e13c43ea83071e211f560da86270ff2205c278876d0faa06d43fc881709e2019403180c5018214b45eb47d580ce01943d7880b0b2216d433f47af8af63df23b6c6270eda18ce25b8021002a18cc0948c288f3306d483284f109de220a3b6c4b30bd619ac78c81b5033e1ee22bcc8d109e22242246c11308e906d60da88870c4e15e424681b5094a221a246c86f0ffe3f5c7f488b2836b123445681b50ffe18942bcc3031e0106d60da8fd71166183c415813d1d7912360da8fd71166183c240806500c6018424683070606211c3ff8d390ef21e0c39587030af2165c45290cd0bf617cc17f832d068e0a2c09e8f95044515e62468fd7116634e43bc872b0dc20c1c42383030ffe06d4307848100ca018c0308579027a0cb46c982c7039e0ab411182ff053e17cc3ea90cd03a622922bcc06500c23fd4145813d0446073c6c9448d8af21234032806305ea0cb403082270516120414f87d50eda16c4452476d908e3e44866457980ca018c2fd85f305f512360328061054e089a186c2af0ced06d67eb88b30c1e019c032862f0eee34ec0da88ad0b2216d4822832d0af106d67eb8481096e22cc307862f0eee1ccc3bc872b061a06d403380630b2e15cc2ba88a518ee123424790cd08961144275859f112a136426645799e0e192c45b430d9fae22cc18690cb11590c367eb8481096e22cc307862b0ef21ddc0da830d0f3215e43d7884f06061ffc3b6882b855e20aa427c06500c60bec15686768f5f018c6348fd71166114444a84d90c1e18ac3bc86e106061ffc6c1838d10b622923ccc06700c631d2186cfd71166183c31587770e661de437081b500ce018c0308621116e0c3418187ff0f322ef424681431afd1e667eb88b3036a188445b830d060e211c2bd8f331a810c36033806500c6318c17a857b211106d6031806100ca2ecc7eb88b30c1e120425b81b518890ace26c8642836b050c032806300ce31240308bb3184211f46238359007206d43ff830d023e211c0ce87ae836b018c030806517663f5c459879900ae0c1c4238fb91d7a06940da82b3109e01aa868c65f1de9433e33582a10bad216e39583730b5e)))) (q (q (ReplayFast.packedGroup 6 0x12099c133191e09ac648413384ce09c4649400580b205ec05a80af0fc21a543508033000a00d41eb80a102662fe23b8c07902f602d45e48bc717622f445e6826700b6100407186950ce20f5c6b58ba086f705ec24a887700f20dec3b88bc917a62f1c5d88bd104ce102c02d83d91f151dc603c80390ee2233465488b11936102c13887e086f705ec021837b0ee222c406c88c580b201ac3c386811a0633d41388b3a916301e46698ceb19be036c205826b0fc11dc606e8771101d0dee02188b117c22f7c2af840107b20dea458c07902f622c402d883717c62fa413880e107b2100434a48b1976e22c45df488781b60374680487790ee010c4628837110e2f9a462c88717b922c60718786915316ac2fd81391d4a08447034877979e00e443b488781b201ac34086d10282316c3da8c5290ef036403586870cea050461d8171187d219e5f2883781be1e1a09fc49d027e2d22095c0490255203e1ec8c4690133c6c13047d98fb215cc2ba8b948fb32d9c2b88b5e8f8303747b88b3e8f6f16f444347b1924a044447947ad8222043c47b47a9839616a23cfc44f1af212f236dc52b1d7603322e2c5c30bad05de08f832709ce05da00fc7a90f62171400b807b004e007c01487a9213a13a43ec45c58f3e219c03f85c51d8a1b6a2e2c5c51e5a1eb41818d848f5b020403f807d0c82134c2fc85aa863f0c7c41b45c58b8a1eb43d447b180f601fc73f47ad80f601fc73f87d88f533b143cf886700fe1b6e40485971a56203a2e2c43d1d6e17143d6819f11311716040807b07ee0e2400b802507f2139409286390baa0dcc75b83d710ce18a403e85c50db60eb425b897f090210247a045c58b6a219c3d887a90f6e11b42e287290f8234ec38e479f8f3e12bc43b819f10ce01fc7628d2b1152165c45846db810201ec03e86db185e059c60348779d8a1e7c161807b00fa21dc0b784e7180a11f41fd87d890ef01fc69587b68f3f3b14161807b00fa005c012812902de1e7c433808100fe38a469588c50c163e647dc855d10ed231643388cf0b2e23127a0c7d506ba3d02617c08100f601f436d8c2e9c4b01ec03f8e249e37005c0138f1a9e670a9c6d247d990be1f640984f2f864e181c82f47b790ce1edc2cb87b29e5b1fdc00f807b0052009400b8027024a04a426e909c9e370a7c0fc4f19810201ec1fc4ed38cbe3f6275dc0bf0176020403e9092982300d46c580d090cf3f5c608829f1d3e3aec31d88bf0bba10f42d7886698233b147eb8ed30fbd1d8601a859d01a21d843444c05865239025d1cf2f182125fe602897e97433c645d0823d17453c6611f824317913aee03d807f1d753c46040807f0b5518762a682090b25163630e85c50b193c3631d8fc28f9b00b42318e630f9a1332785c32503ca096a6d8c5191b613c261278db69e0318dc2ee4efd853e354a77dc5211df13546064863708323542767c927022223d2759c5af156117262e485d69d1b18dc73cc4491fc139a630086071ccf04445054e4d84563f2a721c08f04c538c630283291c99382619f813a9beb181417b82fb032641dc772813a8673198c19083391cd104b6731812d0999372e7c980309b27187c29186589b03109c20f8e5a8e6f11741b641ad8a6606b2159c60505651c762778f26878311343098dd109e21cda1bdc35b07821c741bd4d7f808a42b26acc04b165d34ae2a690a09a1b0fa40248b2e999b03ec07f84ce998b139c23f4c2d860638da5fac43f1c852f5e31f863d02e52a0e2fa905a9303090c1ef813081a30344035497f97ea05946164815917e1f7c0e98814922b151c8488e0891830c8c0ba41c9839208e245bc1c91ac51f360c881568f971594468428f836608f4147476f8e1a1a4a20ec101210d01760238128802310741b383aa801b01741cf800d00221dba3e4c2671f991c1e0d4819f121912262448a83033e2452244c1a9033a24e2203c413080e14d21d3c321053a096a1d2c3cd1cc50ac618382f705f6089c19a82a51c6104c67eb898317ae25e430783a512921f343e483a712ca34e43bc87770e561ccc3e588b712fa19a4222819d11b63b8c27584af12ee1134088848b091211c475e813106b2010c2af837b05621c1a45bc3a7116d1f3e06d878500d51f2e7eb898317ae25e469c87790dc20e9463a8948874f0e944a48fd713060e9c5eb89790f9625fc2b681cf1a721de43708c748f970a9c1d289491fae260c5eb89790b2e260469c87790dc20c1c1048221039e31d21d3cfd713060e9c4c0859712fe0e344bb837317ae25e433ec67d1ab50e9e6628381071e1f2c3e786250412419c460897b199a261414085c51ae240b42c88197067a0e9a666cbd712f23f5c4c18ccd0eee34e2460c381071e1f3c3e590670c4a181422b88c0998b0dcc6628976874f0e9c0664cc597ae25e47eb89830f961f3c8608817130931d66e7895698c742ec4ab4c47880210b25ebcfd713060e944a484a51fd225da468c05303f122de0d489649167111433485d4915b043c23a43a5874a260c30d88b6874b0e944568980874b0c0c15c86070f961f3c312820905ee0bec0c983a5116640c408288c18a9a17fa459cd59116522de1828d809167088414c902f068122b62cb897f03db07b473948a5823e1c023aec75d0c99228620f83d4912b13941fe488b8c4a221e2a6858e9103) (q (ReplayFast.packedGroup 6 0x111425b4c4f8a8e0c3a096c3cd025a1194092805100923b7a623c0771b5530fe1818126987b31140a08bd4987713ac30c4c2f85724082607c51908ba3a42606c40308591dbe01f83790ede02222efc5410bbe3b242d34c0b969217e41d24c059d7235f25fdc32f1ba12fe614985aa97df126420e4551884e0a243298bef032e2fe45fd8323180a01f41838550980f047423e900e980b2fbc5fd832302f22fbc79b8e7c97f70a240cb8dec97f323041a04bef89ba138c7b347618abe1d825f6c5fb05820afc80d4be9821a04444854be788ae0f34096847e97cb0e242b64be182ae05740c884cc93cf006c0158124859f0b3c43047b18f62043c08689e697bf16fc774428f81be0d1418a828e97bb10541ea46fb88161bea1f7c3ef08063c5a5edc175009205ca5ecce5f0fa903fe07f8fa697a70c84159415981f605625e7c5bf0c3e197c32b4b01954216cc4ce4ae7959e2c02568c02f04720a140ff468f879a38a2069c03f01a60594347814c959707dc0cb8d708ad739c42b5499b8cd2350a258c669096122660f38fa48b93197c14c85c8910b42fc7fc8e710706404a289c5c31c390cf656885130c1a2b9c6b885130c1a2b9c5e7900915ca144c568833f067a22643078acb036a2f3c30485b10b5e266c54f865f1df60a546b6809c8a272b445e787890c1e182433086570caa145444288830a260cf481680cc97a30ca40b94ad1979e182c3068af30c1e2b442c8c3a9041216425e7c60d0c1616fc2de8af283cb0c940f28c2c979b00b400e81229797043c08888ee850f020403282871f9d2f2621d8d4a873309bc1cc4bc78226363c23a4bbf8b6a1e725d8c5af14412e962d78a3e97430f4c2d24b678b62269a5a4c3cd0b552cfe0f48f3086a30c8c1a84b3d8c72426a59dc0e11c650fb61f68d6a8a0714cc2814a8d8806370a542c13b0926127c83749818ca61102177c2ef1bf1162e24e80108b0b16142c585fe87871c6c1e1497f8caa17cc2d248f38e4e0e8a458c689115f1c9c7b5488781ba10143f04867890e0e82418c0dd0fc11e462c48755884a0eaa351c7270d451c66071880e8e2b1c542cd46d7820641d2362c06101d60332350c16102ad1a6e0c0826b0e31171e03b82711b690d8e1b188308b03065409d4489806e0fbe06e806a8747038c217427384e608bc36b85ba873301dc79c42ef8006002c36242e99d422162118c3291ac504ce194808f02f1027632f80cd0b8e1a6c77c4033855217740768228800b16242128005075600443504005895a12a42488589000a064c0cb83a3094a0cfc19b82e105d2063c19680b50b6a0e6403281fb075a0ecc1d88e2b013a00cc0dd820b0bba3c0431c863b119a15042cf83f504620fbc0f58d8501424274085848902661e3c3c8875510ce3efc2c08d3f160508c60e7823104be027c0b9810b05de1b8444381330f221d5445785af1f7e25fa457cd3f0596277a443c7c1059617462d789e085df1de43c781330f820bbc58081a915190bbe773862f141a178456442319162383a099c64b0c1622ba019c005032e063c174809d07660b840198228813b1354184859f0c7a3aba019c005067e065c2c483ad1c560ec41d98193094a0cdc17082e9031e0cb42da839903f6174404e801900660a7c17788cd0a82167c0998e450462042c5d442319752012444388f30462219c7df864b0f221d544bfc58112f72a140d48af691e71f0446ec5b1206d1f065048ac51f322c12099c7c105ae012409948678e5616c42d789771d3625ea3e0c12717510bbe303863f0c7a409c09387c105bb0b74433409d800a0b8417482ef032602742ff887796320fde0a08b48813b00141708193016a167c14f809d026508c63c78fd1115d04ce1fb823117de2f2c5f8813317d908c61fb823118c10fbe14f8f0a85bb16c477640058b12001400883ef0c6e174409c85890b3e004443b82dd1199233e7c28a86919b126c24885fe918b038c3be48778766162400883670176019443b82291163013c5d443ef8b12001400884a50b120014008859f07de181c248907c91532d0c1218b2a8f832cf43e08b0a87df16240028011092a0fba3dac5af13050fbe00283670b12004405d80650f6a149421e8d991dfa354c105821104260eb424e8ea50be2419c44383ef012e0cac321488787fa0154274812690ef419c75247b58f6a0a7c70347b58b120014008845d0ee23a4405a80a30f6a381a433c86711ba044446a4867821a043c4a547b58b120014008836700ca082c108821308ba1dc405d81391d4a419c1d6812700a91dc626e907a8da3197c6c940058b12109400283ab0d430dac2d5409d8ba60a7c050809d06f713a41fa42318282313c6348bfb187a2604632413397b226045d24005915218ec2e885cf0b5617ec2f981391d4a42c410a825b06f60014099888704620eb464e4231806e01ac34086d104621ed41d68ce084630eb467b413397ba08c45e74005800a04cc11883ad17b508c61d68866826701e40bd80b5006e04cc06e840100d61f843448727085a0f5c1ee823104ce09ac6068d6b19b508c61188d6b199e09c46784231981609c4607413381b200dc03582310f0e04cc1388cf484631a1c33a8cd302e2337a099c03700d61a04368817b036623143c382310322321a002c4810ee223340998005075a327a002c0790802) (ReplayFast.packedGroup 6 0x31ea0c3c18706660c5437989378d52053a497c5ff08c7119423180308a7b14f4388492581920f52490c555046a169a045ccf51cc2022a48bc07f1ed9062603a81888f0b036c3c28e5c9217281427c89ee920f3fec57d48f99ac2406474848e98c0a389a3fccd170ff232f2424c66909c210fc3dac5dd07f2039c39c47998cbe1e623d2c3030e011ce61fc8f5b07e91cc63988aad0b6626a2398c5b10f6904c62d885af0261149e6c085268e5b073c6e74383865235ec1c146bf88423bda30fc2350aaa429a2a5c6210f950e0e48e85af1ca224ea19ec32909520cf41c184ad0a96178e0d489368a9706741c144738c2213bc3264383867a12a41908383095a2a021c1c38306420cf423984ad14f111ce2a5832106520cf40cf84731225152e190832911d2405c39886e702221bf40cf88f88a8b08ac18d45198322056a260c6ed0e5a3a6a25fc1a9125d129e088861c88e7129c485433d894a0cf21f0c7b30b5e1e9219ec3e1067a068c2a588e9067a0f841948f990a3218ec2398e51124511ce37e86e70f0616bc77381a3124a2f2c48b43e191d214642a5838306520c841f086fd1f321b7c3738dc70f061294530890b14ca05247738e6b120e299a1f0c38306420ca419e88e90a32152c31d84a51f321bf436f8dc70e720abc530890b0292189c35f433d897e0cf41908383095229d42528a63089e146442481b511d2152c2a28a7f0c1a0abc37e86df0cee15047bb433d91d21464157854b07060f842398149067911ce474854b0a321bf4372872f097e12a41c18329125e1294490844f08e60dcc7bc43e191d2152c28c86fd0dbe371c39c82af09520ca431d83191aae0cb426083e1127212943138659124213ac6bb44c191d2152c28c82af07060cf619e8ebc87c323a42a585190dfa1b7c6e382af06320cb46ab86e50d6e1ce425f84a90c7605a4252861f07c21b3426085e31581187e474854b0a321bf436f8dc7055e0c641968d570e7212a4194863b094a313c5478de3089e187c80a44bf91d21464157854b09520e0c19483210c76370c53e893515ca052437e86df0e72371c18c8d57065a2bec313865909d612fc22784a51575370e2d788e90a32152c254863b0dfa1b9c3c18ee71b863bf45534dc391d2152c28c86fd0dbe371c2d784a907060ca431d8dc31ba205245e58a9e9ba3241c7354dc392322f2e2de8fd88a331294254854b11d214647cc8a2a8a3323a42a584a50a320ca47cc81a311f9146625288e90a960c8428c48e991d212a41928321179606744e44bcb833e23a61928329095223bc19088e88a97370c19283290952152c2528bcb064206a44e14dc38a960c9419484a9094a2f2c190810f11d306a44744bcb9796278a35fc859063a0cb46e186bf0981370e1de822b1c311afe27584ef0cb229aa2a5c4a506420ca45f4810d09520ca42528111035224822a2c63f0a963b742a290628cdf19bc35f81d69b5713bc6b5426f821a240a117c26f036e08ba3c9c42107a90ea63a0873f0de21e4c1d44d8f9f7a0d023d6c7ad125204344f54d01846616a24f4c137021126d63d882ca920f08ac69547b1937e241c0898a308da7076c0f380308c67043408789b48c3b363c74d45e389d6375a28ccf9914251416767810f021a27a21d4c5e321310e0e2568d7b1b86141427583290a32189c252863308ba1904859832506420ea42a583831bf2367c559862f0ef21b846f68a11218a27021c1cedd0da63bfc16083828753189c3d883a90c391ec66bd8dc30a0a13ac1948519094a18cc19283211bf234046cf8ab30f6237446f68be91b5537b66f689dd834628823d8c55d0b2e1ec47dc89dc9bdb37b46b58de29c0f0f347a64df991f62424475891f123a0abc3058d6b1d7a286c08988fa9bdb26cc6b589e09bc7247c7e48a949ba327044d989e11e96277a6e1c45d065219041848e531d4e0ec47864db193fe23c40d189ca9af718ec77e4d019dda2ab45488f9913b5146622e86410c7e18ec28c8db11af634026d5ca5d13823e745084d9f923a296c0d18aa884e309d41388caa8c6739443194d93839e3dea6bdc59f099935e63088f9a978f0dcc5e342c99d460b226b5c32f1b35340622e85191eca187c32c8fbb0f83063c0834633895212941948325064218ec25685af1a023bb46b687c11a8618cc6b54d718932394c1844d6b9ad627fa6b6c5bf1b6135ae0d489ca9aaf0cbc42c4d43950e340e0d48af89a0326ec51689051f92291a5f0cbe109a52bd65678af490cf103c43347cd8c263f921e4c3c90f9905de0bb8e4099b7336c6b84cf788123c721a4c3491bc52f4e3358bd299eb100c70f47cb8cbe39d219cc307067107060e087ca81a300d406847bf82c61efa667c629199d33c626c8d5699d7187c77d415f831a057a327cf270c9d338622e905099bf0b0483b4427884e3d1a66dcf07205d334e303907c999f182c7b047678cca3f62297c04f1af50f6620583d90a661d442978766995306f46b14c9f8bea3da225ec535097a10a41de837a854b0c8c15283548a3b147477c480d889a183c31787790eee1cac399880d1b113276309832f1bba3c3c3264c9b821640aa574cae904c5324e0c7815a9923043c6cf44b18c0a12c2287c66909c2143a647c1831eb1321e82883d1019a319628d877098c3172c72d4c5b8c420bdc70482fa98a7))) (q (ReplayFast.packedGroup 6 0xc07f454f8006153a289c0030a251b7600186dc86c7000c1b146db800620aa04ec00301391b5e0018e708dab000c36d46c18006354234ec00312291a3e00188848c8b000c67046178006425a2d6c003185d0aee00182ba886b000c21a458d8006419a2bcc0031bed14e600190308a4b000c6fe429580060a52284c0031c2113de0018e20897b000c711448b8006359a0f1c00303c5033600180cc886f000c21b4031800600c223ac0031a6d111e0898578839716fc1e6868f1e4a072c2f982830f95110e2df865f1c9510ee3038d8688630d1c115828b1db1101e236837309790e6e00183290cbe352414f8e9f1db217b42f585bf0f96213c11985db088619521ccc3bd17e90de611585a684c3026c130436d8006197c71f84471f450a4e14181cb052622da0dace29036a1d6a182c799060a1752188c0030b7e197c2ea87991d0e25fc2d28e230be61f2a182c0030c423bd4711865485df0cb418c42bd8b1a149463042938bea0db45568e2c84d315342e585ac8463000c2318847006108b62ff81d980060a4a0eac00303ba40c42a9892e836b154c450414b807a090c0d980870daa08b2062c00302360af2060c0f90275019636b813a80c30d641bc400380060a9c0328061044e0c1c00140b38cda0c8c1aa406782223732031c141027a2c2a010c6052171005626c8eac800711d425480c50042052c18280150ef21b84001813d06063cd2010c003027a11d425783050296018c010876d1045018e18280c508ea12a400a87790e56000c011c13d1b11008618187f2802b18bc69c860d1119002e07a800a801b100c1ce400b89720532001c0c100ce01940318003189206a40da800b081e100c62685391895002e032806300c2000c5d9814b0182069401081a9036a12bc0a18c21059e30e401b806b0d121c9c222842f1895000e0608305018a000c00581a9036a12a4257888d10f234e4307844d0eee1ccc7b1840f0915002e005800301820c1406281a9034a066c0da82ef095209d4134888d1b2234e2005c00301820c14062806700c601845de81a9036a12a4257888d10f234e4307844d0eee1ccc245840f00c601845868067177a000c18880c1004606a40d2819b036a00341cc84e304ea09a413b8bb517762edc5e282311c5d000e033806300c2000c5de85751785000e06081a9036a12bc254819b034a052c182806700c600840a1800309ee002c01b8015184a0b3c62040158952101a005c1b5095e12a4182831102c2018c03586830d121a34360872703b238ec00580b3002a103c1cd87af1126220c2848c80802b052c03380630042005461282cf0252310416181d4816706d425483050166019c0318015047602841eb843b080e10c463844f78c1a18bc3bb87331bb621ac1cd84f7091d0766182814b00ce018c01080150b2e15d4612812905860b3c62081b103b1101e207839b0f5e224c4418057888a42da005c06700c62ff42ba8c0080070c14060860d0c5e1e0c381800b0006001c20380570d39002e03586811b5e185c3f0800b03f9185e18280c10c1a18bc3c18703080f09d41348346860b0304203814b018a1914182861710fa04441818810860b0c140a54645860a231a30bc14b060a052c033806500c2008400a861702820c0c0948bab174d185e06081a9036a111443e80c1035206d42548891089a185418884e30c2e1ca4399848b09d63d0a30bc4a91b122242188c311095211d60da81a901810c460a5831108ea0c143dc447588ea185c18887ab1a721de439584751b121e9a30bc14b06063baa188c19d01810c161888304892f0ca412d4485865239ba0a5c48500c601840108015029604a45d4414b890a1294257814a890b03043ff866908ea30a40108015024a138c6118e4e88eb0304203c4af0ffd0c1625684b502950306060884d018b01940338f508183101c060806500c2089c14f80c500ce01943fc40c58f8e031403380610b2e212c7bf8304880f03040328063104e16d420385bf018a350442a440781820314033806500c2165c113884b053e3dfc3e383058b6620ea062c8510cca030425a86170c69030606088550cbe031442585af0b6220ec77e87c6818b030442a865f0a8e3f8a061cf250bf23a42060c305018212d4428860b0952210425a88510c5e1de4395844500ce0184257883d089a030c3f4811107760dcc23840c389c619a4303832713361e6c41d8fc110950306182806700c606d406188510182210406284eb09de211422e8ea6818b030c42881b50c160c1406088410c5e1e043a787790e561b84252883d0f2e019403180571b3619fc6ae832d04f2101c0c081a70d2a031424b881d05fe0ae43f481110df9031641e80211e7a2eb408582cf08ea15a41ba884a818306d432280c50182120427884850a5a203441e811f09e22eb2061c1b5095a202c06143058f460c1442084a918bd0c1618287790e561e8c76a883d095e317e0cf81b4860b12043228305090a12d462f4305860a317e6be8850979716942d58285850a072257ccaf90b5e2aa24f6c5af143d258651185b312c11b4619f86d0921718dc2ea448d93da242c4fb42c9891a044c1644aad8992107c1b6487b829221ea208c0bb06810e8620883a093df34dc23f47639bfe1d8a49cd01d1b951bce635834518bd0cce1998c6f081631ca199c40f0812) (q (ReplayFast.packedGroup 6 0x15cc2ba8d0e955f32d42b88cbe9523169c2d4808103b11d160288744951332346048243195529fe016801d02490b5656d8aed09f22c12169c2d305aa013c6a643c987921632526cd5702c61bf2404c07f00f6202412f4a199c4a0a5472180cc935f1e8c2ed46d7823a045c36b43ef86b20fba4d5c65f1e0912ae2558a048a43148c290498d8cbe176a4c5c65f1c6125064a0819d1f6e29f24bdc3212091140e2028502835b03840d649718cbe35b21e4c4db079102fe05c80be82631984098476d88f21db234cc05f0d3104b626d812c8f4f11743d3496f89b62f9a34dc0df0d351b060c18b3a8a07060c28141ad830606b205fc0bf0d811a76762869c92b70e1c7f54941922206a449a48998132226249ccd5b12b523060288396882302f420847db85721894181820905f6181c09b87db0a710b6e41e853905b522ae2718e5901f62302386c63b04b5004e009870d06f9229e1c68f78897b12f432a48a3871a15b243ecfb5120d21ae2cb8a0890ab0eb425041a5887a12942728387034a3832420c50b0f450b6616c81eb03ba210216cc3271c8a0b6c08d82ba818b031416c4841864e031415d82d4813f027c12d44558c0a115241dc5b510d503fe07f89a09047411c0f7481d830636fa3ffc0f90b011e6e194879a8f0f10e42ee4745a0aa0492399c09307f105e6025804f02f11b4632f86d119d6172473c80cc8e53138c3368d648b5b0a7405941ef83de077c018406780ce07b403385ad1b4a0aa422288b3003e1a3c3948669095e39cc2898217041604d464f82f5031e065c0848ee3024d196619584b08b5b16b474b80668c93180c2a390608b5b18a425b8067003e1576347802d00323fe43018547033514561da8e2a895726e419789c88877054c084409f813e097a1c2c0310dae0e142b341e383c615242d6419b8b1a1eaa033c19b00cd04c6310833f0a2a1962033c067095e04c2182cd7d0f061c0c3bc86eb065e301484f8ddc826304c42558305087514264d585b3155d10ee0338fed091e019c2718669087614247f485b312a114267f489da860b019c25581310a120c1441d45098cd23c12255c13100ce3fb444684ab0a1211c40ce8537923616cc47045098a6e16d4284885515b9123e4c585b3152111c64b785b314ad04c60338fed02621edc033848f095219a478285970aba2b8450684711591157629b85b50a131ffc33f43059cca0c12247c59700ce3fb43db848f095624e40988ccf0b2e14dc42485b5079a14244a08f8915e5142669f867f065e067443e44ab8952019a247c59700ce3fb444687b712e10c1630586690a6e10fc2da903d0c910946226830c83ab10f42728e0d070e3bf40d2c01120060ff2033c0670337197c00f85bf0609019e446825100ce066c57d8a7d03aa047c4ff84a515a634e43bc87830dd61c0c51f832f180a377470b81a50f0d0756128819b111a29f40ce89348337094444681d50352019c2ae8251111a285c2528a6d0336123c08f89ca891f13c430682af1afa208c3bc87770ae21b843998dd5091d066e4468fb680cf18a403384b681ff16cc5524067890215743068251111a03fc51f8afb1146229c53e8abb065e019c6b58d3f13fe06740cd81a50b7216dc49a874509561e9207fc55d04a2223407f81d583522a2207fc1a90c4e1834446801f142e299403389cb0c0e0c0c15c81e51f6e1e94722810b023604540ee850901fe075453b84ef0f3e0ef42a98bca83ab0ae4303862703a9157612887b7111a25ea128c597111a1edc2ae8a4114fe2bfc305832f115609446b58d3f0c5e066c0d284130f061c0c40e8ddc8abb165c3db8ba70aba29342528ccf0c5e1de442089ae8abb06a42cb888d0f6e28642ae898c974f165c3db8ba715923fa44d74ba78352182c2cb888d0f6e2864533806713192b2e2d78a9892e316c44b849af941a07942d889ae934716c44d149ef8b62265a4c6c5b1139a07944b8497f89ae190a49cc5b1131924be00c80a0911b0a9c335888d0bb9245e1c7806d0775223648b801f1119245e18382a7069524563148c52920f241c572490197b6028446048ff88ba3192463c3d5005e08e245bc3b508fd224e22b84d917c203ec2694891816a408a446c337066a10e621c844901992216741878e91070dcc6ad483d824220f2296c52d0322134a43ec8ff09f2240229bc6690a6d21e630584ef1ab921ae14585d68a23144428d8426907720ec5624855958a324449e47b78c4a08243db4851855e073c6e9484d887a17622aec55d1809212e07d815c908f13e478f4471889a04443078d390ef21cac2388fb8901b13c4406484589ce17f42c6838f1d0111c62af847090831b842ae8dce907b046401846e39b9e1b8c6ee483b9fd22822415c0f905f5209e66f9082904713c433f481d84da16c4338481184da36fa1a8c2a706a1202e04d84e902e91ffe275850e8a9f137c6aa43518cda0d42293c10d1b810a4e1408acb0a4d06d63e58655052606d222ac4550a9d148629080cc8ff3099c65547f39b4223023f4c10b0e69098619482608fc310740b9411f823e1e923e3c18f02e5028e07380a28f73073c14f84848007000c4f747af8006245a231c00308c51eae00189388a5f000c29746d380061b4a3d3c003190d1e8e0018e048f2f000c5fc476d8006301a2b5c0030ad51ca60018bec81ff) (ReplayFast.packedGroup 6 0x189415c83030412181c2a68826800b3f5c08c830303ca00cc0538004806707b40198327208204640f283030f4a30b408d811503ba0b6208cc033135607b2053c11f00670d2401981a506060794002c1ed000a087a019c1a503da181c0848119034a39cc1a48c2d0c8218ec084904103ca07b4019812d175e042c05383bd0b622b244ce879f131d04260f683490606079408482d6834b07940d2436b8cbe16fc7438579135d0d260f683418b7e3b4a17dc65f1c9106960d281ed9fae07940f642f3919e2c1216dca17147e068c48242d385e600c20f6c03303da1cc2168c5bf131907ae2d385a90aa60f52019c1e50065049628f8770806707b43db8032814f10f43da4033814e00cc6108303024a1294002c2d304162b440e182070c0e07ac15c81dd176617e4820810905a20012092c0a70606049445281a485b3301c4bb41259842029c01983030c52181c084811985a2266c25b4109887a07ac0ee82b90e0236143208e151d1e1ce4154820b12ee144c09a8c9f05ea0d2408440a786060494452803303ba30840f58bbd014e0b4c03382fb1b4a089c16c82d102320b6c1dc8fe70ea90b661db82d885f704941818c210066029c16981eb03ba410414c82a90432227417d8119180e2a4441e836a85f722942578bbd00ce0ae46c282d90c820ed474785b50eaa1fdc48a8c230a2604d417a41258606308401980a7024a0b4e0f581dd05724104303862717660bec17b8553026e104429c4125806607740f581250c5212dc629866917c222ca053c03318420b4c1818067094a029a16ccd850c822f6a053c1c3041e082c0f581dd177a029c6c28641116e3852053d041177a181c08c8c070f2e029c56742d38066082c1698e1505a2181c0f582b903ba0e5c5d985530bf2081c181885f057214e421c81370212063c75242d38c0e00cc0f582b903ba30841cb8bb30aa617e40e1820b040e0c0c820800510be0b62002c62705720b4c75290a5068212841d880050bb10e5e019820b0c52369425b43718a26169a179c46306e1049670586db072d00ce1818033024a129410fc2b91c8a30b416b8607043e10f44f386270c820bcc040859f0f561d147fb421f887a3a3a092c033185a18ec15c83031c8a07540198c2d0c8218ec15c83031c8a0b5c3038125087a354c1128ffd0c890496092821f0b3e10f4179c6410c760fe47fe8d52843f18a46298e8e824b29fc096846700ce17fc1798629096e2f9c567403386060b5c15c85870066048408c8ee510be0762019c5870c4e30b431d82b90606391416b8c212082279c53f821f0eea16642e087370b4a17e410389e7043e224c7528139026e049400b80330a25224e6c790a5000a415a39bc5a917ba3a3a2e0ccd31776169c2e087368eeb0ae472282fb1bd630122ccc64108ba081c6118d711d49161e18182d70b0e048408c85990eea0ee4112477583862a442d2c3b91849166618182d70b0e046409090411842301c0ec82b91c8a30b4320863b00ce2f04449802f040a37d42fa89151182169445083d5019216643ba491598461dd417a81951ca61862449c30305ae161c08c81212082308460381d9185a18ec5e082b91c8a019c018823911262a44460c5b5095e1d56284875910fa16c44c9450991ba14222c3cc2d0c820ae41818e4505ae308482089e714fe087c46085870032011c11282070eaa30942d385a917ba17e461190a91ca6160426747558c763a3c3aa8c288b0f0c0c16b82b91c8a30b461086292082181c092891518a603e453f89e70c76161c17d82f50be6363c4928bba8b0f29fc460863b1d1e161c6144915922a30b4320830305ae0ae47228125199a03e431d8c21208230ac17a81971b1d30ae18182d7057239140928c2d0c82333453f8e35118218ec614c3bb0426177239cc081016210f439c497783b225dc0184c258ba608a210fc1c31ac6422c10f82f498473eb485284ce97432a4403f81d9174200c2610c6210b9216fc32f8e870f960cfc21c85d486a7197c45083d506a603242cc4c0781761044788813b2151301615c82f720820b5c6f082fb043f34f410f4c018c1e183456c457d8a8615f2568c32709d242d45684bf98b7e06d42f9875b0b4a197c2df87990baa422c0178bdc950316bc4ab41b58cbe16fc0da497d833a24ea2c8c5bd0b21244e2d785b112f90e4627483cd07221e9a2f1ca810bc6244a4b2c5af0b622592489ca81122522561c38894932721f44c985af12f92fd627585b501852fb62d8899097cf36dc1db8bc8907b0e0441e4bc397e605046354baf92762cee0ce8a8695e72cec5798bae86d7174c1b583ba8db71b6c5e14be1a0520dae0088755005e0dac5dd4bdb977a11fa5e5ced108c6133a568c2d90aa625de5688bac891f123c2d785b112ed0dc61e98370924f2afc49381a314d12f162de88b29787154c5dd4bb78c0e25fa42fc85f1d810b6e3fb8bb705b52a060cf819d15012ef62fc8f1108e92eee83985a4976f00b426c83d317c1224e1e98892976b37945774bb39e221eaa5d6c3cb0b552eae1fd81d893fb27f42674ba987a2395257acb050b5e2ad2573c5b3156119161db83fc879f23fc1e78644959f2fc40a08c6889db2b3c5738af509da2b8a5d3c5b115d92cee0a1814118552bfe5ff8c55047e3172579c13d17850f3e1e780cc959337244d84aaf955e))))) (q (q (q (ReplayFast.packedGroup 6 0x3682159c5b112b10a6e0a48e7a84bb19ac190824c84b335045fa878a84ab0f3426d8ebb08ba0f1437a8e91032209541fc80930daa144c68042558b9e34042bc404d9d6e10fc33484e1079a09346b083f9009a024c12c82550bb6302c3cb81550a25030e27580c2849b136c1e68d6f0bde17b42668e631e4a06442e185130af21cca0eec09907163b7a0dac5b506f104260278e13024500860028e73004204244ed81091ce60084033891b0c46288a084c0051ce60084126829b03ba019c15982db08aa111c0da83530c1e3e0c31687790dd60d9426f82bd0c4207742e4825d0f960424196886886a7008473981a315a506d673981dd00420934033829b05660b6c1a9832b036a1422223c067126a24ac49e86210b7e197c3e58655065a13ac2234455804239cc22a88f085b737643bb8d3b0a4e0b6c4dd832f0a39149e49a892b17f62412159c91114da272c50b860f21750a6e159824d0b66019c01081dd1ce60a6c32c813114122b7415ec60f0a4d0a6e03380211ce60a6c09882bc8567019c1268537056639cc010860b0c5a06743bb8d3b0ef21bac478892b120a355c4238f1f028e30ec498453780ce00840ee8e73122229b44e58a17055e183c0868d948a3b27c481989fe89bf068c51f4455834627fa1f0c7770f0634ec381864b10760d1a1b2c1a315750af622a8ac4856709342d98fed053700847398537091e25447c18994849b00141268e870da1093612682bd1ce6008414d82b300ce0d943118a4886cb019c0108e7303ba376416dc7790dc21bac52682da8567019c0108e730f6614dc19e86d105650af601081dd1ce636c414dc4a305350ace482893d065e182c7cf8e4d1fe90a6e1268e73004206744788fe9124509360028e7303ba00844e58911021a019c7618a16813b0cf41954021800a0acc0ee85af00420a6c1b283e109be027426c824d0c4214744ee86210b920af43e58109065a08ac70b86ed0ef63b9c0d18aa68a3b284452982bd0f96052452c832d10b235a4773424d94ba068c555409d853618142d781dd0a7216a428e85e10c42197c2e48e870b7e3cac3e581090caa0cfc126811901391786302833d1e55147631085af0536019c2f0825d8fee1884033865f0b9216fc3e5851d065a0cfc14a80cd0bb603a412e822b20d2385a2f0ca210cbe16fc3e5844312e20cb42758447143916a62d78a272176183c5598591153914e60338a5d142218841578f2b0f960cf41968a510c1e34e46ca877902c621ba26fc1dd121206a448c44478c1e19ea1f0c32b11ba06d631081b486cb07742d785a900430acc14d85af1ce616c41f0844709be181403381dd004214e431687790dc20d9229cc60f1d3a04c419e8a9c86cb04c48628a2680430cac0108538856716bc159806703ba06744e08a11021a3e72159c5b100ce07741b2429b800a178414d85af00ce077431d82b303ca293c0d18a8e85670acc4e0463b8b62019c4848919123e23ec47586210cbe0abc2df87cb0c623e5c32a832d0ef21e040e884eb1ea61bac3a78535118a385a2f0c29b0b5e019c0ee85b11bb21de437586e106ca18ec1598a4d1f92286a159c1a313b10a6e2d78e7305360aca223c36d0b490ace2d883e1088e17841b641318cd2188409885bf1d0e0aca2f0c0670cd2079454a88570bc10db63f8836d13c1111e4a4850912ae123c22385bf0f1225e21f0c3e1123e236c1b6c621026219841b6464182260b2c2b08fc48537019c6ec87790dd61b842d885af03ba0d947f6829a8c77293c4e08fa114210a6e2d88965053625221b2cdd90f061c0c3bc86e1121223ec4758ddd1f3e373c06f83648c47043476141b58cbe06d22f0c62102620db62df82b38b920db432a41b58c0a0acc0da410982121d6a2e8c1a9155516a64e089d906e3068c475429b949a255a141c0c705060dc20eec29b0b5239cc0ee891b1e66067c55245a98b0e3ccc73981dd0b6614dc0cf89a085bb00142d241dd80ce161c0ee8e730a1107760ee85b105ba161e18384c485bb182c2d441dd83ba001479985d1000a37643bb85af0b4a34ec33582a713b22f4c2c341dd85ba0c1c03380051ce613140ee42dd860e019c73985e1000a049c16e45e1800a3ccc2d789d9033e23aa2e0c9ff033e23c2293c93d0a4e29222d4c5af18c6236a16eceed1865077616e81dd091d16962d885af12910f3e2de90ce805300a41e7459989ba2f2a291c5531759144608b876c83ab12940ea44c1800a380a208c0e11a610cee29185108463104411842ab82261302069c17d01a50a6e33183110f3216fc150829b0556175436e833b0cae196c2f5851f17f1153e302854e8b0f275c38e8fd510f114e62d8898489432544246c5b313b5115649e81e51411104603e808109a10e5e1918f0286a716bc24785b312a23f244704349891a3c7a181c5470b561afc3ce42f58bf21b5c662422f925e08ba16cc4e306462402134d0530b020bd2117c4e311561fca10fc1950c3107b626e90ae83cb044c0eec5e11eea18aa0d2c5bf0f3904b61968e16824319b44bf411f89ae133a08dc5ff039a11d208cc0b5202104262a985bf06a638a2019ce011b7608ba002c3030572001410481090066188c17b9041023201fc04082690821046600282b90c460c0c1048fdd026e1f6c08c8cdb0ee904660908454814f03e48414033800a) (ReplayFast.packedGroup 6 0xe9204ac32904c6096c04a83f885c3163417e4273989e0c0c7154085810a292a0b4c73502161bf436f86e11b8e1bfc2188e16810b05a40428a8b05de06a457e4169935a0b844d68ae702d22c1c46583850056172411c81a482d305a4189426189e609ca0b4c085151609840b48dcf209e1b8437f835b06de2bf20b4c26105160214545832f02d2385c37586ff06b6369457e4169839e05a2130c08515160cbc1a386e30dfe073c3758e1702d308ac12289ad02d22ac42d783ec82d309840b4435b810a2a2c6ee81a3127e107c82781cf049226b4194835b156216bc7398b02883f02145458ddd05160b0c1158241135a0ca41ad825b0e5a2ac40428a8b065e282c36f86e11b8e1bfc70b8ddd048216bc4d683ed9ca22c0a1b7c24105de26b21adcddd0516202c24281471b250bbe1ad82ef010a2a2c525832f0b7e2c1a1adc2ef065a19a40428a8b14960cbc77a8b0685df0d6c3348a4b05de138c0e28f2f0f36282c581829f158e39a437e86df1b8e385c1158ed91d650bbe1ad82ef158d0d6e30281c502d10bbe49f80051416292c08990bd0dbe1b946e3872f10b2051c0a48af11772362456f4169810a2a2c0ce893e8167180c3944085862619ac1778a4b0dfa1b943a7872f02d22b1c042832301662bf480b8fef1a662bc422583731e06180c58188f91ebd02ce52582af02d22b1c0598fdb15bd02ce059808485df042c18f8e67158e05a675f808582d22ac404285b313590216525800514160abc0b48ab1127e043437e86df0dca371c35b8085028e05245788bd3158e3aac56f8bb9033e2bf2042c2ef010905a60028a4b141605a4190835b15e219ac4748ac70a4e18721adc169119609720b4c1c7111d02160b48085106626b2189c00514150b862d88b0281673ad418385ad016508561ad83df0df61c1404441fb88fa2b5a0d3c005034e2834183820d03f62744108821505c20b941b741fb9ce621aa0d3c0670c1600141838211042a08340fd862d0efe1d5c17082e5062639cc1b787eb13961f9c2be85b50b7216dc2eb85d90cd210a44e485b11fe2060c0d386470ce210e2189c005062627321b7c4370de605045f94313800a26f41978bc284ab0fb41dd41ef9a9e15420e3cec506690666188856882ab071c37e41358e561b84320411f865e165c7cf85b11a821e2c7fa80df03061f22052c3130989027e37386f11499008e28a836f00460f547158e7308420c0c44e85d88047029428a81350bb2167c2b4856700a60dcc1b785dd0cca18e42d185b51b2e385408f850d013e0014040858d0c06185c0e785390045027e28a81350bb2167c74a40238c06133c2ff84eb1122182401181751ca20282011c09f004619fc0aa402384aa16cc011415583de05540cc82ca83df25542d989e083331ec40aa905d1b9e27d433e8a0e82ab1b94373872f0f0618bc0cc8ae2814b145409a85d906de14342cf811f05da02040f7904702aa144c2b48f7700de029407841ef83de15a209ac2a71ce604d408f850d05da0dbc0408823083d09564cc89a5131e09544d8402395262ad455480231535131e4b185b31449107e14f8e73026a131c44e8603000a0cac717879c8333356c49341358a8e15a4292836f0842107c04081ef0f4604d40cc453988ca07ba292c5472119107e739841f032a085c855441f883e02043d1411f8a2a020433485dd0baa10842cf85670ad23bdc029811f09ae132c7a1411f9082047c0ef84628a3f22742eb450d8cbe196c2df841f1c5617542eb8ef70a3e1a7225ec05f00f210246da42d785ae2b5a221c50d10fa2b72188c41508860c44027804b1679110e71583b5037a227429c85d881ff244c07f4415837a08e444e85c4862306f400281f885f716fc32f8e8706221e6417d80ef082a07ac221875b0be612f43e544438a4a147c22141eb86220bec20a87990b7e2f740f5802f2115008e278844d0f9a40fc3c7872b0045038e07186710d2a08ec1eb8d7e8a1b21f45da43e787ce190a21ccc5702822f8a21bc6f3068a05045f54435979a048c2c6882a875337141654335854e0cd2169c5f505a50cd619a830706950e3e015801903f10d3e65a840f19750bd600f807b00fe339c60d824319490a961948ae8852f0e3417a8566845f0b041c740b38cda02cc152834f052e122c21b850d045e10d486340a39b6e028c0528228872b10e41d443358cd60a9c19a43859ff20e541c245398b42168c83c45378c1e183456a40a78c4a029a1d4c5130ba90a6e19784ef053605241d44527958e044c49f450781821f8219bc10d11c50cd619a83370f0d076e15f81da89b30f1c1bd44378cda02cc1a78297086e122a1a7c323066e0d3a169c5f90bfa209a10fc41d043e136208ec015023a045c0ec82d284ab22143e6424d867a095412642ab82920aac42c44d989b2141a0edc1db0c3d14767488f2516920e9444881910f5d141e22b89fc85af0ae472382d6886f141c21b90c689c3058c6f344df809e07e222ac4f92185111e1e387a8814f029c7ee43f9846a08c21c7c46113d1079e19f857880db197c2df8ddf0f9619540cb857880ab02540f3806d071e047402a43c580560afc102908286ff0f2c1bf837a86f313a404b8f8086cb0f2c0184353837e00c2118c4dd208e08c216dc3cb06fe154c80f42d981f2409a15ec6fd19362162117c2d9045e)) (q (ReplayFast.packedGroup 6 0x3024039803505d60afc15c8cb103f632cc0288cb5069e019401f8c8300fa057c729818d083a41ac0b080290dba1204037852f19722a24045403f806a32ec0c180d902ca085401f8cb680cb031c13280651b6a12046d98e1e807f02040a38cb1006a32ec02c803f00de00ee6558271007501be03982390b4608ec65f808704f236e2028c0f916ba127409d841d0176320c0b28215196e0d9c008852f0b1e32342d1814b195500fe6418cbb007a32cc028847d02520aec1ab8361073a32dc38884bb078500f61ac8c110739002e03480c11976060c0a18c31187a036402c800b031a320c03a81931962031c024807b1976060c07c82bf0572163409c812306ae05842cc800d195609c418a803b146612ec65b8367196a0d3c33c403b862a01d437b831500ea053c0c386ad110100367d882388017012403d85fb0bee030461e80f916ba019417582bf05720b84240849d19623bbc091812906ae32d41a78c830a2201d41ce8db30b8e36d465582790b4632fa000c0b100de17dc0008c0901ca2f540058161028630c415c80490869002e0008c0901ce32b40058cbb01da32e42998405001a23cc35e400d8002302401f80e7195a002c65d80ed197201bc0d6834505d632c2000c00b197603b465c8533080a033c039811908561c8438f87250d1a1aec00681ad0112000401e80350d8232345ea8219195a0a34046400d807630c400680b502c20594041403b81da32e40058cbb0a661014067803b02ce034465980b71b7a022205bc00d01da32e405c83d707ba3bdc65b400d8972003405b8c8301d6059460440eb801601bc2fe84b9016e186426a8c83001a05840588163186203f4024812b07a60aea05bc00d02c201bc05a8106801b02dc60480ed1972002c65d840500de033c299800d19620bac62280d1196604f40ac40d187c636f41f9400d801632ec0768cb90a6602dc604806f016a03440d68345195a03ac5ea8c3d020604ec24e800d196903460058cbb01da32e445786bc816f03b465c800b1976101403780cf01ca039c5ea8cad00b214cc0c1803f05d632c41a2826b035a1ae43a181890a020344641403f81ca30f2005c0ef016e01bc05a80e5181207240788cb301da32e40728c0907c603ac65680b700de00fc0c083f30d161a4c35387270ed232fc0f782eb0f822604622800b190507be037803f0bee09a205bc0ef02c203c465980ed1972033c07580e5195a30241f183f3016e1a4434986750e4e1da465f81ef052232c2078c0f1076e2f520e4c165020e320a0c0c18102fe32c41758c4481e301a4077c03f00de17ec2fb80b516ba019461e40b780de17dc2fe80b716ba08ec11f81c8807f0b5c01f8495196900fe0788cb301ca302401f80ed19720f8c2408cf50e221c6c34680ee85af12040788cb301da32e45ea8495196a00e41f741c9839232aa078c3b701e22f520accc31000a03f40fd411981da0f9465c40ef81ca30247a48c31019e02d404480ef02c2059425c808382b2320a037c06f01da32e40678083196a017c201811918120b5c1b78cb307c600fc1c28cb1197a303439187211b661c6c3468cf5151a03bc2408aaf097226021c2c0eb195a01cc0768cb9019e09ac0c0869486df0edc16bc0c100dd03be06780b51e92022467b80ee823301bc07280c081e312640a08c4481830fb45ea408381060e8c604408380de0eb4659849501da32e406783e3018232b40758bd502321e3465f80830022203c65b4083996603b465c83e3010601bc0678b5d0b0603c465b8401085614c42e5889082331c8434683af06dd03c62648aad1a960462060c0ed01060a2c1d980f080df01bc0768cb90a6632ea037ccbb00de32d41d18c0900e6017c0768cb908220e140768cb9080a00345ea80eb195a099c65583f90e461c846d9871b0b4632dc1ae83dd0faa1bec1df8487190612e40af8c44801b03b465c8405019e003439183e50855003603480ed197202d40588b5d1b6630f40a18c3101f203042408627092633d40068cb306ae014423e852f05ad0e1665f842f195a03ac5ea805f01da32e405a84311ed61c8c38f83a10e8616e42818c3d028612041c243a1816a36cc1d08867090231140a18384886301cc0768411197110be039805f01da32e413684108747039c072822681a3120420e406f997601bc1d18cb701a23024073842e81a332ec03783a3196e03445ea80eb085f32b41368267197e168c65540d181da32e420283f90e461a1406843af80d202d421743a381da32e420280b507461c8c39086850e361a341d78cad01ce03ac60483dd1e9230c4217cc3d093a03021d7c0ed197209ac1338cb1085e30242188cb301a20ebc5ea44318ea20fcc25c84bb02c2324c641442f995603b465c80e517aa1224646841f84a632a21d1c0ed1972033c21583dd1812039c1d18cac80df03b465c8cbb080a01bc60480e507f22f5402c80ed19721014067871f031230f46fd8c8287f303b465c80cf085d01be03980ed197232ec20283f900de1b021fcc0ed1972033c38f842b07c60eb4659406f80b201bc5ea40ef986232dc0b08165190603ec7a740ed81da03bc11343ed987a050c24c87ff18610e160608c3086df3d24618435b9682190a189c6031a890c0e1948dd9065e1de43c186eb0e06202c1a3828b028e151476c42fd800a2792177c15308ca) (q (ReplayFast.packedGroup 6 0x18b43bc872b0dc21d4c05d803b000a26e406081cf05960b1408985e5055a240c05b8a3f0c0607840fa8e2b0a8e2ecc05840c1800a26e405d803b01822f9421e8a3f019204d448140c98e561b8439a8f2102160dcc7e240c1944239cc5d240bb800a26e42598a430176030451f80c70ef216543db84b3148616c44af829f039e03242428bb081930a7c010843d1c1a07542ec85a30e19031e033882d1dce37645208cdb148903062598a4300ce00144dc9005114629040e7860d075102ee00289b9105a02ec51f829704dd02ee00289b90b62257c085810d120616bc39a8a20817316cc6278a20816f158c2d783731fd62882058c8831469029e7eb8a428143035c068405b9dbe115c00a805b07490236046840b0826349a046cd25081a34b2045c3451a3d02262a3830f1b4a151c76280891166159c22280230d7e135c7a182a909ed02262a38e73113a16aa041c51f0f3901be8478ec680cb258c4d8832f12e501860a38ea880bb0cbc12c405b809203ec0b5812280a3172432f85db03ce3bd2027d0a9034e0bfa023c2ef079a3d347658391012e07644bb8237169101164f8844b06e61c4c47c89fe808700bc00e81f880773f5c014cabf0076298c51580290b6a00fc2df8ac0807f0cbc69f4029957e00ec5318a2b00522624439803f1582188400289e300862aec2d785c9151e0a7c03640438f3a08ac73981cf1b9e1b7c8688dc7025900fe0338a2b065e366c0c18d3f1bb21e0c381834710da00a42098871102100ee5158029131200ec1e78abc80772afc30680670c5a1de401d86eb0dc200a44c482af1b9e073c1d3822b062e0cb441940298b622aec2a38028807700144f140298b660c3c547401382e21a6c36c400d8a5a07da005c0f903f500060058bd5001a311409e8c3107660edc02383b9196a32cc65c835908060014070803b190603d40008c0902ca0f8c06883f30052034c00985330d261e7c65687270e3100060068c45027a30c40058bd5008e0edc65983b919720ecc65a8359000a038401d8c8301ea01d4201817f00b6000401f801380162f541db8cb3077232e41d98cb506b2038465e840304323234387870b0e4610b2000ccbd00020f5c050823b0086086445c8013191a32ac1ba8377036619ba021ccad0442038c12987f88027086445c8c8d1956010c2af81b3002500fe03a8cad0442038c13582671962107c655403b81f6048c094816102d611a4604802987c61dba006c00d00162f5401483b9197100a620e84811bf60edc5f78cb5196632ec67a8db30e463daa006c00b17aa320c0068c3102c603cc1db8cb3007600941dc83b3197232f465a80e106b2011465d8029007d011665a805f080600040ca8067008a13dc3d78cb11b5a32aa022ccb5197e2abc38a873c807f00ec1d98cb500be0ee465c840301c2041401583b71966320c61880f302c605f403a8b5d197614cc0688c09007e32c40c982f11c36011465680e304ce09b465585a1197d011665d8cbd000a00941db8cb31862086413e86c5191a157c0228e571eae2f9477640458772411c662804517a218e42718635096d011610c8d7f09d22f947a18ef9120d00fe03a85291b5a32b4655827b007b093c11c403b876e32cc6418c3101e6058c0be807516ba1c5c65d83b9076632e465e8cb5069e0384299801f00be03446048045005204ec0c982d3196214a46d68cad1956086478488b9191a15ac3b884e90abe196c7a18442805303842408cf51b661c8c3b2400d80162f5407c800500ba00342528580801b002c5ea800501f2017465d861901f2002c5ea800500ba042c09784a5096612bc65e83b900ce051465c84ed0d4a14cc62d86e11d26280a005c069028630f461880f9018232ec005800d093a04ec20e80a70192320c1af8011196632dc1d884bb07b232e2006c00b00d2030465d8143186230f407c80d9196a00a4641803f001a00d4234847d0c3232cc01c8359000a048c5e680491812059410a876f07c632dc1eb8bdd197100d60028126801b00140c98161019202ec6418cbb01f203640fd8cb30072013c62d8a8305ee1dc4304861b001a3eac81284b718122f2410a83d5196d003665a8359007205840c98cb10192031c641834f1976060c06c805908d211ec0068c0902ea00f410a876f065200ec65b83d7118d00362348161032632c40638cb50306036402c8069006a120c01d800d06b200e40c98cb1019201d40c180d900b201441cf80610d0601aa030c1bd191a06bc0178359196201d4384867300c20df407b83d70ab6157c1ea88c90ed632dc656834b1bdd01463888db30e1236d4030826b07ae23246564035996a00e406c8034809f32cc1a78cb501f22d742408493093e00f46048049045900fe03480c1069e32d40a18c31187a03e406c813b090200140fd8cb3007200d672f8e1e805301a4060834f001632ec0c18143186230f407c80d9031a3bbc60486a1083a124c240818d196a03e401a8029196e00fc0fd8cb30faa0f7c78a403f8902189c03e8cb516ba00fc0df804f03c60d8c2608cb3047614f470f4029883a124c313818d00fa03e45ae8ef30a5e00a401fce4502ad00a6039841d0902063407c8059000207ec6598e1f0e2236cc3468db507e6099436e8cb8801701a40608cbb0306050c6188c3d01f2036402c800116ba17f42fb85fb0016) (ReplayFast.packedGroup 6 0x344424e836700220eb43c8856f1a0a000401c810180d61a046d78da90b46335a05ac5d3081610141ff8217016a035e2de80cd893a00441d58b9706d102d613f85d3081e10141ff8d2305ea328c05a80cd01ce306412185a319c902d611d85d3194601a405a85a319ca090c12a8c18819f31741d88c58817304040c68a85083a12745b740b180ce141203ccd150aea342a03bc5bf0cbe020a03ac2af061a17a436f85611b9d01c6058807100e71de4075407180ee01c403983870dd63dbc272873b0dc201d403c80b91b06130c41440738dd63dbc16188210b661f142d78e5102ad01c6375815900e201cc0674077800a01da039c6eb02661cec03980d7000a051206bc2c3029501ce058807900e60f3400280770292026c0338c1e80ef1bac06b807500ee1f8c754831b10320cb42a54133800a1fbc7b78820819f033c73986eb000a313c3f78f6f029d033e0ad85b102661bac067415b8e761bac06b807500f201dc43a885d0d9a226c0e5815b118501c62d780710dd616cc00287c3019f3dbc3e240718dd601c4739800502ad01c60af80050e761bac06b807100ea01dc40381450c06151c0fa81e108c61f8c7548819063a1884067415f81623fa43758159800a05620adcea9105d035e06b80710669001e183800682b320947b787f482931bac359807500e63dbc0a441579ee6201a0a5c73b0dd601d403c814502ae3dbc0a541578e761bac4128f6f0289053e3e2873b0dc201d403c81cf058a16cc2f38821098641fc1e6882882971b34414414580ea01e40a241499cee1e820a2c7f50d9a1fea06bc0d70ef203ac05840d78dd6001406b4133800a1f0a090c6e91bb902c67eb80b081af1fac7b7881e816302c442980d7033a1eea06bcfd7106a3f5c002881302421f7403a807702963e1c08581cf0e6a21942d780d682433f5c03a8077000a204c41a8f87039e074c06bce73117903260d480a6817b0fa459740b3832e1b52058c0c9096a052406483210a9e21fc05986ef106a0c8405880c90cda01d403980771ede0c6c409832d0c0e04841808e37063e212c1a682570496300a059c0b10f760324336807500f201cc35b873f1cee1b344098bb7113d02c605980c9208617b4002881301ae0cb427183230cda01c4150884f106a052c058810b017a1f1c06640b38fba0324059814e81af0d44064c0c901ae3c4c44f807500f20014409814510fe067c3dd857711a63a2c3a086f10265053e2d888bc82973a847b740c981ae22d444b84ad1112114403a8079000a130c06487410de23dbc053414582223a2206bcfd7028a22f42d887dd01ae16bc4324145828a07b43dd4145828a00144094145828a05263ee85b31b3221920a2c14517a621fa0a2c07500e639dc3588dc702673dbc41a410788b6115c22c813300aa00c206ac0051385028e2d78a50812f00144e240938b6a13ac14589210652137404a8179046100ce274837b07fa025c0494007828a0a9c3358fd7038e177400384c5054e3664051888d0772089c11481bb0386137c76b81071865001e26282a70cd6019c6778d9901460084609841501aa3b5c66c82670efa00cc00380010f9e083c5f841458646369a07ac0f501a104ee2d78aec826700bc2aa8132806b01fc01a4133846a00d2096c66b1c61024e0408364806b169c3c985aa805b00b409b83b7006a024c0338af2812712a425685e2805b189c230813710aa12941da83b7005a00d41178191004a024c28b8307091608a2049c62708c204dc42a80350a3208ba016c035063e08bc0c8802d02b6064416080250c4e145c2658093025a0332016c02d0032009401586030265024e0158e0b11a2024c7a641338aca066a096c207056100d623e80348257152422f41239bd20d5208ccb370c85041e19b895281fb268c57b40f7800a27ca07ac6fd014d03c602984c081df373c05340ed8fd23f12075c0670c610396307862b0f021d3c80384f1191e16e42db90350a69038e3078d3481c33b142ae40d79d0a097205ec0bd0505034e1948a188107020c73940d180a2161c05d40c980a2029405d40c18292029a028c0c1140202ec40180c901a2280c028806701a501462a685bd1e4a34ac119828100a20a4c151852081a7030450080c901a2280c2a685bd1e4a27dc695822b0176029c4e48a0509560c0c6ec88ef0ef20524375831a81a316f43b340c993b202ec0608a01167e0342060c0c900ce0302064c56f1fae03245018fa90f061c0c3bb8d3b140a272405d823b0ffa20042558d3f1abe0d1c2db85b91039032632e80c881a316bc4ff40c9817603244ec85af1ca227fa067c2ad0bfd03264e48a030c1a200c31687830e06031e31085c90f96363403640bb817603067eb8a028177253c06380c117be0324060894f065602ec301865f0b7e06947948e9907ce0fac168889d0ad90326060894f0b6227fc0d283111ce503064a780c7018238aa063c5b113fd03064a780bb06e6281430583930182367485140c1879a41fc73940bb8b66276205cc457002a3b7c4b7816b074902de301854703320e5c13940b1826625ec085814705d1029e05380bb007600144dc8067016228fc2d880c712be1de43a986e1018204d40e78903058a179405b40b1816202ec01d882d19b63b745228373102e164451a40b18162257c2d880b9147d02c60338a410c1a)))) (q (q (ReplayFast.packedGroup 6 0x33630580eb0eee34ec3bc86e100ce373c78f8f9f007e03340e8826081db3e640a4846b01d9056e22784ef080d056619782bc82af0dcc1cc414f8e2609320a5c5cd088d05260338e6c828b0014250413389c6351a095c19904e501e603c8000823f185412841058b6a35e2081c611036a3e6a077c0ef01a103de033875901a213bc4e3803f136d035607587790dc2035406889d1034623da06acdcf1369029606a80a515b103567eb808501d61de4370800513e6035451b86fd021604344968735159503564cb80f7014b0294537808903522b52052c0a5132e035407bc5b115b1035606a892d020600144f980f71dc217cc0828a991ffe159c2b48ab706e6073c1644105814a16cc4cb40d5814a265c07b86670646041456c831301a904164f780a5814a03da081c00513e60abc51b40f781ee0214082810315b1041604280f70b62265c19c829d15c228dc03385b1132e3e7482585af039e2a64242810d1259040e07587790dc239cc0e78dcf146d03562d98a98812b040c53280d5012a00144e181d312ce0a7c41f85c90c4216bc0368a4e820701dc04ac09512ce3f7c2a38567071216cc5274095812a073c06a4095820600ec535810509e2297c2778a6109d63f5c534883f049a008404a84dd11fe2ea414a41059fae0a7c53487b714ce29ac3088103007619fc6ae85b50852176206ac0d51fae29a206ac0eb0ef21b845098dcf01a9040e7f680891fbd040649c895881d3286c0f288fa81cb2d9c57d40d7856628b2067cecd0fad01c603880e4802701c400940cd80e2047a05ec0710d3102e60388830816b01c444340af80e21a7a055c071015d02a60388696811701c46da408180e2080a03dc0710ce101a655a8a9b15261ad4554404b833e067453a402f9842006200ec5af14a5006600c8aef003a267c2d98c4f1545007600c8e5115dd006600e801914f500762d78d991545006600c85af1545006600c81a915d5006633485b11dfa267a005c08b010202ac00585d30816103c11d84eb003a0ec42d1801916d22dbc025823d02962d5a00cc40f09d6102c00e83b1005e0b7c17285a30b3e0b9c00c85ff20da1074034853b061612dc23b85cf0c8501a611d830700d20014195807b02de052c111407b800a11e44308222803308ec00c8103020a02f42ff804b965a2da411f8b6e805f168c676823b19aa2e8c11e814b192d007607483b1003a03e40a18c34803b0ec467d8b8d05c6346c00e802f0096107416f8c8905ca0b9c6608143066230d467182cf0b4232842ff824708ce305c0b684d080970ec467d8b8d0476124c24f80a919c608fc11e8c17194201ec02583528153127c24983b1171a0a12046d027024d00be1d88b8d047600bc249849f011a0a14671408d971a08ec11f823d182e328403d83f11ab214bc7a2402f85c6346c5c6841d05be322417282e71982050c1988c3519c611e4806401d805e0ec411d80a90926127c046801d171a08ec11f823d182e32841f8812b098102a601782e31a36107464482e519820cc4046d07119c5002e0558081081e13ac046800b081e104c1d88d0f076233fc067823b1a1a307411f824719d2329c18887728017104c2078081015613ac046823b0152343c6978143186e343460e8005042e002c6538d2100ce1d82046c3b1011902ae2078413015602a463b40ab810213ac0ab8081081e02a405c85d318b102a61d880818116102c2078405082602a40558c6718f231fc6388143184e020405a8039075a31b2040c36701022d2c008849b092212942cf9055119a14bc1668c43204a2ffc1218132816b15bc2c48145189502ae2078405015602d46848d23019a0b8c20e8d1d19160b942d18cc306623392066cd23080a103c5c782df0b3e41b205ac0ab08161014054849d075a02d46888d0506ce004401c87910ade040400040b587fe101420580d68157102c207840508260ffc5cd80b48117102c207840508260ffc055808b173631fc05acd131a52033416f80b50b0a222a05ac5f50bf20b942c7408b815602d42078413015202b41d883b51a1e348401c806b0d0236bc171808b19fe08446638f3f042e329a067c143186d02d6055840f08260ec463b40ab881e101427580b5029202ac067814f02af0ec4199414f876202e605c85a318a102e611d823f047a2ff40a58c408157052405a840b081e02ac07480b9076233b205cc5a3017103a61d88d06817302e41d88ba281730204074841b076202e20a5c04b017902ae0a480b50816103c05583b10b3e33ec17180b9868a052c68d40ab87620b8c205840f015633ec1a28d1a81570b8c207814b0172103c6428cf305ca32bc2d18cd1033a02ac18a86c91c0213ec49b86c682970d1411d814b182a02f402585a3193208f466e414b847e168c66e4149816a102c207840507fe05240a5814f0b160334688414b815202b40a5814f9a1233f417183451a39052e2b78589075a052c01c806b0d021a1c6d7875f04023324033859a829733e468282e3068a34620a4cc7918e216f463e8b4b18ba08ec1d6801118da126c2488e5d0d0e019c3af859d0aae157c62185a30982012c57f40b58816103c20280a9015a174c05a8c6718f231c41d6821118da312c01c81491c7201aa0a4c1b70265051603586811b5e36a4099c5a318a902d62e9840b081e101405480b51a12) (q (ReplayFast.packedGroup 6 0x6402585af153d012e07587771a7616bc50f8bfb152d0076005801c807300e40258005003203ac3bc872b0dc2004c4db80ed1451012e01c8e5113da28ea01cce510096001401c4059865e416418d85e5056e0ad40a686af0d5a1d1c04080ab0b76017c2bf404b80260ca400c80eb0ef21b8437e810b0e6a002c00c8013007a007453b403d81d61de437586e10c160cbc0ac863907c100e6728801900ce002c00989f9138e0c0c81c40378cd602da00cc019154204ec72880191601007e2a3812a803300646278aec8033000400984e91e4628f400c8a79065e004c2d8899d02d2007a015c43309b1007e00289fa80330064009839b0032267403b8ba680371e0c38187790dd6377441b90588027004c257801b0056004c00f801b0026001404489f88037006c0028037033a23b201bc02b0b62004c7f484af1fda261a00dc02b000a004c00589c7121e006c53b80eb0ef204d42578094805700ac25a80128057002c499819d14f1007e0448fe91571006e0448013802612fc005804a8027002c025890e801700140034009800a2822000c009000218dc5fb40098012002c000863d0c6e3c046d28e8d0832004c2eb4009806e002c000863d0c6e17bc2ee85d708920024859851b0a2500260008da50c6e175c2f880090016109c5e780368013006c00580090832111400f8b1f184200ac0c882ed212a14ac590848109721d8c3ea402b801211240008637007200ac14385d6805700e400f8b0f00022c5c00585eb0be218dc0cb819516360be410685d70b4600ac58840399842006c00f8b1f00022c5c00484450016106431e85ef1642368c006840906ba05ec0cb8481073a2c6c6d9826b01be12f2015c28f1629007e00484450892002c20c80010c7a18fc31b8209040e007c36a81230016065400086370bae16d421e8445085213ac0158067017d00ae3008603005614d43a48d3b0c9e2bd2015c6030c022be200fc0010f31006e1d880088027194c14480b28017004c00d80090002180430283b1076a002c5b88b8b1cba1a1c33a801f1eaa314a00fc00116e20b8c0b88b84801700041da83b10c02181462984811eaa04bc171800b16da2dbc01c8359081e0e7437c868901b201aa005c00b081e007c5c08e1f1b16397200fc40f01b6062c13580bc8017036c02c8b89170639740c5826b0d0a1e14005808a8027006c004802b16f611240008b6b00b218dc1d885d716fa2dd400f840f0836004c5b9402b805600de00486010c0a314a00dc0090c021814629801b005700241d88f5480372c940008b17001218dc300860518a6120424e8b1f00be103c22483b50bae2c9c58e801f1c3e106c37c8b1b04d6062c06f80ae80133c04000c1650c02181430380010422085c10e808d0012049c0588b33166a2c2c01b80d9028201ac056868105c636bc7ae8b388013000410e80090c7a18dc30086050c0e058400d802b083a2c3403180fb02d612dc0fd8b09179214c42228b1d07762c8c29f80a11de21004590402b80020874108801b16260234004863d0bda17ac2f8863f0c6e1804302860717ae05d47d580b501ce12dc222853f0056163c27b82fe8057180471a8b1f0aea037200dc0090c7a18fc0a08143003605cc20e8b30803700040a080d902c2085c10880090c0a181c05a8b43006e37cc341868d005603ec0b581291656006c043823b1152422c5a3402b968a036431e85eb0be218fc3028607204e05d401582ff1be209f401e8b46816b18f431f86050c0e107416c408d801218f431f86370c0a181c59380b502862d3c1ad841d0119000605c8001163218f431f86370c0a181c43b8143031a0464046c0f9011900065be85ed0bd6084c00083b316ea15d42c9860101bb019c04240b98c6e0a641548394816b050410e8b268013164400440ad8c0218143038b4f01622cc2004c0ad02be086410e8b5500022df41d983b916ea00245bc40ad82be18040568163010a04fc0e78225016a2d945938037017204e405fc141169d02e659382990bde1e8c1ff80bf173a05b45c98ea70af60b8c5cf8b870ba609d40c580b9173102d60af8601015a058c042813f053202d4589803701ba059c3d1816d882e10944854167827205045a240dd890217c42f78b5f0fb2174c5b180dd17b22d8421087a30676415a05ac15f0c0202b40b18085027e073c11285750ae6059c09c82e30f4602fc0b68037093a2e545c18b910ba609d40c580b5171d05b658f84251651059e30080ad010a15cc2ba815f0552058c24085eb0be20bfc0b6816716522c342e984f7084a2c8c59287a3031e2c3c7b586a3030905b65ca84f71ea9059e0af85f10bd618040568163010a04fc17f82a902822d442e984f716962d344588488827f0a7c0b3813f042e2c445a985750ae62d5c5ad84250f4604e40a08b42827f18f4301863f0c6e18143038225163200041c7857510c22dd409f8118815b02b4033816796b2085c5be40ad82be019c5b2829f090202b42e98b9f04ee3cfc36786f9076232545c940ad83622c9c610860312162e642da80dd1be61a043448daf0e4e07f47ae80ad1a8210b41eb850882cb17b47884163853e180c3008607003e3c6c40a8b5882bf084410986011632082c5aa803716fa0aa42408067010a0fdc09c849d16ea15c45bf85d3050e2de45bb80dd17b10526277844f0eb9) (ReplayFast.packedGroup 6 0x17c19e889900b6014425281db00e608ac01780f7002216d419681ff0c4e00c42c6822f026e30fc17c402f81d61de4007872b0dd6035481d802e80db1724310806c80e7148c002800b00ae0174003829f00be129419e825f00b6096c04c8051039e1b4c2c680d5045e04dc0088c3f2101017e005800500ae003c003829f01d61de439d805f0cd2014403980f70b6a2132039c8f7137e216c4fa405f9dfa001a02ec0eb0eee34ec003855700fa01fc4048e871d6e206c3f287ed181602741a44057800e026c2748005053e256c152401181d61ddc69d80671a7e357c7c685b50115001e00280070021011e266800e8023001402380110b5e000c04b4011808e03ac3bc872b0dc200442d8805f00ae235c320894480af011c00885b101d61de4610805f0dc2015c47290bd12a9015e02380110b62017c02b89470346235202bc04701d61de437085b1055e373c09a801b11b1011e61080470b622a04023896501d601cc04682dc808f011c2d8805712ea197c2df85c91dea052c19f836a80af155c02b85b1008e06a407587830e0625b406780c701c9011e02b85b101d61e0c38187810e9e01cc39d872b087a000c048804712da00fc6ee85b51fa5011e07587810e9e024403384e91e32011c0078dab02b60252023c0471ac2017404383730cfa0252048c4e91e3216c4053895902b6003c0238d6106e60402046c6e10aae0abc6e7801b0a11015e0468057068207aa046c44500e61cec395809f000612a428784eb01220234285800f014211b40ab8e3c8143155c7ef82b31ad62fb2048c4410122381a046ceb70119027e271844501d63d0c27587771a7622cc2da8f2711b9004600880050656016c00285af012f00840e780eb0ef21b842d88c750b4900460088005012d00462d888df12da029c07587790dd61b8448984e5000a02ec1958a4d0022269a04bc5b101d61de439586e10c520344014864111bd023628988b28117030c007405f812a30844a587d113220334159404180822a1c45f83348083022c020805f06862c1452382f3055e023456d82d50c263274326828b0f1e1e5437086eb013e373c82c893b039e08ac11e8497135102366818a4700be003c25184a715850106020893b17be2cea020ca47000a281c1578041001e3ac4561808d00061cc2046c005140e0abc020800f1d62262c561405f92fa0106020845d000a281c054805f0e62303c04b83a5148e0bcc0a380a280bf02a4543801d1a0501060208b050cbe017c194808c80832b6c0568a470c2602a45438005140e0cbc15780410c9a1e3c37580a1063101060028a07055e02a4543832f09ba058425c84eb09fe02ac37086eb058e0b1482c831901e601040d98147029a134435586c303ae08ec1e68730815713fc27e80a9150e0cbc3098005140e22ec37f878f068e192c06f826d01561ab405782e9022212bc56140af89fe001450382af01522a1c197861302c212e40a687bf08a60554163822b0dbe177c33b40ad9a8602a626e8018814b1c3411980d281472a1c05181690d9609244d4401986460062051c1211aad028652386e10dfa373c26e810b028e2f444d486eb055e091482c8097960a02360e587308117001450340879fae0206538808b0102021c5364081811602044218296811700144e280eb0ef21b8404a81110dfa2852043c6290b6225a4538808112b6028a040c90d010230845398d7d0ef21b8404a810f0e5611bc2f382c7012d020648680030042073c07587790dc2001480089c4800300040994079800203c203bc0011a8d01ae000822c80c700045d9405f80023c0a02dc001133501660008e9c8097000471740498002185a019c0010bfd00ae31988fd0222239a008c0011e55003622b801119e2108c0064003887a12bc0008005094a13941c383fb00960cd479083f5009222541e580330f6e3a5c01580eb0ef21b843bb805901a214dc07a80ef01fa029c6c1810b039e0c3423f80030a82150c2fa8205134229f408d83050b463b4c07240599d2e00ac1c3804b1e42001425284e507f60cd41fa87b71ac2003c1de80eb0ef21cec370877700ce038c052860d00b6360c76d80591b9e0c342ac81a914d9016e4a685b113e101666108a38809701241c384e507f60fd46b0800f077a00ac07587790dc2019c00284a5095e0cd402581db0006042c07a80e30e0d012e1c384e5094a0fd41e583c7112a1edc1d59002809312941c384e507ea0f2c1e387b70756245a019c5fd0b1a01247ab402b895e001425284e5070e0fec025805b005612cc21e837b06f20dfc42287b7010a0eac61083bb03ee13b401985f91756045c7ab403380b23d5c08b8033040a332c2d181cd043601e202cc5f508ea08141e28ccb0436168c0e6404b896613941c383fb066a12bc2f1402f93d624a47d78a30803f136c007401d8002071200cc0010e99004e27080c0801f3f5c017801901d61e0c38187771a761dfc3ab87790dd6019c305800b0026058400e801f12d61f4c4ae8ddd007e3c7c0c1826d01be104c02c80a9188e1aa400781b9029a426200fc01901d60074009801f0b621de4370800b14ee001451d89f90073373c157801a803b000400c80eb0eee34ec00580130652394401c84e7094a007453b8acd1d3a2b945fd8a3a803b004c01c895b000200e400984e706523a7400e8039094a))) (q (ReplayFast.packedGroup 6 0x2562d7803c812716bc2d980071ca200aa048c0050011003e267800e811f134c007408d879a003a045c3d1001d021e0a8800e810b145c00740818a36003a03ec4dd001d013626b800e806b1174007400b864e0312004c07d0012067401a400980fa00d4004804d000e16c4005801d03520342026c547189e01342d98f77001501f62c3800b0b6216cc0038c4f009901ce01c81a3005101c608f804880db16bc022404182a6003a003c007008101a6003806880cf001c6cf4065800e0192030c007098d017e003808480bb001c3984057800e0e0a02ac007145d014e00387bc80a3001c549404f800e260a026c00713bd01260038a9a808b001c52d4043800e2aa201fc00710c500f6003891c8073001c4714035800e273a017c007131d00ae00389a48053001c4b94027800e26c2010c0070fbd00660038ab4802b001c5124013800e258a008c0071285003600389988017001c4a9400991ea001e004800d000e000c01040078052002c003800d000a04240058067000a001c0218009002a014c46881c1004e004c008804905f6087c1db8af2802b002c004801500060046075800703d60042005ce2b071a0022003cfed001a002c0038013004207a44a0401380060022008c007001600d40178509003211c2006c0131fda00e40048013065205dc2738055094a076c00887b7001a04741c0847d005600c2008c009002601540ed823100060ca427380770022129409286510a0e2e8408b82c1087500e60048013094a229c61080eb0eee34ec003800b00ce003c22187b7180200e453e80a71e3e2bea01cc0090006002c00386291aba06a452b808107b6038a009c0090006004c005800708e200240018013005206a407f4035800e0512014c4af0011004e004800310be0a5c004c035002600247f480290075004e2c38012806b3fb4009c013184200e44c880350b66313c54a4039806a03ac3bb8d3b007900d60758013000e00d45328c21158a002400c80d6806b004c6cc848e8027004c0888008805f001c4b040198ef21b8401c40139f320026002800700320024305801311e20bf401789511dda3e243a5800f1afa16cc3bc89db0e563b54456804508dd00be0038013000a00bc4e580191e661702017c005000e004c00c83431fda36c2009ce510032313c01081df0012182c6be87771a76004a004cc21000e00242a3800513d6159c1b9867d01c227d200cc02f09c619a403b8c21000e00bc044800909c600144a88019139626ec3348089000a001c026843f091900be00580051842001c01789bb01d61ddc69d8035007b182c7398ff91ca2313c0094035800a26fa017c0051842001c01780091ca225542d98c4f13c100be00280d1000e00bc4e587ed012a20343478649138900be305800501a2001c19790330c5e35ac6d58d3f0ef21e0c27584f509e6003c0d586eb0e063b4426e90471bba09b4347880513e201ec184824100c100a60d4809480370a540524013a0fe008c1968d63177e192a008c45708b217e401a8106800f16bc017801b005200440038013065212943db812d00ce29745288a590962295441c80708027004401081cf01d61de439d8029000e1294017801b007a2f4c0078005007e26cc47d8a27143a165427c854f002635d201fc00f01d61de439d8029094a004401f89e113aa1154475403d8042073c0338a5d1422242482589c1064a12c40cf8a54805f006c0148011000e00145ef89c1131600fc508401b805e006c0988006805f006c01780110052001c053898b034623ea00dc02f00360044513402f80360044003802f007e00f400e85d0807f0044010885101d500f6003898b005100be00d802f000a00441b68006805f006c0088029000e00144f080d10346262c475402b82a605ca00dc067002200a400384a51bb21ddc69d802b003600bc00280d117f62752017c005003a0674475401b9bb20abc00d904a8057019c6ec87790052004400380c909620074192802111f626cc0e7810d0b2900a6002802f184200442d780291fd22782014c0eb0ef200a401585af007a19a40088fe913661114026403d8022001c4e08135003a2422015c0eb0ef200ac0e780290dc200442d7803d1382373c508403d802200ac0e780eb0ef216bc61086e1007a27846e78a26807b00ac017803d002200ac0e785af01d61de437080ef06e203ac3bc86e100ce373c074403d81d61de40e785af0dc2004400380ef1fd203ac3c18703136636ac6b58ddd007e024c007402f8056073c00885af01d61de437089d31b9e286a015c007002200841948029184200147f6802b012a16bc4e98a95007a286a015c0110052001407587790e5616bc017800f1d360444015402f8022001c0108329053e098c12d8e25011e18a411987a7096d00ae06881a9138100a62c380068023001c008802f01d61de401487e90b2900a600387b90023000c0278d99184200bc161862900a22fa43d6802900220cbc0154029822200a2028c02f01d61de437086fd1f3202540ce88fc809f3fb4003404d81d61e0c3818ddd1fe600fa017c00b000a001c0ed8057053e1edc02e806d005e01340a781dd079a136c1e48463074a133428e8e53019617cc027402f800e0a7c002800b00ae0174036806700be00bc729851902ba212c7c783b315e500be003829f000a002c02b805d00da) (q (ReplayFast.packedGroup 5 0x1c0ce8094800b001c002806d0007000c000400580023a5c001858700b900060028001001a16cc0058c2100ba00240078039011200bc0098073217a1b7c69d8011178e15b2008c00b00020174335806f20fe00442da80828023002c6108001001a16cc013805f0c220174325832d0045003e0138547006e06642b48013005234ac3ce81cf020a017a006c00b000201742a38c210032013c0028009001a00dc2b48061008a073c04d400d8016000402e80050012025c02885471ce63cec2b34001801600540078161000208ec0058c21001a005c73980070b5e014400c832f000a002404b81350022055437f81d103421df46ee4017801a003c000800b1842073c0f480070b5e014400c809100230cbc0b08587055e0b1409a8067209e1b7c3c7804d0456016469585df067a01c402f400d8b0e002c006400f8b0e00040058011001e003600680448023015c03f8017004a014c74f8a9100fa012a007c001001630840088e73000e16bc0288019007a0cbc03e801d00ee010c0078049005601a2008c00b1842073c00d803d002216bc00f80070012151c59f904f0206017a00dc0010016308400e801b0042014400c804300920cbc35a802b827a0f0200dc01b004316bc04c401b806a00740e7823b184200fc00c8043065e006c02f861100420024365904f0dc63e6c0be81ab04ce16dc03d40218c4e00d415c81f100d6045402089e8803715346958cd30456413c004400f806a003c04280810035003e03e8047001e022c043801a8003161c0058001002b003400a4001801630840008019001b16bc728800680030004005805100aa16bc00f80070012022459f8e730076017c0e78d7308e50006005800d000a002400085af000e02240494001808a010c197866900020aac01e400d894e0024006801f8b5e001c0f98e72801b06a4022400b9842002c62780070b62008400680270c26004c00f802b1e6600e4009802700ca21ec046884880572f1402f85430b6200bc006844d1e5e01d400440219fda007e25b800b9b32189c627800705b616c4610843d0b22017c2a18031004200bc009802900ca009c308800b00120abc00f84e906f21634254802b029200d4046808f008201aa00fc09d00b601ca005cc4f000e16c4010843d0c4e0b6c15c8063006a007c0198079071615540ec800b0059018e62780070b62018c79781a90055018e62780070b62308401384a9013d00c6002833d189e10f416d8809053e226477e81db0b1a18e401885d900c6167c765802d07e901ce039802a813f00bc009802b053600e204dd04f04821b8a04cc1e9000d007e00f808d07e9025e02881130079) (ReplayFast.packedGroup 1 0x1fae000c74b80008007001400180070b5e0174004801d0352010a004c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22110 : (runProg 6 (evenMask 217) (s22110,get4 s22110 0) p22110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h91 h93 h100 h108 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4287,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5398,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1981 7),(R Z6915 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4586,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5636,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z7290 u116 116),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z4971 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1421 91),Z5852,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2423,Z7718,Z2423,Z2423⟩,Z3616⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5263,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u100 Z1740 100),Z6570,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2639,Z3863⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4379 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5535 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2019 71),Z7040,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z296,Z4646,Z296,Z296⟩,⟨(R u120 Z1223 120),Z5730,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2241,Z7546,Z2241,Z2241⟩,Z3427⟩,⟨⟨Z486,Z5014,Z486,Z486⟩,⟨(R u126 Z1541 126),Z6006,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2444,Z7802,Z2444,Z2444⟩,Z3690⟩,⟨⟨(R u16 Z772 16),Z5292,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R Z1790 u36 36),Z6717,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u117 Z2758 117),(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u54 Z1080 54),(R Z5567 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2071,Z7208,Z2071,Z2071⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z327 71),Z4690,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5773,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7612,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5050,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R Z1603 u93 93),(R Z6162 u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2507,Z3741⟩,⟨⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u53 53),Z6761,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u120 (R u117 Z2854 117) 120),Z4120⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u118 118),Z5609,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),(R Z7249 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4931,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1372 91),Z5810,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2388 126),Z7661,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z652,(R Z5229 u93 93),Z652,Z652⟩,⟨(R u65 Z1692 65),Z6426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u54 Z2579 54),Z3800⟩,⟨⟨Z897,Z5372,Z897,Z897⟩,⟨(R u54 Z1934 54),(R Z6827 u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u57 Z2940 57),(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4292,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5407,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u7 Z1990 7),(R Z6961 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3018⟩,⟨⟨Z269,Z4595,Z269,Z269⟩,⟨(R u71 Z1175 71),Z5642,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),Z7377,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3359⟩,⟨⟨Z436,Z4980,Z436,Z436⟩,⟨(R u91 Z1427 91),Z5954,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,(R Z7749 u28 28),Z2430,Z2430⟩,Z3633⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1750 100),Z6602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2658,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4391 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5543 u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2030,Z7050,Z2030,Z2030⟩,Z3071⟩,⟨⟨(R u7 Z306 7),Z4652,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5736,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7558,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3443⟩,⟨⟨(R Z490 u76 76),Z5020,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1546 126),Z6026,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2450,Z7826,Z2450,Z2450⟩,Z3707⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5301,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u100 Z1799 100),(R Z6738 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4084⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4444,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1089 54),(R Z5576 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z7220,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4703,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5782,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R Z7625 u116 116),Z2332,Z2332⟩,Z3501⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨Z1634,(R Z6194 u28 28),Z1634,Z1634⟩,(R u121 Z2541 121),Z3758⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z6795,Z1902,Z1902⟩,(R u120 Z2860 120),Z4209⟩⟩,⟨⟨⟨Z141,Z4550,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5615,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R (R Z7255 u28 28) u116 116),Z2136,Z2136⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z364 71),Z4939,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1378 91),Z5821,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2394 126),Z7672,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5238,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z6466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u118 118),Z3830⟩,⟨⟨(R u84 Z903 84),Z5380,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R Z5510 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1996 7),(R Z6994 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z288,Z4614,Z288,Z288⟩,⟨(R (R Z1205 u20 20) u56 56),Z5711,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2217 108),Z7503,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3378⟩,⟨⟨(R u12 Z456 12),Z4985,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1435 84),Z5974,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2434,(R Z7754 u28 28),Z2434,Z2434⟩,Z3644⟩,⟨⟨(R u71 Z746 71),Z5276,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1754 100),Z6642,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2662 u116 116),Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4403 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),(R Z5550 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7097 u28 28),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),Z4656,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),Z5745,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2280 108),(R Z7588 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3451⟩,⟨⟨(R u12 Z497 12),Z5030,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1574 u27 27),Z6102,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2454,Z7834,Z2454,Z2454⟩,Z3715⟩,⟨⟨(R u1 Z814 1),Z5312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6750,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u62 (R u54 Z2790 54) 62),Z4096⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,Z5599,Z1107,Z1107⟩,⟨(R u57 Z2095 57),Z7231,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245⟩,⟨⟨(R u7 Z335 7),Z4730,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1331,Z5795,Z1331,Z1331⟩,⟨(R Z2345 u125 125),Z7636,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3517⟩,⟨⟨Z629,Z5202,Z629,Z629⟩,⟨(R Z1656 u80 80),Z6230,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2548 121),Z3763⟩,⟨⟨Z873,Z5351,Z873,Z873⟩,⟨(R u117 Z1911 117),Z6801,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 Z2913 120),Z4213⟩⟩,⟨⟨⟨Z194,Z4563,Z194,Z194⟩,⟨(R u7 Z1143 7),Z5623,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7273,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3318⟩,⟨⟨(R Z386 u80 80),Z4946,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1386 91),Z5830,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2407,Z7697,Z2407,Z2407⟩,Z3596⟩,⟨⟨(R Z700 u80 80),Z5242,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1706,Z6522,Z1706,Z1706⟩,Z2619,Z3839⟩,⟨⟨Z907,Z5384,Z907,Z907⟩,⟨Z1963,(R (R Z6846 u28 28) u116 116),Z1963,Z1963⟩,(R u121 Z2953 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4311,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),(R Z5516 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z7017,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5720,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2222 108),Z7532,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3385⟩,⟨⟨Z476,Z5005,Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5990 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2439,Z7771,Z2439,Z2439⟩,Z3661⟩,⟨⟨(R Z754 u80 80),Z5283,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,(R Z6682 u116 116),Z1765,Z1765⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4425,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z5558 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z7202,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z322 71),Z4675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5762,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2295,(R Z7592 u28 28),Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u91 Z538 91),Z5041,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1586 91),Z6134,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2485 108),Z3733⟩,⟨⟨(R u1 Z828 1),(R Z5333 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6754 u28 28),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,Z2843,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4518,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1116,Z5603,Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z7241,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4924,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1339,Z5802,Z1339,Z1339⟩,⟨(R u126 Z2380 126),(R (R Z7650 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨Z647,(R Z5225 u93 93),Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z6394 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u54 Z2567 54),Z3793⟩,⟨⟨(R Z888 u20 20),Z5366,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,(R Z6819 u28 28),Z1925,Z1925⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4570,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5630,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2166 108),Z7278,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R Z4966 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),Z5841,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2413,Z7707,Z2413,Z2413⟩,Z3611⟩,⟨⟨(R Z704 u80 80),Z5259,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1734 u36 36),(R Z6550 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2629,Z3859⟩,⟨⟨Z915,Z5391,Z915,Z915⟩,⟨(R Z1974 u118 118),Z6903,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2961 121),Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u27 27),Z5401,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z247,Z4590,Z247,Z247⟩,⟨(R u71 Z1169 71),Z5637,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R Z7322 u28 28),Z2200,Z2200⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R Z4972 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5855,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2426,Z7724,Z2426,Z2426⟩,Z3619⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5266,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u100 Z1741 100),Z6574,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4382 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5536 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z7043 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z297,Z4649,Z297,Z297⟩,⟨(R u120 Z1224 120),Z5731,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2269 108),Z7547,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3430⟩,⟨⟨(R Z487 u76 76),Z5015,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1542 126),Z6010,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2446,Z7818,Z2446,Z2446⟩,Z3691⟩,⟨⟨(R u16 Z774 16),Z5293,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u100 Z1793 100),Z6720,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u117 Z2761 117),Z4070⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,(R Z5570 u93 93),Z1082,Z1082⟩,⟨(R u120 Z2072 120),Z7210,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z328 71),Z4691,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),Z7613,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z5056,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,(R u57 Z2509 57),Z3750⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R Z6762 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u120 (R u117 Z2855 117) 120),Z4191⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4545,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u118 118),Z5610,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7250 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z344 7),Z4935,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1373 91),Z5816,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2390 126),Z7667,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩,⟨⟨(R u16 Z653 16),(R Z5233 u93 93),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u65 Z1694 65),Z6430,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2584 u58 58),Z3823⟩,⟨⟨Z899,Z5375,Z899,Z899⟩,⟨Z1937,Z6830,Z1937,Z1937⟩,(R u57 Z2941 57),(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4294,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5410,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),Z6971,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z270,Z4598,Z270,Z270⟩,⟨Z1182,Z5645,Z1182,Z1182⟩,⟨(R Z2212 u44 44),Z7378,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3372⟩,⟨⟨Z440,Z4981,Z440,Z440⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5958,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2431,(R Z7751 u28 28),Z2431,Z2431⟩,Z3635⟩,⟨⟨(R u7 Z725 7),Z5271,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z6618,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2659,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4394 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5544 u93 93),Z1023,Z1023⟩,⟨(R Z2052 u36 36),(R Z7051 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4653,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z5737,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2274 108),(R Z7568 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3445⟩,⟨⟨Z491,Z5023,Z491,Z491⟩,⟨(R Z1547 u93 93),Z6034,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2451,(R Z7830 u116 116),Z2451,Z2451⟩,Z3708⟩,⟨⟨(R u16 Z778 16),Z5302,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1817,Z6741,Z1817,Z1817⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4086⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4446,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,(R Z5579 u93 93),Z1103,Z1103⟩,⟨Z2083,Z7222,Z2083,Z2083⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4704,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5789,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7630 u116 116),Z2336,Z2336⟩,Z3503⟩,⟨⟨Z620,Z5198,Z620,Z620⟩,⟨(R Z1653 u80 80),Z6214,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2542 121),Z3759⟩,⟨⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z6796 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2862 117),Z4210⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4554,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1137 7),Z5616,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z7263 u116 116),Z2145,Z2145⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z366 71),Z4941,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1379 91),Z5822,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z7679,Z2401,Z2401⟩,Z3591⟩,⟨⟨Z683,Z5239,Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z6494 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2611 u118 118),Z3833⟩,⟨⟨(R u84 Z904 84),Z5381,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1955,(R Z6837 u116 116),Z1955,Z1955⟩,(R u121 Z2949 121),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5511 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z289,Z4618,Z289,Z289⟩,⟨(R (R Z1207 u20 20) u56 56),Z5715,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2219 108),Z7513,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3380⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R u84 Z1438 84),Z5978,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2435,(R Z7762 u28 28),Z2435,Z2435⟩,Z3645⟩,⟨⟨(R u71 Z748 71),Z5277,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,(R Z6646 u116 116),Z1755,Z1755⟩,(R Z2663 u116 116),Z3885⟩⟩,⟨⟨⟨Z35,(R Z4414 u93 93),Z35,Z35⟩,⟨(R u117 Z1053 117),(R Z5551 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z2057 100),(R (R Z7135 u28 28) u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),Z5746,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7589 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3452⟩,⟨⟨(R Z519 u27 27),Z5034,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1579 u27 27),Z6114,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u16 Z2463 16),(R Z7852 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3716⟩,⟨⟨(R u1 Z817 1),(R Z5329 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6751,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u62 (R u54 Z2792 54) 62),Z4100⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5600,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z7232,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3257⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4731,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1336,Z5796,Z1336,Z1336⟩,⟨(R Z2346 u125 125),Z7638,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3519⟩,⟨⟨Z632,Z5206,Z632,Z632⟩,⟨(R Z1657 u80 80),Z6350,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 (R u117 Z2550 117) 121),Z3776⟩,⟨⟨Z882,Z5363,Z882,Z882⟩,⟨(R u117 Z1914 117),Z6803,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2914 120),Z4221⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4564,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5624,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7275,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z4947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1387 91),Z5831,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2409,Z7698,Z2409,Z2409⟩,Z3608⟩,⟨⟨(R Z701 u80 80),Z5245,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1712,(R Z6534 u28 28),Z1712,Z1712⟩,Z2620,Z3840⟩,⟨⟨Z908,Z5385,Z908,Z908⟩,⟨Z1965,(R Z6854 u116 116),Z1965,Z1965⟩,(R u121 Z2955 121),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4312,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),(R Z5532 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z7020 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z293,Z4627,Z293,Z293⟩,⟨(R u120 Z1217 120),Z5723,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2223 108),Z7534,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3386⟩,⟨⟨Z483,Z5006,Z483,Z483⟩,⟨(R (R Z1471 u30 30) u61 61),Z5994,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2440,Z7776,Z2440,Z2440⟩,Z3663⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z5285,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1782,Z6686,Z1782,Z1782⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3955⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4426,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5560 u93 93),Z1076,Z1076⟩,⟨(R u100 Z2067 100),Z7204,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z324 71),Z4685,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z5768,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z7594 u28 28),Z2310,Z2310⟩,Z3472⟩,⟨⟨(R Z541 u76 76),Z5045,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1589,Z6146,Z1589,Z1589⟩,(R u108 Z2491 108),Z3735⟩,⟨⟨(R u65 Z840 65),(R Z5334 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6755,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z2848 u53 53) u56 56),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4526,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),Z5606,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),Z7242,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z340 7),Z4926,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,Z5805,Z1340,Z1340⟩,⟨(R u126 Z2382 126),Z7652,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R Z649 u93 93),(R Z5226 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),Z6398,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2570,Z3794⟩,⟨⟨(R u84 Z891 84),Z5367,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u54 Z1927 54),Z6821,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u120 (R Z2928 u118 118) 120),Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4571,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5631,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2175 108),Z7280,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3333⟩,⟨⟨(R u65 Z418 65),(R Z4968 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),Z5842,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2415,Z7712,Z2415,Z2415⟩,Z3613⟩,⟨⟨Z705,Z5260,Z705,Z705⟩,⟨(R Z1735 u36 36),(R Z6558 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2632,Z3860⟩,⟨⟨Z917,Z5395,Z917,Z917⟩,⟨(R Z1975 u118 118),(R Z6907 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2962 121),Z4283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4289,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5402,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1986 7),Z6925,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z267,Z4592,Z267,Z267⟩,⟨(R u71 Z1171 71),Z5638,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,Z7346,Z2204,Z2204⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R Z4973 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1424 91),Z5862,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2428,(R Z7743 u28 28),Z2428,Z2428⟩,Z3620⟩,⟨⟨(R u7 Z716 7),Z5267,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z6590,Z1744,Z1744⟩,Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4383 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5540 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2022 71),Z7046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z298,Z4650,Z298,Z298⟩,⟨(R u84 Z1225 84),Z5732,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7550 u116 116),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3433⟩,⟨⟨(R Z488 u76 76),Z5016,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1544 126),Z6018,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2448,Z7820,Z2448,Z2448⟩,Z3692⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z5296,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u100 Z1794 100),(R Z6721 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4080⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4438,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u54 Z1083 54),(R Z5571 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z7217 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3211⟩,⟨⟨(R u71 Z329 71),Z4692,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5778,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7615,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3498⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z5194 u93 93),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u16 Z1614 16),Z6182,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u121 Z2535 121),Z3754⟩,⟨⟨(R u65 Z851 65),Z5343,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z6763,Z1899,Z1899⟩,(R u120 Z2856 120),(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5611,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7251 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z361 71),Z4936,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),Z5817,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2391 126),Z7668,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨(R u16 Z654 16),Z5236,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u65 Z1695 65),(R Z6442 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3824⟩,⟨⟨(R u84 Z901 84),Z5376,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u54 Z1940 54),Z6831,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z2946 57),(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4295,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5411,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1993 7),Z6973,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z271,Z4602,Z271,Z271⟩,⟨Z1184,Z5652,Z1184,Z1184⟩,⟨(R Z2213 u44 44),(R Z7491 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3373⟩,⟨⟨(R u12 Z452 12),Z4982,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1431 84),Z5962,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2432,(R (R Z7752 u28 28) u116 116),Z2432,Z2432⟩,Z3641⟩,⟨⟨(R u71 Z742 71),Z5272,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1752 100),Z6630,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R Z2660 u116 116),Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4396 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5545 u93 93),Z1044,Z1044⟩,⟨(R (R Z2053 u36 36) u56 56),Z7061,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5741,Z1235,Z1235⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7578 u28 28),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3446⟩,⟨⟨(R Z492 u76 76),Z5024,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨Z2452,Z7831,Z2452,Z2452⟩,Z3710⟩,⟨⟨(R u16 Z782 16),Z5305,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6745,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R (R u117 Z2771 117) u125 125),Z4092⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4450,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,(R Z5580 u93 93),Z1104,Z1104⟩,⟨(R u57 Z2086 57),Z7224,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4707,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1317,Z5790,Z1317,Z1317⟩,⟨(R Z2342 u125 125),Z7631,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩,⟨⟨Z621,Z5199,Z621,Z621⟩,⟨Z1654,Z6222,Z1654,Z1654⟩,(R u121 (R u117 Z2544 117) 121),Z3760⟩,⟨⟨Z859,Z5347,Z859,Z859⟩,⟨(R u117 Z1905 117),Z6798,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2865 117),Z4211⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4561,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1139 7),Z5619,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7267,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z367 71),Z4944,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1381 91),Z5826,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2402,(R Z7690 u28 28),Z2402,Z2402⟩,Z3593⟩,⟨⟨Z696,Z5240,Z696,Z696⟩,⟨(R u65 Z1703 65),Z6502,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u116 116) u118 118),Z3835⟩,⟨⟨(R u84 Z905 84),Z5382,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,(R Z6840 u28 28),Z1957,Z1957⟩,(R u121 Z2951 121),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),(R Z5512 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z7002,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z290,Z4622,Z290,Z290⟩,⟨(R u120 Z1212 120),Z5716,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2220 108),Z7517,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3382⟩,⟨⟨Z472,Z4990,Z472,Z472⟩,⟨Z1461,Z5982,Z1461,Z1461⟩,⟨Z2437,(R (R Z7766 u28 28) u116 116),Z2437,Z2437⟩,Z3649⟩,⟨⟨(R u71 Z749 71),Z5279,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z6650,Z1757,Z1757⟩,(R Z2664 u116 116),Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4415 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R Z5552 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2058,Z7152,Z2058,Z2058⟩,(R Z3119 u116 116)⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1253 57),Z5752,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7590 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3454⟩,⟨⟨(R u91 Z531 91),Z5036,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1584 91),Z6118,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3719⟩,⟨⟨(R u1 Z819 1),(R Z5330 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6752,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2825,Z4103⟩⟩,⟨⟨⟨Z87,Z4466,Z87,Z87⟩,⟨Z1110,Z5601,Z1110,Z1110⟩,⟨(R u121 Z2112 121),Z7233,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z337 7),Z4921,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,Z5797,Z1337,Z1337⟩,⟨(R Z2347 u125 125),(R Z7645 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨Z638,Z5207,Z638,Z638⟩,⟨(R Z1658 u80 80),(R Z6362 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u121 (R u117 Z2551 117) 121),Z3787⟩,⟨⟨(R Z885 u20 20),Z5364,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R Z6808 u28 28),Z1919,Z1919⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4226⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4567,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5625,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7276 u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z4950,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1388 91),Z5837,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,Z7700,Z2411,Z2411⟩,Z3609⟩,⟨⟨(R Z702 u80 80),Z5246,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1729,(R Z6542 u28 28),Z1729,Z1729⟩,Z2623,Z3854⟩,⟨⟨Z909,Z5389,Z909,Z909⟩,⟨(R Z1971 u118 118),Z6894,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2956 121),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4370 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),(R Z5533 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2016 71),Z7021,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z294,Z4631,Z294,Z294⟩,⟨(R u84 Z1219 84),Z5724,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2224 108),Z7540,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3388⟩,⟨⟨Z484,Z5010,Z484,Z484⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2441,Z7777,Z2441,Z2441⟩,Z3665⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z5290,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1787 u36 36),(R Z6702 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z4058⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z5564 u93 93),Z1077,Z1077⟩,⟨(R u120 (R u100 Z2068 100) 120),(R Z7205 u28 28),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z325 71),Z4687,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),Z5769,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7595 u28 28) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3475⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5046,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u91 Z1597 91),Z6150,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u108 Z2497 108),Z3737⟩,⟨⟨(R u65 Z843 65),(R Z5335 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,(R u120 (R u117 Z2852 117) 120),Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),Z5607,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),Z7243,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z341 7),Z4927,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1369 91),Z5806,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2384 126),Z7653,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3550⟩,⟨⟨(R Z650 u93 93),(R Z5227 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R Z6410 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u54 Z2573 54),Z3795⟩,⟨⟨(R u84 Z892 84),Z5368,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6823,Z1928,Z1928⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5632,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2177 108),(R Z7285 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R Z4969 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1392 91),Z5845,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z7713,Z2418,Z2418⟩,Z3614⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5261,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1736 u36 36),(R (R Z6562 u28 28) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2635,Z3861⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5396,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1976 u118 118),Z6910,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2963 121),Z4285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4291,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5406,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u7 Z1987 7),Z6926,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z268,Z4594,Z268,Z268⟩,⟨(R u71 Z1174 71),Z5641,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z7348,Z2207,Z2207⟩,Z3357⟩,⟨⟨(R u65 Z430 65),(R Z4978 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5868,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2429,(R Z7748 u28 28),Z2429,Z2429⟩,Z3632⟩,⟨⟨(R u7 Z719 7),Z5269,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1749 100),(R Z6594 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2656,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4386 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5541 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2023 71),Z7048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u7 Z305 7),Z4651,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5733,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2271 108),Z7551,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3441⟩,⟨⟨(R Z489 u76 76),Z5019,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1545 126),(R Z6022 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2449,Z7822,Z2449,Z2449⟩,Z3696⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z5297,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R u100 Z1797 100),Z6735,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4442,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5575 u93 93),Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z7219,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3231⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5781,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2330,Z7617,Z2330,Z2330⟩,Z3500⟩,⟨⟨Z599,Z5195,Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6186,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 (R u117 Z2538 117) 121),Z3756⟩,⟨⟨(R u65 Z853 65),Z5344,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1900 117),Z6794,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 Z2859 120),Z4202⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4548,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5612,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,(R Z7252 u28 28),Z2131,Z2131⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z363 71),(R Z4938 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1377 91),Z5818,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2393 126),(R Z7671 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u16 Z663 16),Z5237,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u65 Z1698 65),Z6446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u118 118),Z3825⟩,⟨⟨(R u84 Z902 84),Z5377,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1952,Z6833,Z1952,Z1952⟩,(R u57 Z2947 57),Z4261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5417,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6983,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z287,Z4603,Z287,Z287⟩,⟨(R Z1203 u20 20),Z5710,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2214 u44 44),Z7501,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3376⟩,⟨⟨(R u12 Z453 12),Z4983,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1433,Z5966,Z1433,Z1433⟩,⟨Z2433,(R Z7753 u28 28),Z2433,Z2433⟩,Z3642⟩,⟨⟨(R u71 Z745 71),Z5275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1753 100),Z6634,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2661 u116 116),Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4399 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R Z5549 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2055 u36 36) u56 56),Z7062,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5742,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7581,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3447⟩,⟨⟨Z493,Z5029,Z493,Z493⟩,⟨Z1557,Z6078,Z1557,Z1557⟩,⟨Z2453,(R Z7832 u116 116),Z2453,Z2453⟩,Z3713⟩,⟨⟨Z811,Z5306,Z811,Z811⟩,⟨(R u100 Z1848 100),(R Z6746 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u62 (R u54 Z2789 54) 62),Z4094⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4451,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5598,Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R Z7228 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z334,Z4708,Z334,Z334⟩,⟨Z1328,Z5794,Z1328,Z1328⟩,⟨(R Z2344 u125 125),Z7635,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3506⟩,⟨⟨Z623,Z5201,Z623,Z623⟩,⟨(R Z1655 u80 80),(R Z6226 u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2547 121),Z3762⟩,⟨⟨Z864,Z5350,Z864,Z864⟩,⟨Z1908,Z6800,Z1908,Z1908⟩,(R u120 Z2912 120),Z4212⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4562,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1141 7),Z5620,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7272,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u71 Z370 71),Z4945,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1385 91),Z5827,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R (R Z7695 u28 28) u116 116),Z2404,Z2404⟩,Z3595⟩,⟨⟨(R Z699 u80 80),Z5241,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),Z6506,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3837⟩,⟨⟨(R u84 Z906 84),Z5383,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1959,(R Z6842 u28 28),Z1959,Z1959⟩,(R u121 Z2952 121),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4310,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),(R Z5515 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),Z7016,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3045 121)⟩,⟨⟨Z291,Z4623,Z291,Z291⟩,⟨(R u84 Z1213 84),Z5717,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2221 108),(R Z7524 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3384⟩,⟨⟨Z473,Z5002,Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),Z5986,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,(R (R Z7768 u28 28) u116 116),Z2438,Z2438⟩,Z3651⟩,⟨⟨(R u71 Z751 71),Z5280,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,Z6654,Z1763,Z1763⟩,Z2668,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4418 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),(R Z5554 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 Z2061 100),Z7157,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z321 71),Z4670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1254 57),Z5756,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7591 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3456⟩,⟨⟨(R u91 Z535 91),Z5040,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1585 91),(R Z6130 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2482,Z3722⟩,⟨⟨(R u1 Z823 1),(R Z5332 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6753,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,Z2842,Z4104⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨Z1114,Z5602,Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z7239,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4923 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1338,Z5800,Z1338,Z1338⟩,⟨(R u126 Z2377 126),(R Z7647 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3525⟩,⟨⟨(R Z646 u93 93),(R Z5224 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,Z6374,Z1659,Z1659⟩,Z2560,Z3789⟩,⟨⟨(R Z887 u20 20),Z5365,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6815,Z1924,Z1924⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),Z4228⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4568,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2163 108),Z7277,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3327⟩,⟨⟨(R u1 Z404 1),Z4951,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1389 91),Z5838,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2412,Z7706,Z2412,Z2412⟩,Z3610⟩,⟨⟨Z703,Z5258,Z703,Z703⟩,⟨Z1730,(R Z6546 u28 28),Z1730,Z1730⟩,Z2625,Z3858⟩,⟨⟨Z910,Z5390,Z910,Z910⟩,⟨(R Z1973 u118 118),Z6895,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2957 121),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4371 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1017 84),(R Z5534 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2018 71),(R Z7025 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3056 121)⟩,⟨⟨Z295,Z4643,Z295,Z295⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5725,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 Z2225 108),Z7541,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3390⟩,⟨⟨Z485,Z5011,Z485,Z485⟩,⟨(R u126 Z1539 126),Z6002,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2443,Z7781,Z2443,Z2443⟩,Z3689⟩,⟨⟨(R u16 (R u12 Z771 12) 16),Z5291,(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1788 u36 36),(R Z6710 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u117 Z2757 117),Z4060⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4432,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5566 u93 93),Z1079,Z1079⟩,⟨(R u120 Z2070 120),Z7206,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z326 71),Z4688,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5772,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7596 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3488⟩,⟨⟨(R u12 Z548 12),Z5049,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1598 91),Z6158,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2504 u80 80),Z3739⟩,⟨⟨(R u65 Z845 65),(R Z5339 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z6759,Z1893,Z1893⟩,(R u120 (R u117 Z2853 117) 120),Z4118⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4532,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),Z5608,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),(R Z7246 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4930,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 Z1370 91),Z5809,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2386 126),Z7655,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩,⟨⟨(R Z651 u93 93),(R Z5228 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),Z6422,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2576,Z3799⟩,⟨⟨(R u84 Z894 84),Z5371,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z6824,Z1931,Z1931⟩,(R u57 Z2939 57),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4583,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5633,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z7286,Z2187,Z2187⟩,Z3341⟩,⟨⟨(R u65 Z422 65),(R Z4970 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1393 91),Z5846,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,Z7717,Z2420,Z2420⟩,Z3615⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5262,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u100 Z1739 100),(R Z6566 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2637,Z3862⟩,⟨⟨(R Z940 u20 20),Z5397,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6912,Z1977,Z1977⟩,(R (R u121 Z2964 121) u125 125),Z4286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22110 ok22110)
