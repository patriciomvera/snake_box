import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s28218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810742498040643628) (lf 57349) (lf 57349)) (node (lf 97318390292645) (lf 1080981565829988436) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 936849886958714892) (lf 1761367) (lf 1761367)) (lf 3424537)) (node (node (lf 385041) (lf 1008905279020417076) (lf 385041) (lf 385041)) (node (lf 11437260579116744491030) (lf 138001058463756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510223393) (lf 828753601907441700) (lf 6510223393) (lf 6510223393)) (lf 3293511)) (node (node (lf 14698127515) (lf 900819986669961270) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933327044768) (lf 138001058660388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1957999) (lf 94561892663303)) (node (node (lf 55528894275589) (lf 123152416636986) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125705) (lf 1130534362850115672) (lf 119310502125705) (lf 119310502125705)) (lf 16577650871) (lf 8264952078723155656732))) (node (node (node (lf 1597573) (lf 1008900880973905964) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 8412697199984778100822) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 6494019607249497178132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 1204243) (lf 8412616116499787612212) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1130512368053829652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 828759099868315690) (lf 15369789635) (lf 15369789635)) (lf 3293533)) (node (node (lf 103914654638229) (lf 8265105215404137693238) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 1130534359494672422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16108085478) (lf 100061195714571)) (node (node (lf 56628540137507) (lf 1026926274868314176) (lf 56628540137507) (lf 56628540137507)) (node (lf 14631395522) (lf 828747002958528520) (lf 14631395522) (lf 14631395522)) (lf 7449862207) (lf 85767544586268))) (node (node (node (lf 11074084997) (lf 1026915279752036396) (lf 11074084997) (lf 11074084997)) (node (lf 132504104607917) (lf 8855464099248444571744) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586635) (lf 7969930269934786052116) (lf 6107586635) (lf 6107586635)) (lf 3244337)) (node (node (lf 99516339626131) (lf 8412697181293080428596) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 1130522263792844822) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 999906881764573252) (lf 6912794663) (lf 6912794663)) (lf 3309935)) (node (node (lf 1827007) (lf 1080963973644107830) (lf 1827007) (lf 1827007)) (node (lf 98531217785703672605851654) (lf 1130522265537675312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1085498367919390896) (lf 1080969471201902603)) (node (node (lf 12416508041) (lf 8486529200181396406336) (lf 12416508041) (lf 12416508041)) (node (lf 5302214727) (lf 1071957875511640072) (lf 5302214727) (lf 5302214727)) (lf 3252619) (lf 8855337961075482624028))) (node (node (node (lf 13490004101) (lf 1080958476085968940) (lf 13490004101) (lf 13490004101)) (node (lf 169328347856916) (lf 1130507969201946632) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 7231979443291280621590) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 5972959255) (lf 963870381587251254) (lf 5972959255) (lf 5972959255)) (node (lf 1441187619047604256) (lf 1130493677161185312) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584129097) (lf 8191291225207982391364) (lf 7584129097) (lf 7584129097)) (lf 3441023)) (node (node (lf 2886000675) (lf 109958276907066) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 1130512371275055172) (lf 5436416071) (lf 5436416071)) (lf 2056371) (lf 1080990361923141643)) (node (node (lf 90068884532267570048622602) (lf 8486466154184659615816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 7010429357724455305228) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 8412724189696705167388)))) (node (node (node (node (lf 548869) (lf 7379517379178834346028) (lf 548869) (lf 548869)) (node (lf 103915728511117) (lf 119853881704532) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470487) (lf 7674521155976508391444) (lf 52232641470487) (lf 52232641470487)) (lf 3244315)) (node (node (lf 647215) (lf 7379562419573154644020) (lf 647215) (lf 647215)) (node (lf 11437512784544503480342) (lf 1130514566540247052) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622460577) (lf 7010555471708161441828) (lf 123709622460577) (lf 123709622460577)) (lf 3260747)) (node (node (lf 18143888236565) (lf 8412616117599299239990) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 1130514568150859812) (lf 5033730115) (lf 5033730115)) (lf 62129856929839) (lf 1035922479140667399)) (node (node (lf 12148056227) (lf 1080990361923141690) (lf 12148056227) (lf 12148056227)) (node (lf 119311039013001) (lf 6493920521460625080328) (lf 119311039013001) (lf 119311039013001)) (lf 17181884600) (lf 819740897981153308))) (node (node (node (lf 106663500726404) (lf 7896071249239915102252) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 8412724221582542372950) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 855785094202769428) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 1812127763) (lf 981883680853753908) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 1130488178931875862) (lf 12953526455) (lf 12953526455)) (node (lf 1035953273856082082) (lf 8781505956480817807402) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457381)) (node (node (lf 846764701413228684) (lf 8412697182392592056374) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 1130511270018580522) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1974385) (lf 5637619723)) (node (node (lf 10847144912192639614982) (lf 8043744292016778559552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624713357) (lf 828750301493461000) (lf 13624713357) (lf 13624713357)) (lf 210014103650366) (lf 864776895999770652))) (node (node (node (lf 13221601413) (lf 8043744281021662281772) (lf 13221601413) (lf 13221601413)) (node (lf 3959857203) (lf 8855473108646722584676) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 828750302432985110) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 98966516703378) (lf 8412724202890844700724) (lf 98966516703378) (lf 98966516703378)) (node (lf 12684992669) (lf 1130493676758532122) (lf 12684992669) (lf 12684992669)) (node (lf 131407143526599) (lf 936859785516154954) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 6509830173) (lf 981890277923356730) (lf 6509830173) (lf 6509830173)) (node (lf 127007083520195) (lf 138001998348358) (lf 127007083520195) (lf 127007083520195)) (lf 974931) (lf 125351037141003)) (node (node (lf 12416589961) (lf 8855473088855513284672) (lf 12416589961) (lf 12416589961)) (node (lf 7449731143) (lf 8191237149027105013768) (lf 7449731143) (lf 7449731143)) (lf 3318163) (lf 1026906483659014172))) (node (node (node (lf 352267) (lf 819754093865517108) (lf 352267) (lf 352267)) (node (lf 99517816152213) (lf 1130517864806744072) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087639) (lf 828753601236353050) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 5972860937) (lf 1035927976698921014) (lf 5972860937) (lf 5972860937)) (node (lf 175926222913568) (lf 138001058627616) (lf 175926222913568) (lf 175926222913568)) (lf 61030076604459) (lf 774704900767711243)) (node (node (lf 11208532131) (lf 125351037141050) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1130514570432561222) (lf 5436416069) (lf 5436416069)) (lf 1126035161941164210) (lf 774704903452196892)) (node (node (lf 1409195) (lf 8855419050058031251528) (lf 1409195) (lf 1409195)) (node (lf 6107586627) (lf 7674512144379207122956) (lf 6107586627) (lf 6107586627)) (lf 3293453) (lf 1026906484061798428)))) (node (node (node (node (lf 286731) (lf 8264961094718503436332) (lf 286731) (lf 286731)) (node (lf 8707709976289488486540) (lf 123152416637012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038389123694614) (lf 828750302298767380) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522845)) (node (node (lf 3288473613) (lf 8265006135112823734324) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1130485979774369812) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564843680) (lf 855785095410728998) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342673)) (node (node (lf 1946378261) (lf 963870381587464246) (lf 1946378261) (lf 1946378261)) (node (lf 13356277955) (lf 1130500274633703462) (lf 13356277955) (lf 13356277955)) (lf 61030076833871) (lf 900818886352863243)) (node (node (lf 11611185285) (lf 8043681241621995257920) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 7674512142180183867400) (lf 1663051) (lf 1663051)) (lf 2056411) (lf 7896026204447548293148))) (node (node (node (lf 4630585349) (lf 864785693569187884) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 8855473100950141190230) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709622509769) (lf 972878684514615316) (lf 123709622509769) (lf 123709622509769)) (lf 3309867)) (node (node (lf 14161191059) (lf 98963160727604) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 1130496975025029142) (lf 1515701) (lf 1515701)) (node (lf 129757741859012) (lf 891817192172601406) (lf 129757741859012) (lf 129757741859012)) (lf 3309929)) (node (node (lf 1319063) (lf 8412724203990356328502) (lf 1319063) (lf 1319063)) (node (lf 15369543875) (lf 1130525563669954602) (lf 15369543875) (lf 15369543875)) (lf 7583965233) (lf 7114014731)) (node (node (lf 15503515811) (lf 8855401031261475225664) (lf 15503515811) (lf 15503515811)) (node (lf 114362766885004) (lf 828753600028393480) (lf 114362766885004) (lf 114362766885004)) (lf 2105537) (lf 8486367050803601473564))) (node (node (node (lf 73735) (lf 981879283881033772) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 1130485978969063432) (lf 12282405043) (lf 12282405043)) (node (lf 1126020317460381850) (lf 7969786155846221561878) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359031)) (node (node (lf 5838921751) (lf 8486529193584326639668) (lf 5838921751) (lf 5838921751)) (node (lf 4362592315) (lf 138001058578458) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720846502) (lf 1071971072872398928) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619)) (node (node (lf 12953329821) (lf 105560230330426) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575462789314) (lf 138004682702958) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 679987) (lf 1035945568885194759)) (node (node (lf 101166882275464) (lf 1008916274136907848) (lf 101166882275464) (lf 101166882275464)) (node (lf 12396716465226540187664) (lf 5534689831825006821388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3514795) (lf 8043744272225569259548))) (node (node (node (lf 9887580933094851559428) (lf 8412535051706494795828) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 828761849185206420) (lf 1130484879725854732) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025195735) (lf 828753601639006240) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 1261056276323024904) (lf 864791189650931766) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115691323553) (lf 1130514567882424352) (lf 106115691323553) (lf 106115691323553)) (lf 1630361895557480490) (lf 864776894657298443)) (node (node (lf 11476983971) (lf 981902372551442490) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 1130517869235929162) (lf 5973352521) (lf 5973352521)) (lf 974903) (lf 8855211860285916020764)) (node (node (lf 26941055131685) (lf 1035937872572366920) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 828752500785184780) (lf 14698569923) (lf 14698569923)) (lf 3244303) (lf 7084360466799689891884)))) (node (node (node (node (lf 548899) (lf 864785690750566444) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 1080989262411497556) (lf 3288719399) (lf 3288719399)) (node (lf 122610110881943) (lf 6493992585651732906004) (lf 122610110881943) (lf 122610110881943)) (lf 3195173)) (node (node (lf 5435957257) (lf 8855301945472603127860) (lf 5435957257) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 1130496974890811412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 936849888703545382) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 88521223397517) (lf 1035927976699134006) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1130512369261789222) (lf 13624729795) (lf 13624729795)) (lf 7449927727) (lf 1035926877187244043)) (node (node (lf 15369281669) (lf 8855337980866691924032) (lf 15369281669) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 828744803935240200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105581) (lf 8486322014807327686684))) (node (node (node (lf 4630683653) (lf 8486403088396713525292) (lf 4630683653) (lf 4630683653)) (node (lf 91882494649641645491191824) (lf 8855446081551400173658) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123159866687688) (lf 8781505944386189901844) (lf 123159866687688) (lf 123159866687688)) (lf 3457325)) (node (node (lf 1220629) (lf 8486466143189543338036) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 1130511268676403222) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 129757741613220) (lf 1071961177267748926) (lf 129757741613220) (lf 129757741613220)) (lf 3441003)) (node (node (lf 1564827) (lf 8486529194683838267446) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1130511270421233712) (lf 1630279) (lf 1630279)) (lf 132507057660081) (lf 1035933474257109003)) (node (node (lf 12416508069) (lf 8412724209487914467392) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (lf 3187075) (lf 8043681221830785957916))) (node (node (node (lf 1122313) (lf 8855446056262632734764) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1130494775062216712) (lf 12282388627) (lf 12282388627)) (node (lf 794709) (lf 936849887629803542) (lf 794709) (lf 794709)) (lf 3359035)) (node (node (lf 2214780949) (lf 1080962874132480052) (lf 2214780949) (lf 2214780949)) (node (lf 11732417495893935570990) (lf 1130514567479771162) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9076870067985174806694) (lf 7674737351848366751806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 123158188531868) (lf 981894675969933370) (lf 123158188531868) (lf 123158188531868)) (node (lf 44535120453701) (lf 1130517868430622782) (lf 44535120453701) (lf 44535120453701)) (lf 2023635) (lf 1035953265466703879)) (node (node (lf 58827831877675) (lf 1080973869248577608) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079633) (lf 6124985642184786214924) (lf 16175079633) (lf 16175079633)) (lf 3211529) (lf 8265123215508996046876))) (node (node (node (lf 11611119757) (lf 864790088797077556) (lf 11611119757) (lf 11611119757)) (node (lf 30239992635415) (lf 1130493675819008012) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338081) (lf 972878685319921696) (lf 6510338081) (lf 6510338081)) (lf 3162439)) (node (node (lf 10404224881745549475850) (lf 8412580088802280210486) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 7121298999747529801888) (lf 1130534359092019232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175177901) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 1035947767908483130) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 1130522267685158992) (lf 119310502125765) (lf 119310502125765)) (lf 2023639) (lf 7379508363183486566428)) (node (node (lf 1351106279510458404) (lf 1008923970718318676) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933397) (lf 7010528436916257636364) (lf 5704933397) (lf 5704933397)) (lf 3227927) (lf 8043591158634331406380))))) (node (node (node (node (node (lf 90117) (lf 8855247897879028072492) (lf 90117) (lf 90117)) (node (lf 97318390292621) (lf 1008926169741606996) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 6493929535256949604372) (lf 52232775721031) (lf 52232775721031)) (lf 3490073)) (node (node (lf 647185) (lf 1035926877187293236) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 1130507969470382092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025179345) (lf 828755800930730020) (lf 123710025179345) (lf 123710025179345)) (lf 3342663)) (node (node (lf 120407060603027) (lf 7896107283534492270646) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602263833815416992) (lf 1130507971080994852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 62129856929895) (lf 94561892663307)) (node (node (lf 10773348923200854310916) (lf 1080987063388209210) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311039013061) (lf 1130534363252768862) (lf 119311039013061) (lf 119311039013061)) (lf 16577667257) (lf 8486313007608072929308))) (node (node (node (lf 1335443) (lf 94565114003500) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 8486484176279750525014) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 7674611227969055965204) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260711)) (node (node (lf 1543675923) (lf 900818888634728500) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1130517865612050452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 7010555475006696325162) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 103914654638221) (lf 8412679167994082541622) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 1130500274902138922) (lf 1613893) (lf 1613893)) (lf 1966319) (lf 1026920777309929483)) (node (node (lf 56628540203047) (lf 1035933474257272896) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415749) (lf 7231817306008113594376) (lf 14027415749) (lf 14027415749)) (lf 210014640652382) (lf 981870486714007580))) (node (node (node (lf 13221568645) (lf 1035922479140995116) (lf 13221568645) (lf 13221568645)) (node (lf 16174817457) (lf 1035951066711900256) (lf 16174817457) (lf 16174817457)) (node (lf 6107521051) (lf 8191291198819703324692) (lf 6107521051) (lf 6107521051)) (lf 3309873)) (node (node (lf 99516339626117) (lf 8486484157588052852788) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 1130525562327777302) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 1071964475802632260) (lf 61029808365607) (lf 61029808365607)) (lf 3375473)) (node (node (lf 999903581619568790) (lf 900825483422728250) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821732469624815622) (lf 1130525564072607792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153054011731607728) (lf 117653516222471)) (node (node (lf 12416589989) (lf 1026926275271098432) (lf 12416589989) (lf 12416589989)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (lf 3260675) (lf 963856087936303132))) (node (node (node (lf 13422895236) (lf 819754092120686644) (lf 13422895236) (lf 13422895236)) (node (lf 1387137825643986964) (lf 1130511267736879112) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 7305766419586253045782) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 5972877321) (lf 981884780365168694) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 1130494776672829472) (lf 175926223028272) (lf 175926223028272)) (lf 197918938923080) (lf 3473791)) (node (node (lf 3422871587) (lf 1080973869248479290) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 1130514570298343492) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 6641602571436743295004)) (node (node (lf 90068884532267569981440010) (lf 963880278534307912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 3195149) (lf 8486511165991677591580)))) (node (node (node (node (lf 286727) (lf 819749695819005996) (lf 286727) (lf 286727)) (node (lf 6936768500368374268044) (lf 1080983764853276756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 7969669061156398088212) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 9961593105863934033926) (lf 864790090139303988) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101717107957911) (lf 1130517865075179532) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345441441) (lf 936849888569327652) (lf 141302345441441) (lf 141302345441441)) (lf 3178833)) (node (node (lf 18143888236557) (lf 8486403093894271664182) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1130525563267301412) (lf 5033746499) (lf 5033746499)) (lf 7584211047) (lf 1035922479140667403)) (node (node (lf 15369281699) (lf 131948912394298) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 828743704423596040) (lf 936859236700815496) (lf 936859236700815496)) (lf 140753998905528) (lf 7084369465202851627036))) (node (node (node (lf 1089541) (lf 8043645201829859950636) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 8486511197877514797142) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 882806691967041556) (lf 5973401685) (lf 5973401685)) (lf 3195179)) (node (node (lf 10134659219) (lf 1008905279020630068) (lf 10134659219) (lf 10134659219)) (node (lf 1515703) (lf 1130491477466808342) (lf 1515703) (lf 1515703)) (node (lf 1876069) (lf 936849889374634032) (lf 1876069) (lf 1876069)) (lf 3539301)) (node (node (lf 846763051944411276) (lf 8486484158687564480566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681115941660810297348) (lf 1130512369530224682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584211025) (lf 125351036928011)) (node (node (lf 10847144912193109417990) (lf 8412679173491640680512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027366541) (lf 7305631303900850290696) (lf 14027366541) (lf 14027366541)) (lf 1720439936224313406) (lf 7896071240443822080028))) (node (node (node (lf 11074183301) (lf 8265105209906579554348) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 1080990361923174502) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 7010483406417541988374) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473717)) (node (node (lf 98966046916740) (lf 8486511179185817124916) (lf 98966046916740) (lf 98966046916740)) (node (lf 864795044384964764) (lf 1130494776270176282) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 135805726941383) (lf 1071967774337515594) (lf 135805726941383) (lf 135805726941383)) (lf 3391859)) (node (node (lf 4362346513) (lf 1008911876090232890) (lf 4362346513) (lf 4362346513)) (node (lf 127008023060679) (lf 138002266783818) (lf 127008023060679) (lf 127008023060679)) (lf 974899) (lf 126450682986507)) (node (node (lf 101166882275492) (lf 1080969471202246720) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (lf 3350935) (lf 1035913683047972892))) (node (node (node (lf 614411) (lf 7896026217641687826484) (lf 614411) (lf 614411)) (node (lf 103915996881045) (lf 1130522262853320712) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087631) (lf 882806692369694746) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 5972959241) (lf 100062672142390) (lf 5972959241) (lf 5972959241)) (node (lf 106115691421873) (lf 1130507970812559392) (lf 106115691421873) (lf 106115691421873)) (lf 1630363545429098570) (lf 810733698323546123)) (node (node (lf 11476967587) (lf 126450682986554) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1130517868967493702) (lf 44535120437257) (lf 44535120437257)) (lf 2023543) (lf 7895981168451274506268)) (node (node (lf 11544125602) (lf 8412724213885960978504) (lf 11544125602) (lf 11544125602)) (node (lf 14698602707) (lf 7969660049559096819724) (lf 14698602707) (lf 14698602707)) (lf 3326221) (lf 1035913683316555804)))) (node (node (node (node (lf 548875) (lf 8486322023603420708908) (lf 548875) (lf 548875)) (node (lf 8707709974640019669132) (lf 1080987063388209236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441748167) (lf 7674566191972782178324) (lf 119311441748167) (lf 119311441748167)) (lf 3178785)) (node (node (lf 5435957261) (lf 8412580087702768582708) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 1130488178797658132) (lf 135802102669463) (lf 135802102669463)) (node (lf 1153045214162190496) (lf 882806693175001126) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3473749)) (node (node (lf 18143888187405) (lf 981884780365381686) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 138001058676774) (lf 13624713411) (lf 13624713411)) (lf 7449960527) (lf 98961684070411)) (node (node (lf 15369347237) (lf 8412616123096857378880) (lf 15369347237) (lf 15369347237)) (node (lf 58829979639883) (lf 8191020976244990836744) (lf 58829979639883) (lf 58829979639883)) (lf 2105595) (lf 8043600157037493141532))) (node (node (node (lf 2483134469) (lf 900814489111822380) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446929) (lf 8412724223781565628506) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272279) (lf 7305766418486741418004) (lf 15101272279) (lf 15101272279)) (lf 3375405)) (node (node (lf 12013723795) (lf 1080962874132299828) (lf 12013723795) (lf 12013723795)) (node (lf 1581241) (lf 1130500273559961622) (lf 1581241) (lf 1581241)) (node (lf 129757741858980) (lf 936853188446388286) (lf 129757741858980) (lf 129757741858980)) (lf 3342697)) (node (node (lf 1564833) (lf 8486511180285328752694) (lf 1564833) (lf 1564833)) (node (lf 15369576645) (lf 1130534359763107882) (lf 15369576645) (lf 15369576645)) (lf 1657386792661942320) (lf 131948912001035)) (node (node (lf 15503646887) (lf 8265123235300205346880) (lf 15503646887) (lf 15503646887)) (node (lf 129756332376204) (lf 855785093397463048) (lf 129756332376204) (lf 129756332376204)) (lf 17248952545) (lf 864776897476165660))) (node (node (node (lf 188423) (lf 8412724198492798189612) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1130488177992351752) (lf 12148170915) (lf 12148170915)) (node (lf 794715) (lf 855785094336987158) (lf 794715) (lf 794715)) (lf 3408183)) (node (node (lf 10256777044238822162438) (lf 1026919678201331764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 1130507970409906202) (lf 4362592311) (lf 4362592311)) (node (lf 1071983720075411622) (lf 1071978769453793374) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251)) (node (node (lf 15100813469) (lf 1080969471201902650) (lf 15100813469) (lf 15100813469)) (node (lf 126458200129735) (lf 1130511271360757822) (lf 126458200129735) (lf 126458200129735)) (lf 1666396739890462770) (lf 1035947767908483083)) (node (node (lf 101166882259080) (lf 1026930672914825288) (lf 101166882259080) (lf 101166882259080)) (node (lf 101553901350691461298454544) (lf 5682263784414951669772) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3547567) (lf 8265105201110486532124))) (node (node (node (lf 9887652990688889487364) (lf 8486322028001467220020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846776247694688404) (lf 1130485979237498892) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123160269373654) (lf 855785095008075808) (lf 123160269373654) (lf 123160269373654)) (lf 3195205)) (node (node (lf 1269787) (lf 7896071254737473241142) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 1130517866417356832) (lf 141300197744817) (lf 141300197744817)) (lf 13355938164155175485482) (lf 85767544340491)) (node (node (lf 12013887651) (lf 1008923970718318650) (lf 12013887651) (lf 12013887651)) (node (lf 5436416009) (lf 1130522267282505802) (lf 5436416009) (lf 5436416009)) (lf 7986798647) (lf 6715425576528734748700)) (node (node (lf 26941055131661) (lf 8855473093253559795784) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7010501415318493364236) (lf 14698569875) (lf 14698569875)) (lf 3260687) (lf 7379508371979579588652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306401324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 126450951569492) (lf 4228259887) (lf 4228259887)) (node (lf 119311441649815) (lf 7674584206371291693076) (lf 119311441649815) (lf 119311441649815)) (lf 3227941)) (node (node (lf 3288604689) (lf 900818887158333492) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925158) (lf 1130500273425743892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806307) (lf 972878685722574886) (lf 6778806307) (lf 6778806307)) (lf 3408215)) (node (node (lf 103914654638235) (lf 100062672355382) (lf 103914654638235) (lf 103914654638235)) (node (lf 14161600707) (lf 1130514568285077542) (lf 14161600707) (lf 14161600707)) (lf 110620845065368920025317422) (lf 98963160465419)) (node (node (lf 125906229502117) (lf 963875879145603136) (lf 125906229502117) (lf 125906229502117)) (node (lf 12175328519692063694858) (lf 7010438362724686807048) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 2105533) (lf 8855256896282189807644))) (node (node (node (lf 4630814725) (lf 900814490588217388) (lf 4630814725) (lf 4630814725)) (node (lf 11216124835161333678096) (lf 8855473103149164445786) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 7674728321559367811092) (lf 1794139) (lf 1794139)) (lf 3522861)) (node (node (lf 3557007381) (lf 963869283418030132) (lf 3557007381) (lf 3557007381)) (node (lf 1414164371814563866) (lf 1130512368188047382) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 891820490707484740) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 1826971) (lf 1026920777712959542) (lf 1826971) (lf 1826971)) (node (lf 56630687899719) (lf 1130512369932877872) (lf 56630687899719) (lf 56630687899719)) (lf 141303419117745) (lf 105560230330375)) (node (node (lf 11208532105) (lf 8486511185782886891584) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)) (lf 3195139) (lf 8265042150715703230492))) (node (node (node (lf 1140924421) (lf 1026915280154820652) (lf 1140924421) (lf 1140924421)) (node (lf 819754100241744018) (lf 1130496974085505032) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794653) (lf 972878684648833046) (lf 794653) (lf 794653)) (lf 3391803)) (node (node (lf 1543675913) (lf 864791188308705334) (lf 1543675913) (lf 1543675913)) (node (lf 12886466742) (lf 1130517866014703642) (lf 12886466742) (lf 12886466742)) (node (lf 7584145509) (lf 8781650082664010203198) (lf 7584145509) (lf 7584145509)) (lf 3359103)) (node (node (lf 1335331) (lf 1008916274136809530) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 1130522266477199422) (lf 4899528773) (lf 4899528773)) (lf 2023603) (lf 1035953265466703883)) (node (node (lf 58827831894059) (lf 8043744296414825070664) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353737) (lf 6272559594774731063308) (lf 132506252353737) (lf 132506252353737)) (lf 3227913) (lf 8412697168098940895260))) (node (node (node (lf 94568470126724) (lf 900818886352912436) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307581975) (lf 1130494775330652172) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018385) (lf 999900283084193824) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 10404368996933625331722) (lf 8486367065097252634678) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9445602264933595545776) (lf 1130494776941264932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1941733) (lf 85769020735499)) (node (node (lf 55528894275619) (lf 119853881704506) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514274869385) (lf 1130525566220091472) (lf 110514274869385) (lf 110514274869385)) (lf 2023607) (lf 810733700471226396)) (node (node (lf 1351106279510458380) (lf 1026938369496236116) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5973385237) (lf 828759097855049740) (lf 5973385237) (lf 5973385237)) (lf 3277079) (lf 8264952087519248678956))))) (node (node (node (node (node (lf 155653) (lf 819749694074175532) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 1026940568519524436) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 828744804740546580) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 385035) (lf 98963160514612) (lf 385035) (lf 385035)) (node (lf 11437512784544503578646) (lf 1130511268005314572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025179297) (lf 7010528450110397169700) (lf 123710025179297) (lf 123710025179297)) (lf 3162443)) (node (node (lf 119857237680274) (lf 8043681236124437119030) (lf 119857237680274) (lf 119857237680274)) (node (lf 1597507) (lf 1130511269615927332) (lf 1597507) (lf 1597507)) (lf 7584211051) (lf 94563637493771)) (node (node (lf 10773348927598900822020) (lf 125351439925306) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 5460866824533992112136) (lf 114912455598217) (lf 114912455598217)) (lf 17248755897) (lf 810733701947621404))) (node (node (node (lf 1597587) (lf 7379562415175108132908) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 981902373625217110) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 7010555462912068419604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309863)) (node (node (lf 1812111379) (lf 8855337974269622157364) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 1130525562193559572) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 1071957877793341482) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 720662262378037388) (lf 8486466144289054965814) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 138001058709546) (lf 55531042054213) (lf 55531042054213)) (lf 16108085478) (lf 1080963973643681803)) (node (node (lf 10846928735012479320070) (lf 105560230494272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906513099) (lf 7674539163777948139528) (lf 15906513099) (lf 15906513099)) (lf 210014640652350) (lf 1008892084880883740))) (node (node (node (lf 10000375941) (lf 94565114216492) (lf 10000375941) (lf 10000375941)) (node (lf 131954281685164) (lf 8855473106447699329120) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232909905947) (lf 8781587009179482718228) (lf 52232909905947) (lf 52232909905947)) (lf 3375413)) (node (node (lf 810733704834072708) (lf 981883681927544884) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 1130534358420930582) (lf 12685058221) (lf 12685058221)) (node (lf 56631493189671) (lf 936857586492899398) (lf 56631493189671) (lf 56631493189671)) (lf 3457393)) (node (node (lf 1318945) (lf 105558753935418) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1130534360165761072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1153054011597390000) (lf 117653516222475)) (node (node (lf 11879620745) (lf 8855464081656258527296) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 7453367386077380771848) (lf 7449731147) (lf 7449731147)) (lf 3285391) (lf 981870486714220572))) (node (node (node (lf 106507) (lf 7084369478396991160372) (lf 106507) (lf 106507)) (node (lf 169328347742228) (lf 1130512367248523272) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338139) (lf 7969849206241004863510) (lf 6510338139) (lf 6510338139)) (lf 3350935)) (node (node (lf 2214764553) (lf 1008906378532044854) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028256) (lf 1130496975696117792) (lf 175926223028256) (lf 175926223028256)) (lf 197919610011720) (lf 3506559)) (node (node (lf 6644097059) (lf 119852807913530) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 1130525565414785092) (lf 48933166964745) (lf 48933166964745)) (lf 1859763) (lf 6715389547731715719196)) (node (node (lf 11544125602) (lf 8855401035659521736776) (lf 11544125602) (lf 11544125602)) (node (lf 5839151171) (lf 7305577262904345001996) (lf 5839151171) (lf 5839151171)) (lf 3244301) (lf 1008892085552283676)))) (node (node (node (node (lf 548871) (lf 7896026213243641315372) (lf 548871) (lf 548871)) (node (lf 8707709976289488486564) (lf 1026943867054456916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151126) (lf 7674539170375017906196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 1140957193) (lf 7896071253637961613364) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 1130525561656688652) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564909264) (lf 828755801064947750) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211601)) (node (node (lf 2214830107) (lf 900819988146356278) (lf 2214830107) (lf 2214830107)) (node (lf 5570650179) (lf 1130534359360454692) (lf 5570650179) (lf 5570650179)) (lf 7584211023) (lf 98959939239947)) (node (node (lf 125905692565667) (lf 900825484228100160) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211819656) (lf 7010429355525432049672) (lf 972891882211819656) (lf 972891882211819656)) (lf 16510550200) (lf 7379517370382741323804))) (node (node (node (lf 872488965) (lf 8265006130714777223212) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 8855446079352376918102) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401673) (lf 891813891221798932) (lf 5973401673) (lf 5973401673)) (lf 3244331)) (node (node (lf 10403094675) (lf 1026919677798547508) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 1130493676490096662) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 1071957878195994672) (lf 6778560549) (lf 6778560549)) (lf 3178857)) (node (node (lf 846764701413179532) (lf 981884781439172662) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940565910847266820) (lf 1130514568553513002) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7584210993) (lf 126450682773515)) (node (node (lf 88859811120685952352403462) (lf 8486466149786613104704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513037) (lf 7674566185375712411656) (lf 15906513037) (lf 15906513037)) (lf 2105585) (lf 8043645193033766928412))) (node (node (node (lf 13221666949) (lf 8265123224305089069100) (lf 13221666949) (lf 13221666949)) (node (lf 3691405347) (lf 1130480481410842632) (lf 3691405347) (lf 3691405347)) (node (lf 1126021967331868826) (lf 7674566193072293806102) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3506485)) (node (node (lf 98966516703364) (lf 1008905279691817012) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564735) (lf 1130496975293464602) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 972891881070067792) (lf 131407143297191) (lf 131407143297191)) (lf 3424627)) (node (node (lf 6510092321) (lf 1026926274868150330) (lf 6510092321) (lf 6510092321)) (node (lf 117661167575234) (lf 138002669437008) (lf 117661167575234) (lf 117661167575234)) (lf 811091) (lf 7114227723)) (node (node (lf 96768164659336) (lf 963880277192114248) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712209) (lf 7674755336560062316552) (lf 1712209) (lf 1712209)) (lf 3449251) (lf 85769021194268))) (node (node (node (lf 1155085) (lf 8043600170231632674868) (lf 1155085) (lf 1155085)) (node (lf 846777897163571364) (lf 1130525561388253192) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376054863) (lf 936849887898239002) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 1261056276323024916) (lf 1080963973643714614) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691389105) (lf 1130511269347491872) (lf 106115691389105) (lf 106115691389105)) (lf 1630363545429098538) (lf 819740897712504843)) (node (node (lf 12013838499) (lf 7114227770) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1130525565549002822) (lf 5973286981) (lf 5973286981)) (lf 974951) (lf 8043555121041219354652)) (node (node (lf 1400994) (lf 8855446071655795523656) (lf 1400994) (lf 1400994)) (node (lf 14430134467) (lf 8191020978444014092300) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 8855473069064303984668)))) (node (node (node (node (lf 286739) (lf 819749697295401004) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 1035953265466703956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441748119) (lf 7969714097152671875092) (lf 119311441748119) (lf 119311441748119)) (lf 3522851)) (node (node (lf 2214731785) (lf 8486367063997741006900) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 1130491477332590612) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 891813892429758502) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 2214830101) (lf 1008906378532257846) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 1130507971215212582) (lf 14161584323) (lf 14161584323)) (lf 7449960495) (lf 1008905279020367883)) (node (node (lf 12148056197) (lf 8486403099391829803072) (lf 12148056197) (lf 12148056197)) (node (lf 58829979607107) (lf 8781316786604770230280) (lf 58829979607107) (lf 58829979607107)) (lf 2056429) (lf 8264961085922410414108))) (node (node (node (lf 4630618117) (lf 7896107278036934131756) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 8486511200076538052698) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14564384969) (lf 7674701299961603538964) (lf 14564384969) (lf 14564384969)) (lf 3391789)) (node (node (lf 14161207443) (lf 8043744285419708792884) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 138001058545686) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909249589412) (lf 972881985465417790) (lf 125909249589412) (lf 125909249589412)) (lf 3359083)) (node (node (lf 1826977) (lf 1008906379203444790) (lf 1826977) (lf 1826977)) (node (lf 15369543813) (lf 138001058758704) (lf 15369543813) (lf 15369543813)) (lf 141303419363505) (lf 105558753935371)) (node (node (lf 126456052375714) (lf 981890278997311552) (lf 126456052375714) (lf 126456052375714)) (node (lf 129755929673868) (lf 882806691161735176) (lf 129755929673868) (lf 129755929673868)) (lf 17248952513) (lf 900805693018800156))) (node (node (node (lf 319495) (lf 8486511174787770613804) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 1130491476527284232) (lf 12148170899) (lf 12148170899)) (node (lf 745557) (lf 882806692101259286) (lf 745557) (lf 745557)) (lf 3424567)) (node (node (lf 14429905047) (lf 1035926877456089140) (lf 14429905047) (lf 14429905047)) (node (lf 4228341815) (lf 1130511268944838682) (lf 4228341815) (lf 4228341815)) (node (lf 1108012517094375590) (lf 7305793463174249873470) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 15101075617) (lf 109956800512058) (lf 15101075617) (lf 15101075617)) (node (lf 126458200121538) (lf 1130512370872401982) (lf 126458200121538) (lf 126458200121538)) (lf 2056439) (lf 1026943867054456843)) (node (node (lf 1400875) (lf 1035937872303784008) (lf 1400875) (lf 1400875)) (node (lf 15101206729) (lf 5903624713299868942348) (lf 15101206729) (lf 15101206729)) (lf 3383707) (lf 8486466129995403804700))) (node (node (node (lf 10537246853) (lf 819754095341912116) (lf 10537246853) (lf 10537246853)) (node (lf 846777897163456660) (lf 1130488178260787212) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1843297) (lf 891813892027105312) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 32437539397651) (lf 8043645207327418089526) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557105825) (lf 1130522264463933472) (lf 106115557105825) (lf 106115557105825)) (lf 16175177957) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 1008926169741606970) (lf 15235113123) (lf 15235113123)) (node (lf 5973286921) (lf 1130525565817438282) (lf 5973286921) (lf 5973286921)) (lf 7986667575) (lf 810733698726395932)) (node (node (lf 24741897609229) (lf 1080973869248757832) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 828753600296828940) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293455) (lf 810742496564248620)))) (node (node (node (node (lf 1204357) (lf 94563637608492) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 1080990361923141716) (lf 7449485359) (lf 7449485359)) (node (lf 135804250415255) (lf 828753600833699860) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 5436088337) (lf 7896107282434980642868) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925142) (lf 1130507970007253012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 999900283486847014) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 86322065875085) (lf 1080963973643927606) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1130517866820010022) (lf 15235342531) (lf 15235342531)) (lf 16108085478) (lf 1080962874132037643)) (node (node (lf 8412526040113556504708) (lf 981890277923520576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 7305586267904576503816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941693) (lf 864776894657544220))) (node (node (node (lf 9463472261) (lf 981879282807242796) (lf 9463472261) (lf 9463472261)) (node (lf 12953460909) (lf 1080983764853407834) (lf 12953460909) (lf 12953460909)) (node (lf 6376087635) (lf 7674737328758622568468) (lf 6376087635) (lf 6376087635)) (lf 3178801)) (node (node (lf 5704491029) (lf 8855401024664405458996) (lf 5704491029) (lf 5704491029)) (node (lf 1414162721943142426) (lf 1130514567211335702) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7449927751) (lf 909834889216999492) (lf 7449927751) (lf 7449927751)) (lf 3539307)) (node (node (lf 1564823) (lf 1035927976967716918) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 1130514568956166192) (lf 56630687948871) (lf 56630687948871)) (lf 1153054011731837136) (lf 105560230330379)) (node (node (lf 12416589991) (lf 1008911876761583680) (lf 12416589991) (lf 12416589991)) (node (lf 6376005711) (lf 972878683709308936) (lf 6376005711) (lf 6376005711)) (lf 3219847) (lf 8412616103305648078876))) (node (node (node (lf 4899086345) (lf 1035922479409578028) (lf 4899086345) (lf 4899086345)) (node (lf 1482805) (lf 1130500272620437512) (lf 1482805) (lf 1482805)) (node (lf 696349) (lf 999900282413105174) (lf 696349) (lf 696349)) (lf 3440955)) (node (node (lf 5972877333) (lf 900819985864540214) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 1130525562596212762) (lf 1581121) (lf 1581121)) (node (lf 6913040457) (lf 7674737355146901635140) (lf 6913040457) (lf 6913040457)) (lf 3383707)) (node (node (lf 2617548835) (lf 1026930672914726970) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1130525565012131902) (lf 40136939708425) (lf 40136939708425)) (lf 2056419) (lf 1080989262411497483)) (node (node (lf 90067113590792198824411146) (lf 8265105225299742343240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429430984) (lf 6493920523659648335884) (lf 131956429430984) (lf 131956429430984)) (lf 3293449) (lf 8486484144393913319452))) (node (node (node (lf 139275) (lf 98961684119604) (lf 139275) (lf 139275)) (node (lf 65425170161687) (lf 1130496974353940492) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690018337) (lf 1071957877122252832) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)) (node (node (lf 10404369013426366930954) (lf 864791191127326774) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 9445602264933595545760) (lf 1130496975964553252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15906676909) (lf 1080949679992307723)) (node (node (lf 29140078338053) (lf 1026943867054456890) (lf 29140078338053) (lf 29140078338053)) (node (lf 119311039013063) (lf 1130534362313244752) (lf 119311039013063) (lf 119311039013063)) (lf 16577781975) (lf 7896017197248293535772)) (node (node (lf 1351104630041640972) (lf 1035945568885194836) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 7010555458514021908492) (lf 48933972254741) (lf 48933972254741)) (lf 3293463) (lf 8412526040109193527340))))) (node (node (node (node (node (lf 286725) (lf 7084369473998944649260) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 1035947767908483156) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 647175) (lf 1080962874132086836) (lf 647175) (lf 647175)) (node (lf 11437512780695877238806) (lf 1130512367516958732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345441489) (lf 828759099465662500) (lf 141302345441489) (lf 141302345441489)) (lf 3195211)) (node (node (lf 1286173) (lf 8265042165009354391606) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1130512369127571492) (lf 4765294659) (lf 4765294659)) (lf 62129856929871) (lf 981879282806915079)) (node (node (lf 11611185315) (lf 126450951569466) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 7674476113383164837896) (lf 119310502109321) (lf 119310502109321)) (lf 17181884632) (lf 8855247889082935050268))) (node (node (node (lf 1597603) (lf 864785692092792876) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 8855419057754612645974) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 7674638249566820237332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326247)) (node (node (lf 5570207763) (lf 963869282075836468) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 1130534358286712852) (lf 12953526455) (lf 12953526455)) (node (lf 15504007331) (lf 7231979454286396899370) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 846764701413228692) (lf 8265123229802647207990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953868501719538221060) (lf 1130507971483648042) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1958118) (lf 105557411708939)) (node (node (lf 10847144907794593103878) (lf 1080969471202066496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027415693) (lf 6493974564656153624584) (lf 14027415693) (lf 14027415693)) (lf 210014640521278) (lf 85769020981276))) (node (node (node (lf 11074117765) (lf 1080958476085788716) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 1080987063388291168) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 6493974572352735019030) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 85771907383428) (lf 8855419039062914973748) (lf 85771907383428) (lf 85771907383428)) (node (lf 12685058205) (lf 1130491477735243802) (lf 12685058205) (lf 12685058205)) (node (lf 61029808136231) (lf 1071965575314260038) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)) (node (node (lf 4362346525) (lf 963875879145439290) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 138001461477438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974947) (lf 119852807913483)) (node (node (lf 12416491657) (lf 1035933474525855808) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 7674728314962298044424) (lf 6375989319) (lf 6375989319)) (lf 3293443) (lf 1008892084881096732))) (node (node (node (lf 221195) (lf 7379517383576880857140) (lf 221195) (lf 221195)) (node (lf 101716973740181) (lf 1130514566271811592) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338135) (lf 8781505945485701529622) (lf 6510338135) (lf 6510338135)) (lf 3375425)) (node (node (lf 5972959253) (lf 1026920777309962294) (lf 5972959253) (lf 5972959253)) (node (lf 1441187619047604256) (lf 1130500274231050272) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 61030076801067) (lf 3539327)) (node (node (lf 87650737709102135901454371) (lf 123151745450042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528713) (lf 1130534361507938372) (lf 4899528713) (lf 4899528713)) (lf 1728691) (lf 7379472334386467536924)) (node (node (lf 11544125602) (lf 981894677043822664) (lf 11544125602) (lf 11544125602)) (node (lf 5839151123) (lf 7453151215494289850380) (lf 5839151123) (lf 5839151123)) (lf 3260685) (lf 8855446047466539712540)))) (node (node (node (node (lf 155659) (lf 8043600165833586163756) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 1035951066443415636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511405016791359471638) (lf 6493974571253223391252) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440925)) (node (node (lf 2214731789) (lf 8043645206227906461748) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091735) (lf 1130534357749841932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1153045214564909216) (lf 828759099599880230) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244369)) (node (node (lf 15944730714125) (lf 8855337975369133785142) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 1130496976098770982) (lf 6644392003) (lf 6644392003)) (lf 7449960551) (lf 864790088797028363)) (node (node (lf 12148121765) (lf 7896107289032050409536) (lf 12148121765) (lf 12148121765)) (node (lf 972891882211803272) (lf 7305577260705321746440) (lf 972891882211803272) (lf 972891882211803272)) (lf 17181638840) (lf 819740899725983772))) (node (node (node (lf 2483101701) (lf 8412580083304722071596) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 8486529212276024311894) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973385289) (lf 936849887495585812) (lf 5973385289) (lf 5973385289)) (lf 3260715)) (node (node (lf 12013707411) (lf 1035926877187506228) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 1130494776001740822) (lf 12953526453) (lf 12953526453)) (node (lf 1603336999258325028) (lf 882809992917844030) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3228009)) (node (node (lf 1319067) (lf 8855419040162426601526) (lf 1319067) (lf 1319067)) (node (lf 13490495683) (lf 1130517867088445482) (lf 13490495683) (lf 13490495683)) (lf 62129856716849) (lf 7114014727)) (node (node (lf 12282290339) (lf 963875880487796800) (lf 12282290339) (lf 12282290339)) (node (lf 129756332376260) (lf 7674584199774221926408) (lf 129756332376260) (lf 129756332376260)) (lf 2105569) (lf 8265006121918684200988))) (node (node (node (lf 13221798021) (lf 8412697176895033917484) (lf 13221798021) (lf 13221798021)) (node (lf 3959840803) (lf 1130484879457419272) (lf 3959840803) (lf 3959840803)) (node (lf 1126021967331803290) (lf 828753600967917590) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3522869)) (node (node (lf 1237015) (lf 8855446060660679245876) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 1130500273828397082) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 999913478834339920) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539315)) (node (node (lf 10625756967207516209168) (lf 1035933474257109050) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 126457260597442) (lf 138003608961118) (lf 126457260597442) (lf 126457260597442)) (lf 811059) (lf 131948912214023)) (node (node (lf 101166211170440) (lf 981894675970031688) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396644407632502259728) (lf 8191291192222633558024) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3482023) (lf 1080949679992766492))) (node (node (node (lf 80999653353768227677749252) (lf 8264961099116549947444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846777897163571348) (lf 1130534357481406472) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12913153249393756520526) (lf 7674728324857902694426) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3522881)) (node (node (lf 1261056275651919880) (lf 7379562420672666271798) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691389089) (lf 1130512368859136032) (lf 106115691389089) (lf 106115691389089)) (lf 1630363545428901930) (lf 85765799510027)) (node (node (lf 15235063971) (lf 131948912214074) (lf 15235063971) (lf 15235063971)) (node (lf 4899512329) (lf 1130534361642156102) (lf 4899512329) (lf 4899512329)) (lf 974935) (lf 8264916049926136627228)) (node (node (lf 1417261) (lf 8855464086054305038408) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8781316788803793485836) (lf 14430134419) (lf 14430134419)) (lf 3211535) (lf 6715425585324827770924)))) (node (node (node (node (lf 548883) (lf 8855256905078282829868) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 125351439925332) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 6272631656766815633428) (lf 122610110881991) (lf 122610110881991)) (lf 3178789)) (node (node (lf 3288473609) (lf 864790091615698996) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 1130493676355878932) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 909828290939273254) (lf 6913040483) (lf 6913040483)) (lf 3539285)) (node (node (lf 10477894764999764770828) (lf 1026920777310175286) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 1130511269750145062) (lf 15235326147) (lf 15235326147)) (lf 7449927759) (lf 1026919677798285323)) (node (node (lf 15369412773) (lf 900825485704495168) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 6493929528659879837704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056381) (lf 8412535038512355262492))) (node (node (node (lf 2483200005) (lf 8043681230626878980140) (lf 2483200005) (lf 2483200005)) (node (lf 11216124826914795126800) (lf 1008926170412744794) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272265) (lf 8191210134026410508308) (lf 15101272265) (lf 15101272265)) (lf 3440941)) (node (node (lf 7748434236364146507923) (lf 8412679166894570913844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 1130507970141470742) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062975421309026468) (lf 999903583229689918) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391851)) (node (node (lf 1269911) (lf 8855446061760190873654) (lf 1269911) (lf 1269911)) (node (lf 1026930679425286276) (lf 1130507971886301232) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507191877809) (lf 1008911876090232843)) (node (node (lf 11879637157) (lf 8855419045659984740416) (lf 11879637157) (lf 11879637157)) (node (lf 129756332327052) (lf 891813890416492552) (lf 129756332327052) (lf 129756332327052)) (lf 17248821441) (lf 7896107269240841109532))) (node (node (node (lf 581639) (lf 1008900881645305900) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 1130493675550572552) (lf 12282388643) (lf 12282388643)) (node (lf 745501) (lf 891813891356016662) (lf 745501) (lf 745501)) (lf 3522871)) (node (node (lf 117659959222418) (lf 8855473082258443518004) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309039) (lf 1130512368456482842) (lf 4228309039) (lf 4228309039)) (node (lf 1108016365720617126) (lf 7674728344649111994430) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 123708011454621) (lf 963880277192015930) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 1130514569895690302) (lf 1646665) (lf 1646665)) (lf 2023651) (lf 1035951066443415563)) (node (node (lf 32438747504683) (lf 109958277005384) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948553) (lf 6051198665889813790732) (lf 16174948553) (lf 16174948553)) (lf 3178761) (lf 8855401011470265925660))) (node (node (node (lf 11610988677) (lf 8855256909476329340980) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 1130491476795719692) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 936849888300892192) (lf 6510338129) (lf 6510338129)) (lf 3342661)) (node (node (lf 50031738724379) (lf 8265006136212335362102) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 1130525562998865952) (lf 106115288670369) (lf 106115288670369)) (lf 1974509) (lf 1026906483658555403)) (node (node (lf 8338730055520019054755) (lf 1026940568519524410) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 1130534361910591562) (lf 114912455614661) (lf 114912455614661)) (lf 2023655) (lf 7084360458003596869660)) (node (node (lf 26941055082509) (lf 981902372551442516) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933445) (lf 828755799320117260) (lf 5704933445) (lf 5704933445)) (lf 3326223) (lf 7896017206044386557996)))) (node (node (node (node (lf 1335429) (lf 981879282807029804) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 131948912394324) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 7674593213570546450452) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211559)) (node (node (lf 5436219409) (lf 8043681235024925491252) (lf 5436219409) (lf 5436219409)) (node (lf 9076626847213796245654) (lf 1130511268542185492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3490135)) (node (node (lf 88521223348365) (lf 8043744286519220420662) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1130525563401519142) (lf 15235375299) (lf 15235375299)) (lf 16108085478) (lf 864791188308672523)) (node (node (lf 1368103) (lf 1008911876090396736) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 7674521149379438624776) (lf 14698504387) (lf 14698504387)) (lf 140754267504828) (lf 900805692213379100))) (node (node (node (lf 10000343173) (lf 1008900880974118956) (lf 10000343173) (lf 10000343173)) (node (lf 16174686381) (lf 1026943867457142880) (lf 16174686381) (lf 16174686381)) (node (lf 6376087627) (lf 7674755343157132083220) (lf 6376087627) (lf 6376087627)) (lf 3211569)) (node (node (lf 5704687637) (lf 8265123228703135580212) (lf 5704687637) (lf 5704687637)) (node (lf 12953559221) (lf 1130517865746268182) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 936856486981271620) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 1826967) (lf 8855473083357955145782) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 1130517867491098672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1153054011731837104) (lf 1080969471201902599)) (node (node (lf 11879637129) (lf 8855446067257749012544) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 999900281473581064) (lf 7449747535) (lf 7449747535)) (lf 3227907) (lf 8486403079600620503068))) (node (node (node (lf 9740205138888510980100) (lf 8855473077860397006892) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 169328347856932) (lf 138001058430984) (lf 169328347856932) (lf 169328347856932)) (node (lf 1567305452923551772) (lf 1071957876451164182) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3473723)) (node (node (lf 2214780937) (lf 100061195747382) (lf 2214780937) (lf 2214780937)) (node (lf 35738356162593) (lf 1130534358689366042) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584145481) (lf 7674755369545411149892) (lf 7584145481) (lf 7584145481)) (lf 3408255)) (node (node (lf 2885984291) (lf 1035937872303685690) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 1130534361105285182) (lf 48933703852103) (lf 48933703852103)) (lf 2056403) (lf 126450951569419)) (node (node (lf 90068884478223274941366282) (lf 8412679177889687191624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 3326217) (lf 8855419025868775440412))) (node (node (node (lf 139271) (lf 981883680853540916) (lf 139271) (lf 139271)) (node (lf 65424633159703) (lf 1130500272888872972) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332689952801) (lf 7674737335355692335136) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 10404369013426299748362) (lf 8855301946572114755638) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9445602264933595480224) (lf 1130500274499485732) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941677) (lf 810742494416699403)) (node (node (lf 55528894341157) (lf 1035951066443415610) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 1130525566756962392) (lf 114912455614601) (lf 114912455614601)) (lf 16577781943) (lf 8043591149838238384156)) (node (node (lf 1351106279510409228) (lf 117654858416212) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544182333624451366932) (lf 7674638245168773726220) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3408153) (lf 8486313016404165951532))))))
set_option maxRecDepth 524288 in
private def p28218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a40dc828d03820b6c16e8141027a021c6c4860514ee29cc06f8a4c9b132b9c52e862981be2aca302c06903e6024431440878b22021c1e283cb079218146c3cd1b16d935b60068d5f03d235b40ed4d8595ae346c56c4d7b9af6022a6c1c5e31afb1b5c31f400d801a06e4006813d026606ec6be8ab49393272c28789c89b0316542c9853e8bf317e46bfc6d10be135f652f80df15d135ee2fa82390c8717243214d7980120d02314c21d0b2208d46a4863d0016014c02b85b915622aec3148d1b03be35de2748abc9aeb019c0348acc9ae7027c04b8a689adf35bc5804d71823e34fa6b7c1f11649003609e8133001a2ab457080df1602070452b41af820e042403d8045152d0036099813d001a2b9c55980df14ba070459a400d83b605c40068d6d02be088c0348133027204f40a085970b2a08342c8855d0aaa07c40d78d6f051a0b6c0da82dd046a133c31e8d1b0b7218a40ef84e9157a014c3024d6f9ade06be03f809b013e06bc57983a715e135be11180691ade18f42dc85ed156a2d3c02983cb011535be11182370a5e2ad45a68053035e0e9c5a54d6d826604e409e814116462b345588b3115ca087403380530796026c04585ed0b7218f4592821d051a0b6c16e8d3b8a5a08ea428c6bf0c1506be11180690b220f14274885103be18ac2de85ef0116026c563844715ed003609c8027003e165c2ca8171041a076c2c98591035e06c416d82dd00f6050409e8133020e0e8418181c10a7e003469d8ab3155a2aa455e8ac303e213a422388509a77014c30284e91a762184285885c9a7713a42c88d3b03e22b2458584470a5a28f269dcae701be2972006c00d15612c165828a5706ba2c1a302c22300d22cf45848af116ea07c404d83cb1a9100365728b23159a2cc4596809b043a019c05483cb088e00320edc5970b2a076c69d86051ada08340b8c17103d935b63028d6716a135ae0af806907560e9c5b38b7700760c2400d4d6989760d1a6b3c2ed1aaf0a3416d46059642359c5a28d6903b618141018b33043e01a402a8141170634f404585f10b8218846a582771aad35a66b38b4502662be404a8a6f027a35a46abcd5705b535a62b0855503920a7a6b3cd3b161a2c840ae81db03de04e456f80671ace359404d813315f1359e69e81411705359610c8055011635242f882dd0b820b6c3108277034934ee30281db03de08141038b33168a01a410b8141027a04cc5c18ac515f234f4029809b011617c42e086211a762c846a48d4b05ba09dc16d4d3b8c0a076c1028b3300d2081c5a2821702822e0c69e813d158a014c0998af90136022c2f685b90c7a07bc11a82dd1a760b6a383c7070c3935366a48d3d1a99358e36a861c8c0b076c6af813315f2165c2ca8605042604f456280df038a29ba6b0c6d70c0d181654781db1abe04cc57c808f00ca07bc2c8820103da2c34013803302722b7c085806f0bc216e43028141027a0e845c18ac516ee02a422380fa9abf165c2ca82111abb0854344c16b03d919e636a867888c70eec02b808b0bda17c42dc85c10d1619f41e78463067d1716303828f8dae17ba006c0fb0c0e182c2de85c50bde1a24045800d072d076e5a8813315f2076c5a282ed05b60a3c56281c901be29ba0edc1e91666076c0f88b0d15f2071c537813d1ab7037c5624d598bf61dae35f86228e0f1b542eb41db8ed6164438381e91666157c2aa8141027a04e40998b83158a2b7c05481db16ee346c5b78427081621226abc2ed16a135565be83a7151d212e2e486248ed7165c2c985910abe15540a0813d027204cc5c18adf15f211a423284471a822ddc68d84270ed6212c09483a70921354e68d84269aa31b7c35bc6d90d6d353e312808b0b9217d26a6c1351705352e0b081a49a9308d46a3c08b1a8b18f436a85ec9a87164404f82350c7a16e42f6808b07720eec36241db95be2be46a08d3d00ce165c2c8844710a2207c0ed876d01f604a4303860b0b7a17142f78689072e022c184809d16ce0eac5be4d41820e04240858aa7151e34fe022807a9a7b16441e383c30d8b2dbc68d8b768b9f173c3624837906e11544194d3b851a2d4232bc5270a7d174e2e986569a5334a432c46cd8d9a214a69cc19f0505191e36c86469a6f19ac1714d35858e167a699c25104dd34c62d685889a5f16b42c3416d82da00a22eac5d50ccd34b62b885a69a57053417246518cce192636e86508b9b192417285cd0cd51b6e36d8d298dba1912693c24704c1349606882848d9b116442046038d9a154a2e8c5d10c05348e2e6865505091a6636e86989a431b4c3244d1f8046009425442338466052c17446c38db61b743614d1d8ae20b4c1414d09877614c46844d1b86320e8268cc2ad1a2f0afc1364d158b5e163a689c2371a23187436a863c9a1f0b042cf457d869e15f41a6416f8d7e17ea0b6c16d02de15a2686c57908e5342e1c4806287eb02c41fa4d09801200041b0833f19f733ec1e84d078b62163a682c5770b19340e1c380629a0304d467c4cff8156031a67ec4370b1d33ee33c84258daa1a2a20fc4250ab2107a67cca67088e29b267bc19709710dde1bb8cf586220d3a679c37f069d33c61c2806299df0dfc1a64ced8592167a675c2c30b3d33a60b881e499cf133467145098dba1b6a283c5070a12022a672c24b059e0ada671c1710369) (q (ReplayFast.packedGroup 6 0x37b609b85970ac215542c98ded1be30a7447e8def825e0bf26f6c2ab056623f26f3c17f096624ea6f1c2bb1bc6379c09c8a5315a237ae0e481c7159e07c45644de9813a022a6f3c1ef15a6298409b8ab71bce2a0c6d3811d02322a7406c8aea9bcf07d40f98b03038a2cda6f1cde315a6379c0978aea9bcf04dc6f2c0df156d04762c880ad023a04126f1c139027a04cc55480df158d378615382ad10e9377e12582d50571377656684e915b133e667c8a529bb715142914a93952608ac2cb85931bb6372c16d4ddb952636e42b08555027a0a7a6ecc55d0aaa375e26a85269bab364c5878b2b098206aa6dcc22b00fa165c2c98db91b9704cc1814db985b606cc2934a9383d208ac6dc807d026604f409c81410a4e148c6ba85291526070426685c11baa2ac45288aab1586085c0288dcb1a8d37562e080531baa2b9457b8aef042e0f1c6a34dd580a6373c10b8d471b96037c5364dcf81be296a6e5c3c7078629946d88b68952716442ae8555155e2c3c5718b1f09aa014c10b809b1a36351c1e18b1a85df0f1c1e182ee8227372c0898a71021229d2089c11302162a4a6e5ca95158e043c53b4dc1813629da6dccdcf1b8204cc0cf81e90aba15546e58091013e026c2938a7715e636e426a4a97952e03645564dcf9b8204cc0f485c11b9708640cf80550aba15540a085270a4614a409c84d51aea0ce46e58d471b460f0c5984dcb843201542938523097614a46898d889b8308ac03e4d5f8492357a2fcc5f91b9629f26d8c5911a3636be06f8aba9b4716445968d1b165535ce6df802d00e12bf636886208bf307dc0f98afc8b931b442ed45b98b22299c68d8a6485df2c6c68d8b18810f014c04585f901a501f600681db0b2215742aa807d027a0bbc0438b1b155e370468d84d91632374c58780690792014c10e85950b2614fc29684bd1b62351a043c13d001a17246e782ef027a076c03e800d0b2a164c2ae8555010e071c29f84d10b722af453380df02662bc22dcc1c700aa08746b984bf0b7214b43b085131a8d357e12f8d290571292636e86588b7312fc6e9852d1b62296c55880df1b45021e177807d001a076c2cb85950b2615742aa853f09a2021c5848dd30a5a12fc1068afd1b6236ba043c55d0b2a12cc0e685971abe16e46e9820d0a5a021c0f881f7165629f42638a49095a0ea45944dd38b2207b401383a08b73057402a821d1b8a374c0d3852d0c3a16e431e8133046e026c5784d5f8b22346c6e9852d097e021c5248d5f095a00f45b1837b00c5374e0f781f11ba307a45964d73812e02446b983a71499373e177807d001a076c2ca85930aba155429f84d11ba2373a6dfc5911a3636fa6e7c5911636346c2968b19097a292a2e0c09b012e2952177c1db0b8213a4177807d001a37426b2c9c70a1627222e0cdd31b9e0bbc02a81db078a01ac03e821d1aca07a46ea813315ca022c2f885c10c42037c52d81c715fa12fc0ae81a69bab07a404d8da382662b926b2cdcf05de01540ed83c500d601f410e85970b2a07bc6b2820d038e296c29680971a8d35966af81ef05de076c1e2806b00fa00342ca85930aba15540f6813302b604e46b2809b158e14fc268852d097e368a6e9c2ef03b60f14035813d00fa00346e98ab103d207b409981ef02b62aac04d8d649ba713a46e84d7d8c5635f411b4dd18b2a164c2ae85550a7e134429684bf1495373e006813d0b9304cc2e44dcd880a28926e5c1f114f1371e01f806285df0034589800d1b8e2b8c1778dc985560b6a6e3c1db001a01f409e8dc7161e2abc02983c500d6087404d852d1a8e07c457d81c701be29626e3caaf00a60f14035821d03d207bc0998ae3051b026c1464dc59636131c5b445e38dae178a6a3cd47046d370e25e8b189b83027c0488b1d074e29ea6dfcb6b074e2a1a6dec59115962b642638d1b15ad011e023807a9b7701a402a81611b12077c30f86d70c5536e601e8db786fe018a6bfcd7f0c4136d60ab83029b6701546c44db18b7a292a6d1c0791b4536be42e8505010d36b6085808b00e236ae2f686d50bc136a604881f7046d369e01e807a9b4b14144c34da38b2228ec4c480f70fd936860318597007a00fc0954d9f878a0f245b445cb8d06022c2e585f69b3b17c40454d9b811617b42f885b90b82175c33e8d799af2017a6ccc08b068217c46cbc6d10cf9365631286a50d01364e02a80571631363e0ad81ec9b1305840d3407d827a01f259fc4e9088e0e6a2dec1d9131101f65598d8f00fa36240ed8d6d001a2c44113855d0aaa050409c813316862b3c57380a9013a025459f8a5d0b92071c26884bf0b7917262cb85930ac2155414f830305b516f602a8aff02ba069c30f86250b7a17242dd86811b260c1400d803b07562ce26c9c591074233cc59e8b3b1b230c2c20583469b1f076c6b6800d1622089c02a8139159e019c04585f10b82188425f81a702b605840f68b229b1b131c1a04d8983b635b40068b11044e01546af8a7f03d22c8c6c48161044e01542f885c10c42362e25f81a69b130194099808b011e2b9a6b6c591078a0f2459e8d1b16752a06274830b088e0e7214bc4e906160e62043c85f0a1e2182006c1db1ada003409985970b26021c18182db052e050459a822300d22a040f98091169e2ad41e58053051b022c2f685b90c7a14b411b40879abe) (ReplayFast.packedGroup 6 0x4f414d4e2395fe1a245914e219c422b7a701c16b1c05388615a8b329c3f0e8459e46758da219d270ec5f7068a1a0e33286829c37080c0f44dab9b56022a2e2c2b50116171407c442581160f4c21285ec9c332c8c15a8b369c0708040f54a6b81b6380a40aca6b1029385e16a893e9c2b15742aa8dee9c270ad407c4e11812a02345738ae11bd629da707c2b503b93836097812c9c17221444b8e0985a20b8a703c5f50bd2022c1de83c3078e35cc5784e058dbe196e36c865a8c5f1afc3174e0381ca2aaa6fac6910cca17aa6f9c6311be31a942f44deb840e011a6f1c6310036378635285c69b7704dc09d85231b732b0c57ac5a115892b0600e803d025a0412535ca6b155603ac5284a6b81c6038452a481595822bd406f8a6a8e7b14dc291472f8bea022a372cad3026e2ada34fc69f0d4e1b9232cc0d904c10a36124826083af16440eb8659102a1cf409b872f166e2adc029812f15d6026c09d8b5d051a2c9c0f68171004e2c541d0821916ae01ac1e18d470a52148c689c52d16bd0a3604d8069042e0a345af85230a4e14a425d8d471b760f1c58a84cd16a90a361e5828c938f0e845ab428d842e01a4146486183722d1a418c1ed164d1cbe09b85970b261cbc4188df3125920c62cb85610aaa1654151829d02e206e4153820d10611cbe2cb85610aaa165416e883110ba0a8c14e81710e5d217616e8df11bd520c641182d110611cf640a8ad30cb2075c2cb859310c22b2c39e82fb05fe0a9c42e486195a6165c2c9817110c2271c41182d110620a9c17d49c78b2e16544e3486195a6165c2ca8861138f08340dc8ad0925b37c44a848619c06208a42ec591026204d40aa8aa915ba09ec49684651269216e02a8d4b034a363c566473d902a216c39e8df490b72b2c56985610aaa2aa4151827b1be223aa39ecacb00aa1964567881515a6086c0eb85910ac2155416f809b12a21cf44da8df11a920a8c235813f15b9205632c81d700fa04e456788151596015410c885b05b6149c13b81330976148c56381ab0a52026c689485b8cb2075c09c8acf102a01f416e8acb043201542c8813302822b1c6ec8add0136346c56c806b0786352240aca930b2e16540b88db90e5f06e4106465983ae196409c81d70cb21cbc16d82ed15a11cbe0eb865902662b1c2b08555027a2aa4397829f03923782397c13d155204cc56381bf1bc1196639789c715a60b4439789c715a6205411e8df1047e15842aa885b0366196414d485b8a3e359456f4815938e2b4c39785610aba15542ca82d105aa20c440a8243054e218414d81b7036612cc42e84db10b5271e39785610aaa04dc6f181bd0546271c6f8823d1c070b5440a4df185aa0b4447e49c79bc604dc2b08555037a0a8c2c88659138e24b422a891a938f1cbc115824b0baa0ae232cc55d0386165425982b3037a155441889c3047e272c26d8def138d175617185d50cb1378e09b872f0ac2155414e8de3047a37c440a4de38ac2155414e872f1bc623f46f8c2d5168d378e39782d1168d1cbe2b08555104608fc11e89510e5e378c09b8df1053a38126f8c98b0aba15542ca81bd038612cc4c284db130e37be29184d09bc72b4c16988eb05562b42397c1391bc5075e0eb813903ae1cbc6f1cad102662b1c0e4813d1c05075e39781d70ac215742ca8de315a62b440e18ac9096626140bf88851a320a946f6c9511bd70b4c4754de38ac2155409b8de3053a23ac6f78deb12a1378e09b85610aaa06f415188eb1bc60acc4a84de385a637c2397c1d70ac215742aa85951bc61cbc09b8e071bda2cdc704895105a623ac15182a50372221457f84b302fe2612704c5970b2637ca6f6c5970b2637b46f989509bdb381c09b85610aaa164c2ca8231131637b416988eb054606cc32b4ded83de07a409b8ab7164e07c40f98b031506071c08e8ded14c1381e09b85970ac215542c982fb053a2544702c8eb1bd70b4c5a3472f95a22b3c6f18ad30436075c398872f03de07a456681f11bd62b2452981b9012e2b2c0b081e30c5a18ac36886d70c4218fc6a58d8905a612ec25f823b15be14a428f4de383de07a409c8de29c0737845544de78492097a0ebc1d71be2379a700cb47037206f458181f1166d37c609c81ef03d22c9c09b8ab7168e37c40f88b37039229846ffc12f1bfb037c5754dfb9b7e2d5a6fccb57078a2d7a6f8cb4703de2c0c0e381c314c22cdc6f88a8303e62c9c6fbc16b03d537c609b8ab7023a37b606d8a9c9bcf075c0f78ad303d2378e566813d02662aa45638ad11bd6378606f8a5283af0b540eb8de30cb21b7432281ef1bda0b446f081e9164937862ae85951bc20a9c152889704be05e42598df69bc315742ca88fd1bc2097c0bc8de69bdb075c16685610aaa37b26f1c5610aaa378c16681d7057a092c6f6c2491bda04dc1688df91be206e46f082a311f937e62b085551bf2378468c829d10e937e62cb8561112e23f4152826c9bdb07bc0f48acc83af075c6f682d505a237e45688deb0372070c5298acb159e014404b8d4b03e6189430e8a750d4a1b542ee863d047614c456d83ab15aa0dbc018805e9bf32b24568855d0b2a12cc6fb88fd127605fc6f04df7854e0a9444b817f138537d60988ac69bdb0b546f64def8b2e164c6f74ded859a0b446f64df3825e0bfa6f8c1370b2e15842aa85931be1))) (q (q (ReplayFast.packedGroup 6 0x26418806700a2164413c8b5901320ef404585ed0bde17c436a86d70da2175c3438621034e12ec2938b5f098e2d5468d8b57088e0e5c182800904ff0d3c1ab805e84f32bac708827f04f220c40548051061e069c31286a50d020d1c5ab83c305c10d1e2c88d1b07422d54182840b078e0d1a187c4bb0a4e12fc5af42e180ce01442fa85c70116025c72982e1003619a4186830f0d971b6436585529c2320c4054806700a2164470881a50c4a1a942fa85fd01a6038c2058b5b16aa346c5ab83c3088e022c04c846716b212244934e118432087c1138b370bf72c9c2fd8b5e8ed7354c06f813305b609dc02d8219043e089c5738ae515f217ee0f4823f0a45016e02880a90bf62bc422383c300ce033c02c8e410c4a1a942fa85c70bfa183404580d301f6170404c805b102a1004205810715e62bbc708837d02ba0d34182801a8bf7164468d83a115de009c20581ed01a62b942fd821f0ed6352a71bcb5d02662bda1a5c2dd1aa6037c067871f00a215842aa82cd044a09ec1518e3710ba0d2c73280671cce39ac5a180971cdb164473681ab0c4a1a942fa808b0726144c5ba8b831a363762735c2cd019e1c7c0a1827b044a01446f88e6b0d4a18940d58e6d8976143c2938b829cd702a403380510bba183407c80e3020e2d3c5bf8159038612245858b7b005e0dcc04c805e9be3019c1128051056a03dc59881ed03d2386c0ad81ef151a0694046802d00de37c43124e6784f608940678059026a399c40a4e6983de0772733c1350152019c02885911cd22bbc7338af3090611cc20080d30bf61afc3118e409ccf04d402880990776399a734c13500ce01442c88d1b082e2bc4239839309062bcc04c8e67811617c436886211c81399656e8135158d0d2e13d8e37044a0b34067871f0aaa157c23081431cca1684168846508d22b7c47288e10a4e1084213834b091223741b98ada9ccb38dc1688e638152019c23080cf0aaa157c235846508d2021c47288e1084210c402e88dc9aa7037c067871f0b2215842aa855f15962b8c099813505462c5458f8d531cba111c58d8d1b07422c642138027081607b458782b51cc30b4c4704e5d85a638da6a9c0df15c604d458f82ef019e04cc58a85610aaa0a8c38f8acb00ce01442c88e5d1642148c2948d53161e07b40f4802703de0e8458d84471cbe09045888097043635ea72fc59111ea0b544a44d5381be2b8c09a8b1f019e04cc58a871f159616442aa855f056a397c4a4844708d22c6c6a989469cbf037c5718133162a088472e8b210a4614a409a8b1f05de054472f8b1105ee2c4a72fc71f1596019c02880971af607bc0f981f114f6011c57d4e5d81be2b8c09a8b1f0266396e2d08b149cb30ad416c4e5786f20d32729c02d0062394c541483182b605844184e5586220d32729c3ab16a53946200847508e539360168e4c9c9f12ec2934e4d821601ba725c527168939261108217166d2bd653b811d15291c7e57a812f02761c7c71e4e4787820f145b68b831c5f13342934e29970636462748b748e3f2bd438f812f1b22037c57142ef8b220bba6c8caf5025e36441e583c71a7a38a42934d9195ea04bc09c8dfd02e22bd40978d911c5d39161148b329b23364433e86d10be204bc028805900d20884722808b012a17040de8ae69c8b01441108ae9012a022a721c2df04752c1602880590b222c2468d83a1160e0c14189840b160a0cfa6b4c59116ae346c1d08b55004e0c142058d69036936466c88af5025e01442c880df15e2346c1d08aef060a102c1b3833e9b2305c457a80f303ae04bc6c884e91c5f037c5724e07961a06e45a84d9195ea04bc703852700a212ec6c88e29899a037c5774e0781be2be26ffc35d06812bd609b813b158638ac09c8ab70e3e2abc0b88ab1044204bc555809500a201a404585f10da219f42f686d50bae2bd46bcc0510a4e133425d8abb06ce35e2483c47f07a51c7e097813b027204dc0288e29120e2aac55b8ac3012a0894715871f1c5e022c2f886d10c4229ae6a581a51b1e2ac238fc1370272241c55b8225025e2aac04a8e290ac215540cf82a300a2165c2c982ff15660b7c38f8dba920f04bc02c890714d602542e08ae694d738a4097813b026e01442c88dff044a29ac06f8a9515ee04740568a77020a01940838e410c4a1a947034e419a96069471fcd8f15c9241e097813b120e38f606f8af69c77363c5984e39879634f2483cdff1c72037c4834d7f9afe06aa483ce29026e04e42b08555033e0a8c097813b0aba164c2d0846908ca2be429385230a6e1354579849106e624841a589069c7337fc7148137027215842aa819f054604bc2c88e370b4223d406f82430a462be271bc59105a2238a71acaf11a362bba718cae51c062b82714ce29025e04e409b80510b2e164c5558ab7012a089471882ff1c4e0b7c6dd82d50e4d36ee09b812f155604e455b82df02762b0c715808b0bda1b5431e823b0a5236ea718c13702762b0c7158139156e08940978aab012a01442c88e2f011617b436a85e11c6229cc0168a6b152202b4082810700e138ce55f873d158938c609b812f155604740728a909c5f01a40328ab11c5b386c5394e2b8b220f0c1e38abd1a362aea714c12f027209ec6fe4dff827237fa713cb3704f62aca147c01b01160a3c2dd46318bea077435286309c4b) (ReplayFast.packedGroup 6 0xb404585070bda12ec26386d515ae09fe2eb827e90b7016c098813d10b61684575485b87961444028806701160b842f686d50bc2016c09e85a100ce2c9c0f48e1b03de393454142e1879614440288067011617c436886210cfa17bc36b86870c0e17b436a85e100b604c409e859105c2346c1d0830510b60c4c1e683a714d62c5c6888a87021635ca58bc067162e29ec018810b00e1344602884c71b1129ae0288ae315de2bb42638dfe90b7164402d813d02620f2c0288067011617bc36b86070d0e0b841d083051a3617c4368867d10b62b8c5798aef06c6363242dc05b0262164409e83cb00a2019c04585ef0dae181c34382e11a3617b436a868b0b422d645aa847f0c0b0d8c1e742e180ce0f2c16c85a116ae111c27482e085b3164416c8aea8bd313a44bd451180b604c409e80470e3e164404a8097011a02645638aeb15ee2be45738a7715e6386c1d38ae505b32bc415a84e9088e25ea02dc04700121c7c0288aa9155e2b0c03382d91c56016c5588511158a089c25f8507012e02347168ab28a23002438f8aa9008e2b0c02d8ab1155e07a471582d900ce0144293852309760d1c2838219047e2aca283cd4f034d016e0048047158638ac55782d90e3e2aa40338051043e016c56285270a4612ec0d386250d4a17d40458347812e02645598537157d016e0048aaf043e011c5618e2b0e3e2aa4033805100b62af422384e90b422adc0998aab012a022c2f786d70c0e1a1c170c39d002e043407d405b85b21c7c554806700a2164468d83a11576009401083050626131c55c803106ba0d0433d867d0dae1b442dd85f10036022c0528095011a2a445558a73023e031a023c009027e2abc16c871f1552019c0a08ab7044a04d455580950ac2155415180510b22157402382df10ba3974559805b158a149c29184bb0a6e069c26a8abf0c4a346c3528abd0bea0ee4045405b85b21c7c5548067044a0254028805b0c4a1a942fa808b07260f246d88abc80b708946c54047801204fc55782d90e3e2aa40338141156e089409a8aab012a15842aa82a300a2164402381a709760b842938ab3158a131c55d8d1b157a0f1404585ed0bde1b5436b85e10c56016c55882b509d2078a170c2d90e3e2aa40338aab012a2adc02885970b2608ac17f892d06962b1428885fa85b3056c0b081ed1561011e0288009027e050455b871f15522abc09a8aab012a011c03382250ac2155415185970b26189430e86a50daa17d431e82d91c4e0bfc11d892d0a52141c2918ac485b304fc00481351556025438f8aa900ce2abc0a08ab7044a014431286a50bea022c31086d10c5a17a42c8855d0aaa016c5588161056a078c2898ac50a4e148c29b84d5157e346c1dc8abc80b71c7c09f8aa900ce04d4555809503d2386c0f78e4d14e5011e03382250b2229ac312861d0c421a9436a86d10bea18f4331808b05b20ad455881ed03d2009c0f783a1046a2af455983c5077238ca004c0510ac2155406780df1aa6002402382cd044a09ec151860500b60d1c04682e1026a34447208a770c42386c3688ae50cc63962170c27b059a033c38f814310b602a413d822500a20b8415a88150356069425d815b0a4e07b42d08b32902b164431286a50bfa034c23384691cbe0554493434784f618140548067044a0b34067871f00a220540a1885b068e05740d286250d4a17d42fe808b08da034a40ac27b044a181405480cf00a201642c881351a22390440a86250c421a9436885dd0bfa198c06982d908020ad42398e31090600bc579837300bd35362c883c5079238d242dc2cd0e3e050c5a78b4305ee397c6f888da80b7037c6a98009008e09ec06785610aaa0b341518605044a0144115809705da016c688885b1705344613d8605059a165c2c9813505fe397c73388fc90b7019c112859110b62cc415a88e31cda23aa42dc59103da07a401381ef074235241e28b7480b70144112827b012e0bb430280670e3e016c17085a11a9a38843b5c1ef03d10bb62938523097614a417681aa8c0b089438f8e6510b6189430e86a50daa17d42ee863d0b422b7c29185290c0a2b3c04b823a8c0b148c38f80510a6e2b6c04c83bd06e6022c001805e868f0b8415a8e23068e0bdc72f80f708ca1e2c0a988f6868f2c947018b0085c3164473188e2808f1c7c1708ad301be2bac6a98831019e15842aa82a304f238dc00480511c222d1c023834716be181471380970695181629185270b2215742aa84d51a362d5c2238949136a08fc0f4882b03b22c9a1a3c71f15a6019c41880cf00a2164411383cb0bf6389c25f81a70c4a1a942fa868101160d1c0468b571506111c70d89b509d22c9a2fdc22700a2025c04585ed0be21b54368863d0c4208ec0d385290a0612ec6b240478e3e2b4c033883100a2054417b8e27012e08641a58b5f079635240f781e9164e18140f88a83008e2c0a1a5c2190a4e148c25d8529034e0bb6688823a85c3037c13c8e370012354c38f8133158e1dac1708219043e089c5738ae515f207a4120852285c3014457482ed15ce025c1708af90a4e148c25d8529047619043688621034e362471f430f83da2b92170c50100f9002606f871f069609e40048ad302662b1a13cc13502822baa004c0cf01be0d2c71b82dd1aa615842aa876b05462bac70880090432087c11385fb1c4d)) (q (ReplayFast.packedGroup 6 0x355e2d08b309a87164415a85a11a86355c31586d70bde022c6a68d69879204d458b4d659a362dd26abc5930b2a0784118853f1315350e2c88d13888625ea59fc1711aea1dc613c8aeb15a62d7c5938b5d0262144455b808b015217bc36b8687167e1d9e288808b0be21b4433e859116ae35a468d827716aa102c043450d801205c4593871f1aea01442c8802f02be006c0ef830509d2271a023c009008e148c00687670a1a0b7c689450d808e0024291800d0b26165c0a282ff0ece1dc40b8823b0e3e35d402885910b2a355c2868adf16663884177894912a208446a48d4307262df41d38b768a1b1c7c00481711aea01442864d578e3e00240b88d7500a22d7c286c50d1a911dc62918d130462148c00481710e3e1dc44a8892d1c4206cc6b247718a4600240b88505166607c470347678b26165c0a28009008e148c00682ff02e21d9c3b88953139607645998b271a9f16842ed4d45827e016a3b8c17105be38045934767801205c40238523001a08ec2c98597028a0bfc38f80510b2a351416f876715a601b4085812904221dc26a2cd751af6254c4e585131c422d7a3b3c2df16be1d9c1df83c5079237ea3b3c71f001205c46ba80511a8d011e2c98595008e14fa31fcd9f16de0f045bb423996ba04fc55b4047808e08e431f81f10ecd2a4e2f6808a8ecf00243b3813f161606e45a74861874e2d5a3b3c0df155a06e455a463f8012011c0b885db80b22cc409f8dcf156108e62c985950012151429384cd008e14a438f81711aea01442cb876704220e9c11c8b3116562cb40a083c10476351a11cc5930b2a00242a2859702e21d9c10883a70a4e133402385290e3e35d402882170bb60504231823905be2b5c56c83c11af5176e0048527099a1c7c0b88d7500a22db45ba83c11a8d08e610b85930b2a00242a2859702e21d9c10883a70a4e13340238529028a1c7c6ba80510b220bfc23182df056a35ec11c894912a2190431f83930da21b5c5b485db0c560d9c0ee800700bd1d9e0048527008e05142cb859315260bfc23182df10320b540d9880688c72d7409f8de485df0b7c15a8818808f051400481710e3e165c2c98595008e0ef41e583c3078e216c69e8da30a4e13342a28b69074e0e8c6df83d7025208445b0810b03e60dbc3b340478a52164c2ca853f0e3e00240b88d7500a2011c11d808b02d617b436a863d1c86218211dce4904362c9a0b5c08b1a8e17b436a863d1c862c9c0f88b02808f002438f81711aea01440238d5705ba05ac10b823b011505ae004813d02e2016e06f8ab0808f002409e8171008e085c59240478e3e00240b88d7500a2022c2f685f10daa1b442eb867d01be35e2004c71f00a2011c02d813d026205ac291852908c600245658ae3162a2c7c1778067012a022c2f686d50c7a35147218b109a8b016c098800915c6025438f8acb00ce118c0288047163e0bbc04585ed0daa1a2c0b585230a5214dc58e86e588fe0dcc1e9400988c605ac29384bb00b604c4023871f00a200243728add15ee019c04a8d4f1aa62d0c16f834b02b605846a24d538a46149c2c8855d0aaa14dc26a8b7b1a360ee45ba4d4f811617c436886210a0e362471d4d4583da2cc2372c46302d6149c25d805b02621c7c02885910dca2b1c04a885b1a2207b4013815b0742141c0358ad89a2335d456681610a0d216e2c883c3078e3612372c46302d6149c25d852300b604c4028859100ce1b9418788310a0e0f0c1e38e349063025c04c8ae70a6e2bca187c15b02c20c3a372c0670012118c0b585270976148c02885910aba155404a84d50672346c372815b002a05840f68da30786111c04585ef0be21b5c36886070c4203fc16a81aa8dcb14a428381a7077a0f0c30e8b710daa14dc31e8e431679185e04582df0477351411d400988c605ac29384bb00b604c409e8047001201443728aeb10622d7403380950a0e14462c883c3078e2d5c68d8b5488c705ac291805b027a118c1128219043e2c9c1708b3688c705ac291805b027a2c54110821b161e2c44170c23f03d105ae02d813d02d609fe13f822704522c5213fcb21044a2d7a0b5c51100b604c409e80470e3e014413f8b2115be2be45af8b831a7a019c04585ed0daa175c30b82e1166607b40f4815b02d607bc586802f0a0e017c26e818285c31c7c56f806700a234f404585ef0dae18ac3038591056a05840ee81ef1a8203e407e8017000a111c5bb8d1b07422dbc1898dad16ce2a3c1ae83a708c62df213fc51100b604f4023871f0b220b8458f8b5d15ba09fc59882b510b60f141e48b179b0e2dd242dc27f1662058438f8add00ce01442c8808b0bde17c436b86d10c5619f40f184e916ea346c1d08b6d060a0c4c26385fb9bfe2d9213fc71f15ba019c028859103da009c0ad816b07422c2c5ba802f078a141c04584bb098e17b45b686d504fd0b86288805b027a216c17085fb1cb62c5c09e85a110612c5e1e5805100ce022c2f686d50c7a04f428385a1164e2cdc0f481ef0a1608da535c447167917ee02d813d0e3e168456942e18b26165c02d813d0262216c17f83cb0e3e01a41708acb15a62b1c567816105be17ea42dc3cb0a221c7c028859110b6075c5658a6b1aea2b346ee808b09d2346c1d085f11b7a2b5c18283130da22b5433e8dfe94d71c7c02881ed1c36009c0ad8a7500ca) (ReplayFast.packedGroup 6 0x6a190cac3154a2a34054810f01f10a5e09a85db1552362c15a871f001205c46ba862900a22ca404585ef0dae1a1c3158607052e056c0f18e291af20c2c6b44297826a176c5548d8b056a0c8438f800902e235d431480511652022c2f786d70c0e00a405080ff1ada176c554871f001205c46ba862900a22ca404585ef0dae1a1c2fd829716e90c862ed8aa91b161c7c00481711aea18a40288b29011617bc36b86870c0e0ce42ae855f060a0c846ad82b51af217ec59f8131026a2b0c05480f908ae03fa59fc2b50b22363409f8b3f16e9363615a85911b1a2cfc55e4d8d8e3e00240b88d7500a2022c2f786d70d0e037c578839989d20e626bcc2b5067216442aa855f08c235e409884270b422b145bb840b088e25c26c5c00902e21c7c6c3c1d71bba2b7a6bcc2cd1af20eac6c3810b05b22be26c3ca89151e111c1cec4e9073935e615a80fd1adb111c6b4c5a116ed356e00481710bb6353e5998d731a9d351600481711a89353e00481711a9e2b92594c2211c892aa631485db0e3e00240b88d7500a216441d083a3074e2aa45998b290452350e67d808a9553008401286290bb61c7c00481711aea0144110808b155233ec2d08b6699f717b436a85d700a233ea554c71f001205c46ba862900a2088404585ed0daa175c554813516ca33ee018835d00bd2aa638f800902e235d431480510442022c2f686d50bc2165c0948aa915da29dc0188071018e044a554c2210c521c7c00481711aea0144554813f15ba2d9467d8a8c95530884314871f001205c46ba805101be2ae45398aa919f700c46d646298bb60f241e385fb970604d409f8d5b15f1176e00685230a6e176c1e383bb16f604d409f8af301be2afa2edc629001a148c29b85290a4e12ec38f800902e235d4028859106ce33ec2ed85fb1a860d141a0840b060a0c2c1d08abd02622bc26a1cd750cfa1b442f8808b04420f4459745fb80a200240b8871f1aea149c25d862906ce33ec00685230a6e14a46a18135166217ec5bd4d438bb6014400481710e3e35d429384bb0c520d9c67d800d0a4614dc2948ae515e617ee11083d3011611d42fb86830bf5176e028800902e21c7c6ba8527097618a41b38cfb0a4614a46b48d4307a611d42fd867d0da217c404582210bb517ee0288591068a0d04200830b08e617ea6a1c3670c52003429185370a4e12ec38f800902e235d46a14d6980a200240b8871f1aea149c25d862906ce33ec00685230a6e14a44838d43965e08843b84cfb8b221a3c34886d10cca19f42fb834101160c14185822107422cb25b0c47f084918a600685230a6e14a429384bb00a20d9c31489c716c22bac5ac8131156e102c67d83449a7b1b5434583d096c300340048d6702662ba24e3c2791c6d18a631484610282118a314c00d001218a45ae8d67169d18a61b3800d0a4614dc2948527097601444e3813d01be18a24e3c59116b211fc1e9868f0da219f41a083050616271a314c145001a002438f8143008f359c55a400d801a011c59b8133027a18a45734047801205c40068b230e3e2b3c2cb85930b2a0ad40238d6d168a148c717854516760d9c1e383c116862cf409a83a715ce0f5c0948a7f02161e7a023c00902e20034591871f159e0ad42c880471676346c59e8e2f168a2cfe2748d128b97088415a8017003203fc1ca81e2808f1c7c00481711aea0034591822100a2022c2f886d10cfa16441b3804706820c141858e1e808f12ec25e8e4a801b1c7c00481711aea164c2ca8047001a149c29184bb099a14a42a283cd0b96086c69e8131026a2cfc5b083670ee12d8638f800902e235d410d8051011617bc36b860715ae2db45958abb056a02a407f8d47088e07cc6df8b68967f164c2ca8545079a00240b8871f0b2e2cfc56b8b6d16560f0c15a8b691b7e0e9c1d183d703e608445b0836f10352cfe2c985950a8a00240b8871f0b2e0f1c1e08e6516622dd415a8367074e0f5c5468211167d34f62e5821b0b26003429185950012151429384cd0976011c38f81711aea165c5638ae515de0ad41b3877107822bc41d383d7042229dc59fc1f310351dc60288d9a8b9700340048527099a12ec023871f02e235d402882790b962b945758aef15ee085c09e8367078e2aac045840b1c39172e0238279001a002429384cd09761c7c0b88d7500a204c40998ab704762d545ae836708160f1c2e58344801b011c38f800902e235d4028800d04761dc459f800902e2003411d80470e3e35d402885970b2634f46a6808b1a8617c45638ae505fe1b4415a89510cfa13a46b44d4d878a35326a1c135008e0024006817104762cfc69e871f1aea014404585ed0daa18f42d08b31169e06e46a18b0a9a7b1c7c00481711aea014457c8b33026a2e0c69e808b0bda1b5431e8e071a8707c411a4b3f801205c4006823b008e1c7c6ba80510b222cfc6a18adf15f238840988135158a2e0c0548d3d011617bc2f886d70da2181c33e80ff088e2ddc68d83a116de0c14189840b067e0d745b34d4380a21c7c0048047001a05c411d8b3f1aea350c6bc84e91a9a022c2f886d10cfa35a66a680510b22168428785fb026a2bc468d83a115de0c14189834106ba2bb22fdc0510b222dd468d83a116da0c1418985fa9a9b16446a683cb1ad13616054845701f1350e6ba81d71a8635e65728d73826a)))) (q (q (ReplayFast.packedGroup 6 0x38bc314846301f2005405481e31aee2b12231c1e10c52050423082b508c62baa314c00902e2351457245db95762cac5aa80a91c2514566a68af88a1b1b442df4399820e2bbc084810b15422a1c6f58d3f16ce2c1a0f0c1e1073238f4561439983c2164422383651a362bc406f8abc86cb00146d78aee84730034004871f0286359c0028e2f16910786004800d000a0a5c0b880470e3e35d40288591027a016c15a8221011607842f685ef0daa1b5c34586070c5603d407c801503c608e45b68b831a36364211cc00504710a5e2c882971c722db47238d64852f148c717853716da0ef45b541e1820e00240b88005008e04f402d8221056a1c7c6ba80510b22022c2f685ef0daa1b5c345862b01ea0a5c5b68b8315ee346c084810b16ea2a9454684e91a7e07bc0f0429780b608e622385a10227164436240f5800a003400485231c5e14a429b8b6d15de1b945b5405b8b222d545ae8d1b088e2d5a023cda3088e2cc2002c71f001205c46ba80510bb618a40028adf159a044c111808a800b00142ed800902e2164407a804700b625ec11c8141164e2d7c14b827989d22d5a11cc59101ea011c02d897b0472176c19c871f0aba15540a181db0a1e133c4bc405b8472001402d81411bca09e202dc0f5047218a42ed871f001205c46ba805106ca016c0454365873203d611c80050bb60ce400481710b2215542af8145026604d44e38b2716be0a5c55b842708162d5c27484471449011e07a8239000a18a42ed871f001205c46ba80510a1a011c0458515067216442aa855f084e050c1b281da808f08e4002800d0e3e00240b88d750bde1b5c30380fb0152011c55b450d8472001431485db0e3e00240b88d7500a21434045805b0a2b0504593822316bd016e00481710e3e050c0ed822300b62b92286c005073211840a0846304f10e6611c800d00121c7c0a18d6715d2037c11c85911586111c55e83a119f60c4c55c4239800a18a42ed871f001205c46ba8051019e04f411c8b2716be088c04585ef0dae1a1c14b8a8116ad0a5e38f800902e235d43148051000a176c5af8b270446022c2c883a119f60c4c5a940f5800a176c19c871f001205c46ba80510b2215542af80f701ea0a5c0a28131026604d44e38ab7084e2c9c5af840b04462894274876686cb088c5588b31081614545124297852e04f400680091ace0c8657480df15690a5e08380050c52176c006871f001205c46ba8051164e2d7c57582230212042c0458a9d150617bc6f58d3f0dae2c0c0f785bb0c561432002c6290bb6003438f800902e235d40288b29011617bc36b86070c56044c0028131026a0c8414b836501f206bc00a80a50152077454881ef036e35c455681f514e50d9600481710e3e388415a8d72864335d419080ff015236e2190ce21056a355a14bc1070e3e00240b88d750c5201442ed8b290116044c002813502620a5c2f886d10cfa17bc36b862b0c0e003407b81af06ca0e640db8321150a07bc0ee8a9f02be2ab2542c5910b2a01ec010804907420eba190c3210b422a3a1ccc06d021e0c842d08aa686cb002438f81711aea003431485db165201440458113000a04c409a81af07320a5c2f886d10cfa17bc36b862b0b2216540db83651a862a7c0f78d3f150a29e41d94a9f8e3e00240b88d7503ba07840af8b0d161613a45824365801200342ed871f02e235d431480511652022c0898005036e0a5c2cb85930b2a01b4109836502aa14f4122436580120ce42ed871f02e235d431480511652022c0898005026200b409a855f0aaa109c14b8a9f06ae0d941b1843916f12a7e38f800902e235d431480510bb62ca42fdc08b0bda1b542eb805e835f355c59941138bb61c7c2c88d8b074233ec1898ad4800b044c002871f001205c46ba862900a2176c594808b0bde1b5c3158607056a03e400a81dd03de06ba089c2970e3e00240b88d750c5201442ed8b29011617b436a868b165e2b941b18d45166211fc1e740058e3e00240b88d750c5201442ed8b29011617bc36b862b0c0e041c22b8005022617ec15a839901fe005405281dd153e07bc554c04900f517ee57281091531001622b8107052e1c7c00481711aea18a402885db1652022c2f786d70c56181c0068d4f056a17ec07f8b3f002a2aa40ee81ef00f600141b18a8a9a9f0a5c38f800902e235d431480510bb62ca404585ed0daa1a2c5978ae506c605241e74d43956229cc5568d3f16cf057c7344b3f82162b94570815f03ea0772554c00902e2176c59486290e3e35d4026804507322a1253cc313074117ee0db8008852f00240b885db1a9e176c5548d8b0e3e00240b88d750c520144594808b0bde1b5c31582b50bf607740f782968bf7176c38f800902e235d431480511652022c2f686d50bae001c1b3805e852f0a5c2ed8aa91b160ad40d7c367000b1c7c00481711aea18a402885db1652022c2f786d70c0e17b436a85d7001a06dc02f8005005a00bc07c8ae1035e29e21ccc0511a850a5e2ed8aa90e3e00240b88d750c520144594808b0be21b4433e85ef0dae1a1c0988135052e17ec5b28b8316ea0c241cc45fb80a216845b38b77158a0d74184840b067d0a5e09a81310bb62aa46c582b50e3e00240b88d750c520144594808b0bde1b5c30385bb052e00ac026804f00920c842d08b77158a2c3418580a902be) (q (ReplayFast.packedGroup 6 0x2c8a55bc4e915612a9e59984c7161d2a961128b0e9543022c69e85ec8cf319e42eb4a9f89822c8254ec4d512f12a4616f8948951707cc40f4a879cba397a541c2df1cbd2a0615a827b11c529ae0f48b269477164c2ca8dda944b164451e850f1475279e2a2851e938f022c34385ee8bd316445b68b311706346c15a85e916e925c62c8897508ce25c24c5cd7f0115262612081e8930f19ec343c6d70d0d25862c883bd07722c5a4acc051011617b436a85d700be001c2834861961e386c53d48319c360eca3b3c5290a161b1238fc6c50a16262a362cda513111a4613d862989d223aa2fbc36b079d176e16f89508b970f642a2432180ce0c82231c15b0a0d0e7620080868733086c1128b10864302a413d808685b312f44c34297963e2e0c2ae855516da136413cc4c7130d044e0ed8b5e81eb2a24108805b83e60bba006c591074100262ae855502e2375a002c71f000a025c046809900122b3c53a8adb074e1cf46c54009800a02640468097001216440068133026a03d46df805b02260a5c13c8b5d16ea2e0c15a85e884f30a5c02d8005011a026407a8dbf001a04cc2c882d912f60c842d082788643016c2c882d90012001404b809901ea044c0068131158a2df41908971080a119c5c0848912e90c86004805b001a04c40028097013203d40898b7d16de04d42c885550abe10841be805d12b10b6614b8009000a025c04c80f50226016c0468dbf001a04d409981310b2215542af82b5156e2d7c5ab84e905b210846e68b5a85b300340998009000a025c04c80f502260a5c15a8b5f011a36fc5ab84e915062d645aa805b0b220df44f383ab06de2d4a14bc009000a025c04c80f50226003409a813302e208e2089c5231c5e2cec29b8b6a80b70014046809901ea36fc00681350266025c004805b022614541a380f5001a04d40048005012e023404c81130a2a05c4023813300b60ad409882d9088e13a45b6829701c62dfa14bc005013204d45bd808d151a0df44b083ab06de2d92089c5231c5e0a5c5b540f5801a04d40998131000a0264046800902e216442aa855f0672109c08980f504720c8415a897b12e20e6c274839906c90e6e5c1840b15890c862af85550672109c2c88b5d156e2d7c5ac8a8308160e9c13c8a2481eb044c00681350266001404c808d012e0c841cc8365088e03d45a143999aaa168454683a716f50d965bb83478b422dd207ac00902e200140468099001a04d40f0813306420ad409882d90152044c040871f1aea0c2c2238b8309d203d40db8b0a86432d745ac8a83088e218216cc6e514e60e9c55f41e1966229f45978447074e2cb2089c55f001a04d42aa81310672109c09980050132025c00481710b22148c1a3811303c20c8429b8e1905b22d0a190c59116b22dec15a82d9881625c20f0c00902e2001404b80990a46044c00681350266023414b8b59056a078214bc53714fe2d0c1d38a6a83c3003409880050a460d1c2af81350aaa0ce42138099011a01645bd8a8b088e102c1b38b7112ae0ea41c54113964614dc597400d800a025c04a800915ce00346b38ae8801b001404a808d14ee026457983a715e2003418483ab15d900360028095011a29dc04c8af3074e2bc4004817115ca003457c84e9012e2b9c040871f1aea2bac16c82b515ee04fc55580a901ea06dc57040f580a200bc0af8de303c5003600280951062148a002c0090e3e1644002800d15ae346c7178d8a801b0014006871f001205c46ba805103c203d40988133026a176c14b808b0bde1b5c303862b0d0e0c8471785910642346c11c8113073a02a407f82b50735044e562811316bd0c8655d8b2b16aa044e05482b501fd03d60f080050e3e00240b88d7500a2164407a8141027e176c190811306ca346c31483990c0e1b5c2f7808b0d8a37e415a897b01be144c57c439981f603f405482b5156d044e19080f5027e05040f080050e3e00240b88d7500a216442fb839908c6346c3628df901520ad44bd80ff0a26182457c81130da2042c1dc85bf151e2df46b58e0688c72dbc577863f077e042c6df43998bee0c84004800501ea05042ed813f03c2003438f81711aea01442c8808b0bde1b5c303862b0d0e118c1cc8d1b073a02a407f82b51bf90e7655b8abd0b960e721cccb55056a0e622fbc62901e90c8600480f51c5e0d9207ac00902e20c8407a80050bb6076c111800d1ace2c92190c0f500120034002829703c21c7c0b88d7500a2022c2fb8d67027a0c822fbc5ef0dae1a1c31586071aea16442fb80fd01f6005c34882b516aa2d7c68d839d16ad1a462f786d70d0e0e5c6d145f78b2208e423185f716aa346c1cdcb5709d20e6a2fbc591056a0e644bd8d1b0b423642231caf916be350415a81ef01fe00540ee4239835e2c9a07ac009001a001414b871f02e235d402880f504721a4409e86650bb617dc04541e1800a003438f800902e235d4028859103c204c4099813500b6176c0238297056a022c2f786d70c0e118c68d8d850dcb2b0c2238abc8a2b2e0c223811288c706f45a441e1800a00242c881e1028204fc2ed846306ca346c71786c501be1452362cac5078a2af21b2c13f06c9176e2ed822104462d547178b5e8bb705c45938b2b1c5e2ca2231c45703c204fc0a080050e3e00240b88d7500a2164404585ef0dae181c31585db1a36) (ReplayFast.packedGroup 6 0x2bb41708ae0884f00f42c8855d0b2a2d0c22380f719e2071c59c84b715fe0b86256897683c300f403685930b2e0bfc1e6839900ce2c8c5728b3103c2026c54183c3011609dc2f886d100c618841bf8dd485b3165c2ca821102520b6415a82e1084e111c57b805b1519109e2c88949103e0b7c0f98a7685c316445738a7f1686042c22387a285b316445918a7d15ca2cc408582df088e1eb213fc0050b22296c52e8a5519f20ad454841438b2e1654108859114fe2a34223881f0bf2071c07bc5970ac215542c9829b05f62a1a06ac43100c502de2c984910b222c8c5728b31165e0b7c223847f1365011e0238ad315b22b2c0358055044a02dc6c38adf1c06386c0f483c5159229d40f7803300e6023c2d08e64816f2b2c112805515b201ac39e852715b612ec1dc80b71c3607b453a815b01a902de56c873d15b60ee429384bb1bb22b2c0028a530ac215742af81430126027453a8ac7007a03dc09880b68287089402a8d10808f011c11c40b7823e018c0e280b7069205dc01440f78a461cf428640d58126141a023c047000a299c0e48b4a808f035413f80f70aba15540a18135008e380c70d81ed004e0b6428a8067000a29645378a5514ae293402a83c50066023c6d642d9808e386c5954047828604d42b08555008e0a8c06a827f01ee109c170837f05b217a601e8062867313a46f642d98ac2155415184270b2e164c0948339056a17a4274885d05b225422f4cb2115f22a3c562827b0737042c3c443398b222c3c53e8ab115ca09ec08584430f250b86213855d0aaa164c2ca853d09a20b8415a871f0aba155426885930b2a14f45908ac504f623a447683af09be0dec46e42e196662c3c25f839a828715842aa80470546035407b83390aba050c1708e1b03da009c5958b3f0a2b134467942e1835e0ad458382e0808f035407b8339026204fc0238b3f06fe3684031801f007a07b42c881af056a14542f485a10f462a7c57c4515888e145457b8a8d09d2042c3d342e18b2223ac47184e90a29011e09f813101aa03dc19c8595167e0b84418804715e60dc622385a112f10b862b0855515dd035607b80670ac2155439e85270a4612ec29480d516360154112837105462af4054827b05c20ad40b084d9035a2dd43128621026a1a943688af10c1a198c07c81471cb10b861708b2c89b309ec054822500aa164415a816111c606b42348b290c490dc65b88339026204fc5788ad516ea258404585ed0daa1a2c483835706d20dc45b18b73052f0c4420d834c81ab148c17085610aaa035415185270976148c39e80f700ce2a9414b813516560e6c15a84d9155e2c74571805301520ee404e808b0bde1b5c30380f9020e143611f8a8489b304d400284d904f62c5c52844d982c2015429384bb0e7a16442ae859511d6238c0d683af0726189418880490d4a17d40458ac306f607142598336873704d40338b2f15ca2c3c55883b9013a0d1e02a827b13150a5e2b0855501aa0a8c39e80f7000a16542af814316560a5c5438cf9007a0ebc1bd83111a0610841a642978a461cf40a882411509035629182e1027e1cf409880f70672019c55280d5008e0ad413c8347163e058414b43478262165c2c98447150e0b660e482fc852f015409f81310a4e12ec39e8d5315ee2b5c5bd40478b2612442c88b2f15ca011c598847f124e0b544ba42798b261244002859119f229b45348a5508fe25d206ac13f0e7a164c09884910ac2155406a829b0392001467c8a6d14b60ad44b840f781ee08e60028b0481ef15546ec855d09b2158407b8b1b16ee37143488dd916ee04fc1a340f79bb209fc2aa855d09b218fc6c980670b2e158437282a3047204d414b827903aa380c70d81e903da04a40f7815b01ee0b6458c8aaf15c6218457d830b0152042c019808f0036143403742d984f62aec5558a73098e023c28340f781ee370c25f80f78b2223a449580f70f3109e62aa855d09b218a413c8b19161e0ad427482d8852f15542ae84d90b2e16445908ac516de09ec26088e91256388407b8e1b02521e6211cc5610aaa1b941518dd9052e08e41cd81e88dcb15546ec85970ac2164c098813f167e072414d82fd157e2a1a348c2a3157a09ec474893d056a0b442828b2d11f6262449f427984f609e415a8ab08c532a9c15a8628884f001452d82b50d210e6e1cd86e516750e6e2aa855d09b216441cd8b2116322c7c22384bd12550e6e2af8555084e1644221892b123e12fc1cd8b6e967f001453785a114d92cee11e8a868a1b14342f24b2b8b2a0eca039cdab00e52ca635285fd01a52c5e0e48ab4960f1b942f48a870b420bdc5a846e5888e1b9413d8b1e960b2c14530479d8f120b4c3ce427984f62aec5628ab704f11a460028a5914a21a445374aa78b2215742aa8b2b09b22a9c221892a960b07245a34a818ac2155415180050b2229645288a6119f22a0254fc10b151d25e65c18593153d0a5e15a897909d2168414b49798aaa157426c8b6f1706111c4bc4a9f89222a7c5be471f89d21c7a579c4430bd12a7e2c882b50b4225d423f8af892f3164415a85a1153e25e2577c1c905352b5e04e850695ab2dc404e8af09587001452a809d14d12a965528221043e2c52552caa5164d2afe2238b4e81ff077400a816101fe2c6c2238b1e9573385428f4ab7956e2b1211dce490476))) (q (q (ReplayFast.packedGroup 6 0x124c170c0ab067109fe3b3827e816f02dc1b882b516862bdc16f82e081ff002402385930b2e0bfc07b80ff0a4609e41a5427f84fe0ff4573809114ed0ff604d808f14fd0d2e1eb806285db015c5a4427f811617b436a85e104fe2b9c57f8a7f021600cc0fa806e84ff17e46a342798b2a00f402183b481ff011c51d40f782e2001452d8a5d14aa09fc15a80ff05be38bc51d852314ca0f5c1d5894306b6298a023c009000a09e4004800501ee011c00481bf05d90ce6211847285db05c4002859114de296c27482b51a25011e004800504f2002402385270976148c2948e2f0e7a05c46ba859105da2cb45b88ad516d2088402b83bb06c2022c2f685f10daa1b44345867d07a639441a242ed8012149c25d8e2f0e7a05c46ba81bf000a296c5618a6914ca08841dc805706160d846cc4047801200140238279837e298207bc1bf14cd011e0048047037e2cfa02dcb4f0b422d42023c00902e21cf40df800514b60ad413c400980b604d40048ad900d6011c5698add01ee168456f40f795a60bb45688acb159e2b7442d800514a60e640e38ac901ee024453a803d00c60dfc6ec40f782ba03da176cadd10b62b4c565805507322b3c0028a530b26165456d809f15a2071c564854502ba141c25d851e80b70024565805515b201ac0238ad307322b3c0eb85970b260bfc56382df0136016c6c38adf078a022c2f686d50c7a352472181ef0a06118c0f5405b81362b4c16f8acb00aa075c02d8393150609dc176405b80d6016c0d3c5290a45016e04d80550c2d0026023805b16ae069c09a8339026a002207bc05501ed002658a806716ba0f0c2238b47000a29842ae8595038e0d2c1b28b53096e0ff400481ed06fe007c03143fd96062cdc2cb85910b2a2c9c10681f1095a213a1b2c04319e10d2e59b800514c2071c581815d043201542c9859516b2027c28384bb13cd0b662988d46834f016c0238b57034e110c16c433996ba111c16cc113166e15742aa85930b2a14fc268852d1449069e5a38b3715d6026c58a821900aa001453081c71606057429185290a4e12ec0d3861d0daa18f411b81ef03e229aa07bce4f0a0d016e07b813500b50a9e15a833880b7016c1b282a701ee016c02382d90696168458f855d0aaa164c2ca853f09a214b425f89c905a21b1216cc5610aaa2e0c2238a8702620a8a153c05b06ca164c023859705f603dc02d83fd05b20ff41a5855d0aaa164c2ca82a70a7e134429684bf1c2e1b121fec0050b2215742aa85930b2a29bc5908b83038e111c153853f09a212cc1cd827b02622b121cdc92b125e136c49441e383e2207a07bc05b008e0e6403385970ac215542c982ff01ee2c6c59e8b7715e2015416f809b1ad22dd409f82a3157a24b413d88db056a144c2828b2d0ed635ea07bc04701ee04fc2b085550546164c2cb82ff03c503de023805b01ee0d2e5a285a116850b862c8894912a2111c2748b8283c7110c54340f7808e016c59f81e301ee2c8416cc5a1163d078e57c85a115ed03de2c9859705fe164416f80f7088626d42828d81136d03de04d80550732019c5c18e39088e022c07b8a830be209dc3688621038e06940ae8b0c83bb01540d341438b2e16546ae81e881ff00145378a5b14aa13a415a85da80b71654023805b03da03fc0ad8027003e0e642b0855d0aaa164c2af8131026a149c29182a30976050c2a284d51a1610846774143826a04c40028a5919f229b452880551cba069c054827b102903fe2c980470b2a016c0f6815b003e15742aa85270a4603fc16c800514b229542e0805505be0d2a07fc01f000a15742aa85930b2a0b6452e405b808e15842aa85270976016c58d8b2d01fe04c409a82a3157a13645ba40ff965a058402a8b3d15e20b7c04d834a80b7148c29380470ac215742aa85930b2a016c0988135054603fc0a182e11501050e09a813109760e645878b311562015422380a904f6397440a81aa81ff011c07f814307fa2caa07fc5970b2a08442b08555054600142c88a5b16462c3c5988ab1088e09ec07b880f038e17e202dc5230a4e011c2cb85610aba15542c9859505fe03fc09f82a300b6077415a81e305c300f416cc5451b6e13520f1c00514b2297452a8a5105be09ec46d41dd827e0b6202dc5930b2e011c17f85610aaa149c29180ff027e0a8c54384bb0732019c2ca821102520b6415a82e103ba2b8c02d8a7a83bb01546c4816100aa189431086a50da217d431681e303ba0e4c0f98dc101150b862b0855505462c445738e27073629fa16cc39916462c3c5728ab100aa0b7c04d827b05d909fe2cb85950422001452d850d14b903fe2c98597008e0bfc2ca827f05b2145415a854501fe109c58f844705c114562c98597008e0bfc58780ff016d03d65968b3d0b2e165407a4143856a011c1cc80670b2e16442ca82110a2a050c0f98091103e1c04411844707262c7c04581610c611456002859119f22a2c52643fd856a164409a80050b2e165452e8b43088e03dc0e3820d15fe207c0fa8a7f007a35c46788d0b15362ce45a083fd12c914360028a5500b629320f0c5f3011503fe02a85930b2e011c17f839900ce09fc16c81e1056a109c170844715ee0b7c04d89510726022c2f786d70c0e18ac07f81f11616071c5a742e1807a164c2cb82ff0b2215742ca80f712920b7c67881c7096e) (ReplayFast.packedGroup 6 0x16b42c745f58096032a150c5d90bc601c214cc2990ab60a822f9c1ab1b2a0d02283c0550a0d17c602a898a8bdf01a470745ed813217da2edc21b1c850c8611283208b8f027c684405f80a2017a07cc06701f1069602a81a483bf01a40ef40fb80ce03ea1a1c05706850d0602b834080df0194037433f80ae0cfa1a2c057068903f603380fc835301540d441ad80aa06b20d5c0550355034e02980d2872f01ac1cb407180ca01c22e1c6d30c051706369869c8b7f1b4c32a45bb8da618022dcc6d90c690d2e368834a8abf1b4435745538da2186a28ac6d51525144e36a868482cf19c40b345118ce219ba286c6710cc11366338864e896f19c431d44638ce2184222fc6a70d29114636386ba889f1b1c35443938dba0e4a226c6dd0d69112e33286b28887199433b443f8d4a1b02213c6a50d61108e35f86a286731b5c19c43fd8dae19ca1ccc6d70c310e56367855287271b242a943718d42117a0b3c61502cd006e2e1801a869716fc00d43398b76006a187c59108990c062c8844e85f3164422842ef8b22112a002c0050b710bb62bb8d2e85c30c641a642a78086340a151c00514d909fe0028a6884f30014533423b800a299211ac00514b5075e0028a50835f0014530417789f6167a0b5c0ab0195050e0fe811d8c9603fe363863881ef16cc2a240f589fe083205bc4350af2161a045c21b01360b7c11a40738912056202dc62f0c15011e180859b05f100260458b4b008e04bc004404781162d1c00480470116028403580f30ac2155409b829d03ae164c2cb82fb150e0e4c02d8171037608ec039823b166a2ba4029809b05be35bc6a4407380d604dc5558ab302d60b7c07f405b801203cc2b08555026e022c14e81d70b26011c2cb82fb150e0e4c050806b00e602dc1cc805b01ea2cd407b8ae90d12026c16f8d4911b6076406c8a9881ef00242ca811d07660d941da40f5826e2aac559809b1b75022e004812f0012011c045800514ce070458d81c7161205745ab8399026e2af4029827b034a187436a863d0ac215541518b3d01e6075c2cb859305fe2bc404d82df11b608d40ec81ef1ba1022e07b81c1038e04bc09b807300d6016c58a8aeb166e2c0c10c809b02ba04ec5ae85110a0e12ec25f85270225016e2c9859705fe04dc03985610aaa0a8c03580f303ae0e645438393072a05ac02d8ae715c62b8413d830f1c82189435285f50b8e022c0488af5014603d202dc399026e01cc02d811d02ee026c16f8d4903de07a40d7405b87fa050c02d82df0bf2352202dca7f15fe2c8c0fa805a83c7006c6f08624835f036454b81f1153105de06c8a9a82d704dc5558ab3155a026c16f8d4903de07c40f48ab081ef01ac07981d7026e00142cb85610aaa164c5308a5d14a204bc10d805305fe170452a80f705be07a40b881ef054635241c98a8281ff05c402b873b157638bc55b40f7826e001452e8a5114aa0b7c07b80d9149d03de0028a5b14ba165c2c88595023a293410881f3105604ec21f8a6c808f001402381bd037e297a07ac0370035011e004812f008d02de05b8ab48143001452f4047800a2c1400485610b2e164402380f70392071413680a11c3607b40118105019604b2050c009008e072407a81c501fe02820adc0ad019503fe02381c901ee03cc0eb81370aaa157c031837f0712108c5a5859107aa11cc0d784e916a103de01f85970b222b0207ac009008e1cf40e481c5157208fc0f480a18b2e164c17e8009026e15842aa82a3154a2d2c2ae856102ee2a1c09b807301e6075c2ca806b07260e545928ab5016e0ecc1d7811d007a2c4c0b08d4b0c4a1a942fa85c700c60cbc01480a1003603d454a803715c103d66f48b4c816f09ec589407380a60154557404781e6075c09b800514b2299c52a8a5100aa0894035827b008e29bc1e284e914b607a47018e1b03de295c526808f00b700cc039404780d60154002873d14d22b0c1dc808b0be21b443108e4f035a056c0b081ed14b500260028009008e294c0e08ad0808f0024002805b008e00240b885970b2a02dc07a80f7038206ec1068b4b026a0ad42c88b35169e111c40f81f1160103de07a82b5016e011c0048171000a03dc07f81b914bd03fe0028a5d0b2e16442ca8a57041a078a07bc0051a0103d60048171000a296c0e08b24816f00240df8005037a297a023c0470012001402dca6103822d1a023c5930b2e011c17f800902e200142ca805b14ce2cf45788b2d01ea0b7c15a8951016e2ddc282853f12a502de01e8a3b0696148a02dc5930b2e011c17f800902e2165407b80ff016e05ac02d837f0376083417681710b2a0bbc1da82a703660dda02dc009008e164c2cb82ff01ee03fc05b816b04f205c411d85910ac215542ca855f0c7e09fc0e081bb00b609b41068da7024e0ce41c483d505c2032a19cc5970012011c0b8823b0b260bfc07b80ff02d618fc13f859503760834176cda11b4d09fe15a81711aea15742aa81c10376133c176827f05df165c2ca8211168a2be42fc82ee82d7164c2cb82ff02e208ec6ba859516462ccc57283c501360b7c0dd853f0a5a1cfc0b540b781fe002402385930b2e0bfc07b81710aba165405b8279038206ec25983390b2a0ebc1bd8311066d0ce62b0859704da165410682791656165c2c885550b2616542af8da7075e049c03183870196)) (q (ReplayFast.packedGroup 6 0x11545194aa78b661242344c6891a52379a279c49d0a1e13ca552ca8113e91b8e22886e30b492a7e285873895370b446af4a99832612e23ccc2d51bbe38142d2460d813218323b5c7990ed51cee02a873a82c301540b044c78792131a54bc09300e1182e27b860a8bdf08842f745db8136176a1cbc3b9072d2a561698d2c952716bc67e4a9180ce01ac56c80691ba62b32082c591020a00941d08a8f827200223a5c5af0e952a360e485408e2b019c03486888e23105c33746918ce605fc34886bc896f12dc38884f70e3a13ec2708716896f166425b84f70e3a13fc37f82310e1e0acc67e871508b21c4a38dc6730e3512de0328069151a1c7427c84f50dfe1c6c38b86730d7a12dc0fd4a8d80d601a438d84ef0d7a12dc032806903f613fc37f4a8b803a009419b4a858aca1352541c567053d022e0f8808a9503142c28289f094ff057411281a494f7129c014439786120e5a53bc03b06d212b41944a7584a2032a539c1690369109610d809f0a621092537c021069929b618783a085d308c41744a6b838612ca534c1230b3d058603481610671299e27b84b294cb16641db4a6382ba0692530c1d919c9297e28582d30e711b765c58c2d06c630ba10fc4bf0db9059610f8db282c705940b1839289af127c25944d389ae155c269453986ba32fa224c53903a10ea622483a90249297627f8079076d25c60ae897094b70c2c1cb4a5994aa2eda52bc5cd051929561b1836b19751996332807094a715ec154883094a313f42cf4617848e185a527cbbd01c22e62526c0d9173128ee51d80df01ca301251dcc1101b63122512c1ad1ab2034a4f3cb9f01b22e422f3c5e701f5272606f8c7a936f0b4c69689b585c6262e28886e68d2b0b2434a49898c8e09824bcc0df01ca30224bbc49f09a925c610c85068dbb057411381dc8c1b0f3c306868e8a8702a406943ed87da0c7c2b445418a8216642a14697889a1912349c5b307b2124a2c5c57b0556162a257c3250d260ffc2a68551095e205413046938d261a5c22784d90db9147e2758d510b45076e28f81da92c30acc4184951893e12c249fc503093a13aa108c2c909fe01e4108493d85a60b9248fccc317820d7466349079762324c1ae8c948dab15dc41846ab8daa1aaa430c18f04e918e631c805e90bb143c62f485b83ee2fda427c5770b1120c62d885888e9710cc3a5482b85aa1a82411c2430a89207e323828c902b113c32547a7848e02ec130479983ea07c45fe476b97e607cc64447678aea34923b0c4510cbd1d7e32d86528eb7348c370475787d60be23a9c3d509251d2e2bc858a82eb05cc0ba8568898f131c1a2473f819a0e8239ec06b0786145239dc2251b391ce62b685a48e5b30bc1b58c2a8e3f0104031470b893212ba274c5790e150a265f580e317a10a06140854b0511082627482088e33111c1cb42a18542017a2f3c8510bce01c207cc0a901f11c2e21987008e0f13ec25840a3814602a45e947018b5e161a368cd83046d1ace12882c704dd1a96690866a8d4307642828ca88d2b01e409646858566341a33ec18f04d918a62d8859e819b0fac18740c9819a007406443038a0a169215ec6a10d2a164415e83030d4a167a181c6290ec20af403280690b320c0c3ad84fd0d661c2c35e84510ebe12dc371850503f608ac118873905660bec2c482cd0ad61692181c4ff0e161a142cc86290ec20af403280690d7a12dc0fe81fb0da219f40bf822b0e721d5c38c8157055e0c0a314c2bd0b2213c62d68628857b019c035806500d2167416482c70e161c643968249057a197c07f845103fa05e40bf875b09661d7c24a84f08d4b16bc35246f986320d3a372c5ad0b3d1b76131854f095d1b6627a85448daf161c2ab84b28dab136412f46d3828a123a350c6a10df10aee16882ba8da30194034869c8d6701ac03484f50d661d82367c58105391b262da82430a7d1b1e09a848c8d8b16cc2cf46c18b660f6c24946bf848e0b4c14246bb857e09ba35ac65d1a420a32359c75f09df141427746b182ae0bf2357c4a300511aa62da824306051a9e25184a100511a9633e87568d47054c24846a188ba1d2a34ec23103f51a563a984550e951a4625b81fc8d13092415e468589f61d7c3ad867380d601a4339467d88b21d2a33bc23d05f519ce24c84f08ce301543408d971096367400881dc8cdf0c4472b46658bc619ea331c099011a025c5ff46618cf2017a32ac031012e193e1b7805e8c7f0fac177460787d611c4177420983e2057c30342079ae2047c0228209040d132e20280d28527106c1be80d705260d32264c07902510bde01280af01620d5426484cb0ad10bd617a82f71ae2047c0228207840e1892149c28b05260c7618e831b0ad1171603482210b8918ee163826c8c731c1c0ee46358aae162230ec61d035118c6128826c8c5f0e04031453589ee14d42cf453b847a369a29cc53b0a72167a316c497095d18ae15a80f88c5313dc2cf4625818e0334057826c8c430c1c19f4315862a0cda28dc219097e14b428d461d9b2a0d1230dc249056d18666f38d29056d185e12f86470cd20b8a30ac40b01a5184618883548c1b172402f420f89820c1c1a040f787aa03da105c20f0b3a082a305c3d70a89181e10b8d7d03bd180e2e98394862f14441724315862e0c542b44601850617e632486448bef) (ReplayFast.packedGroup 6 0xc3a318c2a50c6135ee1ec83ae8be7130411285f29af3253c16a88fa9aef023402f45d599ca0b3c2ea4c5b8b7e17041428551081d262e4c5893c949f293c07580df18b5300e05480fa82eb05d40f24b97844a145215cc24b05712e266018b97171117ae06c8bde8887110c2f54b338af62cca3d8c7e3029a1ec26bac131024d35ce01f80ca9adf035c00e80629adb0c641aa46718ce20d0400980190a0d35ae27a86c89ad3014c02a82869acf16742a24d658156035a4c4c0bf1311357e027819c969f15e45a74d5d8562065c6ae826d0b3a166c31a84b29abb156c2b285890b3212ca6adc5910dc9078623681e08caf090c2da8b2d0cad355e6e582fa9a93027c1de8d488bf315c42fc49b9937211644d0475b8ae21d6c69645fb80a217ea185c3c106160cfa6aac0a501f5300e07280df180531766aa8668939331744e48bbe9aab196c6a9c2490571354612483929a9f092c1678282970705d40f641e382ba078c53f4a03857e2e0a3ecc7d9140535362d6860a831b13f40c6467d858a19f26a5c2c50b3d0b9e11882e696872d0c6844d458a4e14f26a1c2d113692ca627a833516512e5e07280d9172d350603181ce99470b0c0ab812c89471184247418d894606342594ca1825a04a405685f4990b01340654abf85a22afc6f341f983b207e2526c471149a046c2474a4d88e2033251dca3b175229345c546978d2e13b2641c1f105c5216e650885b19051dae3b58ca317f207dc6424d3d8b3614fa695c2d305a22012691c2d1057120b6413845910592ff60818bfc952f00d454b4d13862600a2006c00d001117362e6825e9a23196c365844505711afe2b886be9a130b4417245f995ca17e435f4d0382020c3a602c1d91809340616888dc853f0a7c05a856899fb12cc2b2826c818303040144cfb84a6095401445418a4e150267cce25053d33c608182f88b0333442d08cb287df16041f782590ad133be1688e6099530b4415b4c89928a0b544784c7b8b7e1b82057c0af016215a2628c135024d30166f382d115812ffe1688a9e97fb0fcc1874bf790ca0b5443c4bf388c212321d2c3a50b3d2ef61888350973f12642754b9983a21c7c0e54b83855a1aa251ec45514792e061d6849096ff11544624b7b8ae20b4c5bd46c1886e1b025bec57b15d12dee282823113692de615782fc96ef262c2d24b7585a60c5c56246878d0e1a325b9c57714f716bc21b85868ea716bc21b8752894f129453d41b1894e06c25b8c56f01a22a545b7c69f0819208e22c8a06902b13dc1eb88228e1716d440a46ab8d561c2a5b6c189032a00a25b5c2470ae2170a5b4c3d716cf13dc1db45b98b7219a22f0cdf5079d144e28985e096cb0b4c2828af8962b098458a840c96c72d4c5214b5f83c2108c2374b5d96ba28e2257c0bf095d2d7622a8a12909b213422a883e96b708c46284b5988b2285a5abc247017e09825aac0f3024d2d4e15986d496a315e421a8d2e969f10d42c64b4d88ca119c5134b4b88a6116441e4b49952a1b6c572486b8ade15c443546e38dc62ace24c84ec83fb05fc55981fc967b116459e4b2588b22c925a2cd2b16871a941304b4188b222c259fc01f0046032a59ec45314092cee48b80d113f52c660938129008a032a508cb1914212ce605a80d6966f16242c7857908712cd62828ac496670aac2c64b318ada2782116c22f045a0782597c5050ae2168a0d8c1b109a92cb627a84d6965713d425c401b90a2006a570c4f515c12ca60cc84b8924f115422c8926964f116422a89b2915722ac45f845311512c962298a0a915722fc4554503893a140c27644cf8a46133a591c2fd03860bfa1dac3a107692c860dc8588963f15fc0d9849f09a126d64da85a4963b0d3426a4ab3956618da58dc50509d6151c2d247cd9636116422d87cc9637284422e87e4962f2c5c58cc45908a6282258bca3714212c56323869a962308c40bf8616961f140429f4ad388ca2b4a55dc0bb028e2aea514c46914512c36251818b09650996132870a9617115c4544add8a1e2b746a8873895c713d457148238b6a208a584c91308a62452501ca0308a6115c3e34a039406116c3e24b0785a6185a566cacd13392c16502845314192c0e56e8d5116051f6622e87d8946f115422c8a368fb3115422c87d89607143c2b685a2917f115422c88be895f10bc2574b0188ba1e1257fc1c30a891e5622c87948d5f12e425983350d5d205612182fa84cb20541324afb88b622aa57cc9b515892bde24c82470ae22b943258645089e0e4c1fb870a8f5f11643d7478188b21e0257ac5ad15d52bce1ec849095e30f642464aef87b214f2576c3d70a792bae2bd82ab0b112ba621b8d2e95cf05fc572c24704bd2b8e2d6853c95c305e426b4adf82fe099256ec49d0a1e13aa56dc5010d912b66115820c95770b4c55d431f863e12a256bc23f0a890c5e18b86e695ab0b4c4894ad388ce2882568c2c10c512b3e012802101952b36229899e84c7091c1314acb8b5e167a564c563099d2b1e2d9848c958b15c416985a4958702e4079812a958334a430d4abf8db6169255ec2d310e92aee2e68d2695730f542484ab5956a287a100c1d10402073a55bc577099d2ad62858a1a9567348413249f38a0a143c4f94ab18a0a143c5224aaf8a0a143c50e43f587ea15a2556c46914552a8604f8aa09557))))) (q (q (q (ReplayFast.packedGroup 6 0x19c14880891b3a365c1b083448113022c5ec821917ba06a45ea80df01110a4604584c117b108a60018be903522f541dd809d01162f6411284c1001d06a60018be90776022c5ec8013025e04d40998b8517a62fb45f0809908160c82041c00317d20eec0458bd9080e03845ea8013025e04cc5c28bd317c20264190400381062f7400180899bae2e12041c003170a06a45ea808b17b2086404d808306ae0e241bf838517d62f945f184c1060e19c404483c70c4e2fb4341813f0686101c5e841ab84f629fa041c08b17b208640018b8506ca018c38f8daf003e00840158bd702ba020c0ee861f0732060c0f781f103ce2f6a041c4bb098233cc5f2401594fe2f5a001c08b17b2020c00a809517aa04c45e8813517da04cc5f081ab17ca025c5ee800304522fbc1be84890a6e0f720d5c27b09820d9c20585f30032187200ac08301162f6400a8be509820d9c33880a3844a150a00ac08b17b2020c53880a317ce01ac0d5822909962f8439d8afd002a2f4420d834d004a0a4c5ef4015844a09ec2f881a5097600541ce83528147028c0d5c37d0451028e18c808b17b229c437c82e10afa12ec1d18be300620dbc02f85d71ac605945ed8d1b07d62e0a041c28917da0f0c5f3808306de3702041c08305122fb41e38be50146175c1e18be700be00c46e040898112022c5ec84c1078e06ac5f6813f02822f4413d8be08147358c044808b17b2028c25d816503ba363c5ed40a381462fb4144c13f026a0db2051c46107862f9c37c83191ada0df414481370e7d022e0458bd5035204c4097813502662e141448bd317da2f84001806717de2f7c0de81b917ba2f5c04b821b005e028c5f482910bf60f1c1e18be517ce13341be86f885230dbc1b38be317ca13341bb40a386e60a5a045c0a301be000c114809517a22fbc5ef813d026e04fc0dc81bd17c22f4c5f68bd717ba086c033802f01160a445f483c917ca0d9c1e385fa879313341be841b06a50a460288373077a1092045c0df17a22f7c14881b917ae04dc5e98067037a2f7409e8be1043604fc5f6800317de025423a847f17d20f2404585db17b614a46718ce707ba12ec5f28357078e1dc21e4c0510c8218f42e4873d0caa37621e2cbd503522e1216fc37301320a5e1de85fa829f2fac1148b8503522f54070847d17a22f7c09b81c103922f4c5ec8bdd00ce015416f809b08f6184c086814e84532fac14480eb02622f52001c00307960f145f6813f0511000e1148bd900062f4406f8bd5026a04cc5f685a117c1000e113813117aa02540758003052e2faa114c05100b218e411484cb17a22f8409b813117a62f5403380950a2a2f7c31e85fc878b0f241e583bf078a2f945f68be917ce0df46c8429786ae0d9c1b78be5052e2f8a31cc63902662f5406f80a381462e1231cc0a3170a2f8406f8bd5026a16845f645fd837a2f7416f8d3a84532e14114854397c2132e099813d06db2f541a0c0df17a106a600980a383822f7a009cbd9014637545ec84c100262fac1538be306b60c1c09a8bed078e0d04340884b0cfe05bc0d4827b02662f820d4c1a9002a1852009cbd900262f8c1b684cb17ca0c1c0998be1026a04c45f68bd1078e09ec2f940a381462f92265c0a317b1004e1538beb0086018c1b2837b17d2004c5f241ad861229da051c13317c204c41128135025e2f445f68bd304f6028c0d685fd1096298c31c41ad8a86132c2008beb070200465378062801f014c13d800f1b3a021c57e80150359003e00780111449356613d81ad1ab2150a297c52f15412d861de8b608c7318e45eb4dd99b822f9a23dc21b0a290f4e03482211b390d7e04c805e80270d7c1dd805707a6004c09a813317da2f8423d84251bb10f4e1af83bb07a60cfc2038dd582622f421e9c35f0776365c3478dd717ba37541e94dd997ba375e0e48bde87a7027c29883d29bab11ec09a8bec9ba313040ee435f86c60d7c1ac8b8517d60a9c5f14dc187462f8a001c4bf0006374231cc1c717bd000e00180110c7135e635a8d529a5709b4699804b018d253663c88f905aa253263cc2d305a2239a624cd7905a6370240ccd2b100e0b5440c4a7394e6074a5d4cc791752038c62447639baa1da405f87629bab02ec05e87f49ba3089c4ac4dcf9bea0f423c1c7cb017e1e0a6e6c65905c9372e16887a49b8b0f845b84d0185a63402598c56f1661370e0a68b429b830b44474416b809a05aa6dfc17f1809262e4c58a94983307d40f98c189b7b08fc29f4d7789fe33b233cc02d0cf235da6ddc1d90ba936e663980df18a536de06d8c289b67166c2c44b4384922d0a32bc4f50cad36c627d84d6950b156c5424daf97ae12b45f146af89f61aba12dc027004a096a6d6c4f90dc91e966d687a508b21e826d6c45b08ba259a4cfc99f08b61ea23e4c45b08b21f223d1c7a308ae11543d047a38f4611744b24b7785a22ddc6844dab85a2317662e8d089b4b080c6d34da3847e182a6d0c157091d367e0ae821903b9199604986650615366e4ea845d0f7d36662468d95826a124a6c9c2ad0e1519de159867695b30b3c67282e303aa2b626c8c41705c1363627e819b09ad362e0c984fd0965362627a853c9b0f01440298057173936162ce812896df16442cf45a78ade2dbc2d34d83801a0c4c0044d8185aa092c15b4d7f89f612e26bec0ad0162) (q (ReplayFast.packedGroup 6 0x2ec3c287c70bb6150c155878e8f731e143b88dc30f8d1ebe6e58785933e11743d74783919e26fc4c187e70ee3051c5a14543859e092c2a18a948ed31404115853e8e7b0d941d94719985231cc06c8c52844308941108c8c8e0305e454d441982123422066c419026e033237cc2d11aa51b6e2ad85610ace2e0a007c225001d19de160867687830f0452d46d38b6e36820b4c4ff02d106a61dd81a88da313dc6bd46c582123552343c4f70d0d0a7e1c48dc684b3096414f46c38b362932343c5ad15d917b653981d082db012c0b6439784323742179c3c308fe0e5c34385ec85d70bac179859e8d630244368806e8d531564541468b94b23312341c5b315e119c616786388cc316fc141462f8aee135c0dc89768b830e3c308838c8a7b03cc17c4411859236b208dc11b1682233208dc11b0c5d0cd615482288237046c27488ba82370cd42e085af023611842088aeb16a6161c43a8897085237144584411914614f420888d88b83228c29e88d90aee104626f88d4866b10442d7853d11b22dcc21b8aeb11aa124c342887514f615cc1e68897157a155c26d850b11a60cd46c582311001104608d846102ae225c330856b0af615e42bb8875157a22ec46a8a9501a21b843ad85bf0b82154414084c10821198608d84850e0118e6125876685cf02e45aa411b8b5e046a0b4c3331531046e330811b086610dc4588671112e228c29e88d90c7214f446c868311462b2c0b482e68d0716445bf416989f622ec2b7845d0f0a0b24442880105a208c419a850b02d2235401286818aee127c26b8b2116390cd62d286c30a6505a627d85010a1623542bb8951093e135c198833509a205a401446718a7a236433084371146137c5a988d48cc3198444b8da10c5d198629e88d90da6161c2bd857710ea235431ec50b16e90a8e2bb8586823722c41e6848d023610cc45d411b96020f3429e88d9086e228c1518801023618e627d82e789c2234a08dc53d11b20f342488157112e15bc2008145110a0b4417384550cce2314284859117fe16945658a6911aa140408d83b30aee0c3c1708ac8854713fc52e8ced054e16441518469118918be3c2845d116114f6458853d08ba1e140a986278b662bca29ec4e9117613dc2b785b30c4e120c2a2822b0a7a1404458846108aa11742d188c50f0a1b9c2c88acb0586144470546278b660f646ca420f858216d4107461d866e01241d946139b722eca302cc7d18be037c5e045fd83da082a2fdc2c10e1604cc35445f3809a0cda143c0d1050d17c66388c4f01be2ec22f5c6510505179e22d87688887092c3654327806a0c9c22180708a871d6c36f86e70c8e14442a1828c8bb7118423c80cd01e636aa2a1c0d91a1114de05d80bf0f5114562d68dbc89db16c415f8b7889970ccc6bf44c7858e2b2a23ec04d159e0cda0f9c06d03e6216a23dc31d0699119e00f8023018d0c56026831487931e0c05e80bb115d0f164ad814d12850e761ae839c87730f0c38c439d8cc20c2a1c2c1d90a050dde2768761056d003667d800d0ad10db667788f283cb009c0f2435f806a023c08585e6868f1a9c25a434589ee1b121a1cae50db62b121a0c23f09f2172a190c4ff1a950bfe162818f0c610bee22e87ac852f11743dc40c5804a00840624293852602f405f878685271f3c05d88b28523316461780db17750a265118467146909065a68a38845316dc16186b0841f090417d41df949e2ea20d2c0f3056a0be41c88adc823b047412f405b9b02377c0ef805b01f5053e0ec8d80814715942ab829a811713f40c984d68113032451d408585860bfa041c03f0c5d005629b8244802712ec1a2401180620dac1af400f84f60692001c011170a003c1ab800317d2018c021836917c50046007800306e62fa2007c00317d2003c1de8bed00220a245c2401180062fa400783b917ce0ef45f6801517ca00445f583811b2100460018be9001e0ef45f6813f17a204d40708bd4801f020c0098bd501462e140088be1027a2f44007800317d2022400a8be501162f6407085eb17d60e0438f81c917ae25c45ee40118106028c5c2801517ca02145e8814f0702106c008414f827e053c5f6408581162f640018be90112003c1128346801f000c5f48089002a2f940458bd900d6019c0428be717a60c6409b813902762f445f08bed001e1004202834d07022faa051c01317aa028c0338bd3026e0d02051c00317d20224041808b17b2028c4ac401380062fa4044808301162f64009812f02662e145e98be100ce08944ac4089813202741e240838976022c5ec84bf0a4e2fba00ac00317d2020c5e8813117aa02741dd813717a6019c0458bd900aa04f45f082250a2a1a2c09f8bed08fe00543028b84802b022c5ec805500062fa40418bd102622f5404e83bb026e2f4c033813d17c208946ce8afd1b2e022400a806304ee010c6b78be3080206a61ac86208113000c5f483bb01062f4409b8bd300ce022c5ec805502622f5404e813d17c208946ce8d97027e2fb41ab8b610a52083c5f58403068a131c25d852517dd020e0018be90776022c5ec805501062fac0d48bd5013a02242058bed028204ec5f08bd3044a09ec0338d9d1b2e2bf406f8b85002a083e1ab8387041e2f8a00ac08b17b21c7c00a408980062fa40d48bd5013a0eec0458bd900aa08a45f0813917a6) (ReplayFast.packedGroup 6 0xabc52986bb0a3a2a0462f87d7139e034454147d7920203444e647978f360abc52986bb057e2d4c6ae88310ab609b41378195018e00942f983510fae1fb43cb84e109be28ba3cbc0d10f2d1fb662a835b18ad1f5e51684e116751e5e27087968f37294c59387d714a60abc35d8b3d0f3603445a9851d10ba1fb259eca5308ba2c9e50082af0d7624740688b53145b14745578c5e848328b4234824094ab29541ac8bb4961709b4137804b19fd2c1650d84db142d291e5238459143d294601280c68fd72f7413a47e988ba1fa426d87ea942715dc158858890af0f6c50947a98b2229423bdc77b08ba2c2a3cec79d0f51106637c84190519204640584591021211642b845910892b3616a8a9e8edf11743b74aab964e2b324fccb05167a2aaa3fdc45b13f11fd63fa84590ff5220643e845911012fae22c888a92e316444b8439f873e0be25f4c0d71475260610d8d4891ef23dc22c88f092db25b422c898097cf196435f4be5817a02fc3bc4be385a61d9a554c3d916cd19de2d886768b2f165c01e803f1551078e02a81e297c30944695452f843a14ba5efc57518b50e76018839c83e708ac0f9447b9aca11ea5eec04d0c491aee6b280d704aa1aea4dec9bd08b2269203bc4ff031e0b14430867d04a62f64312807717b707b41094bd983da29325ebc7c308ae27da5eacbd508ba11543c94bd59226115c3c74a3784623822508c84d142228dc0ec8974942328440ec8b0992ca114c4b34927924e2c225e9c2d50c711eae3d5899a93ff03444ff47ab88ba1eaa3b2c45d0ec92f4663d8302955b24c422c8916926f24dc22c891c8fcf0f542e047e381a21afa3e5c7cb08b211743f147cf8fce1f3a49acc5301c62eca31dcad31451066e162819a85130a242328aac818318ec0ca81890181245649a8459123518ee163863b04ea030c67d40c1858e030467d826e839b073448a427384a609ca5d4c46113152bce22e89d4941f04cc57947cb8f96283a499c91908b224ca57dc5b515f52e1622e879a96ff19143248d1c922b245422d878e948308ac3cac5011641073622e879482e305c40e64a1994321164520479788ba1e5a5a5c45d0ef10cc62508330909b2d2c426433186621c1a58ec0af018d1e0624f897706222c722edc7810bb51abe27d86ae96f3116451547d788ba1f5a0ccc5b719d5062e0cc818b005117d62fa8c8509692c0658082fc96c302c46424b55828e1ec2357c4b906621aba5a0cd7d0fb10d062d983409047114c41143ef9a3e0fba3e5c45b0f95232e4658459115d2cae22c89fc946726ec22c89a2945328a4519438f990a35cc1c74b218b3a34f258acc5901be2eea4bac45508b225d230ec4f707b218743684aef8b6613dc57745cb8b66172a580c141091d234e11f88d2942716cc6cc4a0d8c8208da464ca0d11911f3e509845b0f9d1f9e22c845d0fcd0c5e18b85a4948b2ff458c4a1d948a116450e48cf9166116446749bf934e11644df46a59bce1a947044a0d88b222b24f6c52d05c51f860d9857f04a233e23e4c7c90fc2117450649d193da11644ec47bb8f7627423e0c7c108ba276257dc2430b9713dc2e54af3857e364a578c78d08ba2402576c1d90dc52b4606884690eb52b263de89d2939f11743c6479f8f3e255214bc297139d2416480845512092af668088ef1a020b544a1430b888e0c2a554ce0d025528962ba8a24949b0b245264a9b8086018a23dc1371ae9096e12d847a8d4704e409986a3075a3612139c46704e51a0e1ec8d950d052a661ef83910a7929ce6948ae693a329cc4e84a57828e02ec52b47bb88ba11643dd4a8388ba1eda53fc45913d9084617181d504560842539c45b0f691e7e22e879e94e30b0c2784a6995ea2022531caf511b9296e32987668f7b11743de49cf8f6a115c4e74a5989fe2b42527c2cf0c2d0a5e22a829693eb12644fa4a4d89fe01e4109451589f214522f7c11f019101be01981f502be01bc6f985ee8183030c0604a398ab616220cdc19b09fa33f251ac5b7058636d2512c0d1048e2c524f4c3d50715267e123857105a62b1436f86e116ea191c2df8659050926761678c8319c90836164820c842b0b2403c84ff0429261e16484fd159525c62d984f91a950cce199870692b703442fc495992b2300404f8bfa92b302440498caa92a707c45f848d9946a115450748d593d211544ec48d389f203da466c2d512a50cae33d83fd0655124e2cc8492918b16442b487b987e60fc401444218f72108245dcdb717652186162886091632ac4523452f877e14ba451cc190005225e07283c1826231da185c3c1130e0c2a442c3d910951ace15286b290eb0c5c54f484b87662aa41d7480181e631722f5c5eb05c9150e274854305921f6236cc48d0926118440045fd832608fc595818d0db20eac2fe481f81c20b92400c14513151f962cd8d668f8f207c33447b98262123a17dc45505f51e7622b899c83231ee43ce4187830e064401447b985a20b543c54783817602f443e405f86ae017a251c14509451dee3bf84550ef51d5e16982d110c50ae616782b88a8715e41f582c9058a0b042cd859d0b1213a43d285430f0211743c284590fca02fc3d7828d0c96191432384510a12292433486f91c1203cc1158757061e0e442308b1b0b522c3c3c1478188ba1e022a1c5430bb72bec3bd45438f72))) (q (q (ReplayFast.packedGroup 6 0x23620c7cb2516b902d6158802680f7216422c884680c30b84368402780c2009c2cd859d039e01ec1eb8d4480f701ec05a81cf00c2009c16282c70b36167459b8a9b032e2174138407b839e018401382c5058e166c0c783d70c162d9c6d38deb00f6007c4e7418f80c202d401382c70b361674698855b04e22cdc1ec83b71bd6172a05ac027016a077c0e940b5804e018416282c7016a063a0e9c027058e119c13581cf1b8e273a0c7c027058e119c1358061039e0b140c789cf1b4e2da20e7c1e5004d065e0cb8195066e0c4c44240b59a7e2aa2030c2ad004e166c163806103a6073c10982c505e209ac05a4213870e0d946cc41df8b36163c50982c704d6119c1c389ce83a7018401382c70b36167467b8a931426074a05ac26d016a0b6c42940b58b3604fc0988ab880c302d41568abd00c20b6c0ef40b5839e0ab401382c5058e1674120826b032e065405a8337004a0c4c3a5826d05b6035c4298da70e7902d6013859b0b1e018412081cf0e960d4c38f82ad004e09040e782c7058a1d2c136819505b60bec03d84830426167409b80d7016a0c3c01283b48483009c2cd8241147209c213acd130765094e22a845d0fa1018603081ce8483371c01382ad058a0bc2109c2130912184a0efc51d03bd073e01381e5055a0b1c0e741e58b36284a0e7c26d05b614741d74027804e073c1a285551a61073e0138a93055a073c26381e50cfa094a0f2c0270b5e28e20e7c02700c316bc509402780c2030401381e5039e1a1a0f2c027031f13b42fb4027839e0ab413a8331004e0cbc35d8486804f073c0308275055a0bf401382bf06620b6c5a783f1048211cc66d4027855a0b6c1988027031e07941b68027031e079415682db0b1a27cc1a48325194e137427085bd1495163615682db19710bf613a82bf055a01840e7827506620bf455e8b4f07e21566120847319a5121e16d83af99720afe1a4845911622ac415f436d943220ac22c8969142e1a844204349955e2ad20c7c18f17b109d60e784a504ea0d2455b4275839e01842528ab7142609d4188859907ba0eba17dc48719aa0da466c4275863203020e7c1cf0a4509ce2b885a50cc21b82137c36d05aa33bc4a3426d8322117403b425585f61e7203bcc8905a20b4c46f406180ee2a4c0304213926a32d20e7cd310aaa13c2030c1cf00ee2d3c03082ad02b20b6c109826f04aa035c3d7871884270ab416d8b4f02b23594109826d0c2607146a6426d82b231246a681c5036e149c3024213832e074e3e487cf09b61f2a0e7c077169e018415681591a0a284c0e7826f04aa035c51d81bb07022a120e7c18f055a359416d81590ab21ebc309406180ee09d413682730fae011403081d3039e084c0da41d380c2074c156855b1a62091203bc4c700ed121e1b0835b19ad077e4f98cb880ef077c68a807683bf121c0ef45618b5e0c82243c861031e1fac33e856100ee0c8431280450b32121c1db41df855a01dc0ef84850b1a09bc2b3812f061e04c416d885303221174644845715a916360ef82ad00ee122c509848905b635c442f834504a709142f641df80ee077c13782550e962fa20efc0770e96359415682db03be2af430941df80ee16bc509874b1aca0ab416d86131aba0ab417e407780ee077a109c67d04a6063c50981ed0b32084a0efc79703be09bc2ad858c83bf131c2fb82ad02b21b540ef479789da35743dd87c909c21f3a36ac2ad161609a417846bb85fa2af2276c4390af234c217ecc4909ba2532178c24503a50afe2858a42848328a412042ad857e0ab435d84ed057e0ab42db8d5705fa13b436a82f1028213b415785b715711b5615f85b702aa2c8a17ec4ed057e0abc1568d190ac2156c2b286d5163a01843cb84ed055a0afc2db87e905fa0bc458047e9855a0afc27682af1a3215942ad85610daa2c7403087e9102a0bc40a084ed055e16dc4f4837d0921205615682bf05fa13b236ac5b70452055c0cc813902822e0409444ed855a0afc27686bb917609ba276ca53055e205427682ad057e16c46ab45598b32369c14f8387076d0fc61f8839f82020e7a276ca2d055a20c42ac86bb02a2340c0a084ec8d770ab45168a3d0d760ab450f88311a1a065c36a81c502a2294451489c8947b0abc1568b4e945b287c15f85b1145a04d451e4a2994520a2426d8ad294530a2426d8a2894a309044e44a2d943e28b45a08b6c947b05045914a2d943e06545284a1f855a345c45dc55b10610e764f98cad198e2f046618ccb012e0e72429c8bb18a520ae498897d147e20ac42942fd8b6e055417e485f8b2a360c1db42af855a0abc2bc883090bb073c12981b48f2f0ab40e944c78e3e217a157c79710ba16c41578439045220c42aa84c70d470504351436386c62ec2507c2e1076127ce4f98aa49407326c0718c4e939f06d40e7490b921612fc2608cc69217325425e8c9e8c0b181425f85f086c732541b18c9890bf371c13a47e9809a2c723cbc7e9141e1e5a3f4ca030f2f217c3cb82ad057e345441886d51aba15642ad826d04de06540638025015a242c276814114da0be43f4490b890a0c3c3f4485f8f2e1f323f4c85f0fd22c1242fca3d143d21761578d068fdb009401080c68faf189413a468b8282124229cc68b14aa14e45dd4241969a09022dec5bd10bd1e6e48584db12111e5e5a987970f36) (ReplayFast.packedGroup 6 0x1c546b482e5030205ec00d86c48b170cc40c586ae8ab31f642c880c309e215643e487cf05561f6426d82130f9515663e787d90b22030c27d82ab04b21f2c285856d161a009c2ed86290f0a1e943d78abf136a05e4115823105fa07b407a4555804e176a136c26d08b211743e9426d8ff61f0a0b4c555031a13f4013808b0bfa064c0b48d8b1afe155c68785590a862ef4064858915d6147416d858b036e0a4c1368c3306ce0d845c683651869162e16d80270192162c2c68c4909be2af22c6cc39186614b44f98367184a07245c6458b8792137c5f2898d1136255455e8a570f6915fe0b485590a86362c2ab84390b0d156627e859f0aab15746c5418d80f20b2427e8193031a2f6a108c55501720a343228647149219a4108861a8aab01e4164869502560514400451397fa0cda263c2d100f2131c33486470cb60a345618d52898f342470481450456132410a80f30e011236125814f05aa19742df8766890f147465244738b2205da233c3090772144c03843f1886e13a43f343a59a9e21ea152cbeb1121090612082a4868b14ac1e841db95820a320dbc9d914fe1f040db89ef12c60db4487834502c2092c2b881db13b21d9c1f0865313ea1b2a1a2c5af086623542c8860708e21b0c1d2848c83b7076c48782d512c50cd6274816083b70db44e841b783b606da0f8c24705a62d120edc96303b609244e8836d0e96243c0b082d50ece194c4c489d883b70aac0f881db02c107c60f8890f004e229406882b313321afc2e986e713e62b120f8cdb103b6009c452890f02f22b943228649048e05845a98be31331076e27489d0836f009c452416188ce07c44c7847313be05840db865702f2076c4818ae50c8a292441a8957029e278a0edcaf502c106de0f8898f02c216d41f8416182c207c44c789e113ca142c0db883513c612744ab824903b20ddc16a8a53120506de1a2816113c2279428581f1131e11cc4ef81b7130e076c28e8957066a044c16a8902836f07c44c785b108e6277c1a281b713b6114c4ee43f188e617f44ef420d83b21a5c14641f192ae0584598847313be09241688487157e16940bc86df0dce196c28883f1195238243db81d5045607c441a84fd0419121e0b089e10a1e278a239c95708e6121c0bf8c0513c5121e0b089e109b6279441a895708e62bd427c8515120614041a18ac502f21b7c373865b0a220fc456c82c90f6d11ce4c7816113c211cc26d89e488e711cc0bf84c688e711cc4ab82491bce19143248486898f20d4254c2b30bf5121e0b08b310566090c57a870b12060b3469c8b9888e7255c12481611662278424b859d058220d40bf84db1bce2794322850914920e4c1ef8af50d92240c28082d51bbe16ac079844508c20c3c4ed416182c22d4c4c74161890e0584280899f08cf009c44e44199b9a1afa1a2c7b708ba27320b0c9e3004e227425d8b53131e11cc4ef849908ce279428284a903020d1448182470ae20b4c59a84190dc61b7c0b286470d6e1b2c30f8d27173e0c34053816089532d4c4c78027113a0d0c243c903068b2bac2d7834488cf11cc4ef8b53004e227428a883502fe119a239cb53131e15dc4f18027113a127c0458b1f09a220d4481819f048e0b4c68e84190ca627943238ae502f205fc59689de88cf20d44c789e3180a255a20cc57117a20a0a1fac86702fe20221f8c51109b2143420c426b90de1164434412d9312296a094c12d025202b46b940858b6202120a4c7b104d605244dd43ef8836035a1f6cbb9177e111c5d0400985b600221ebc17f0c590ede16185b702ed096e12d834c800b0b6c0048391035e065400243b5828e18f21d7cc13175a036c626419d804600740ce439f992a0f1c64e439d985e30ac1ac8c2c86db16bc575433789ea2c345948331005109662bd85890b32254426b8593093e06cc4bb82590622062a197c57f19f10bf617e876f107d090600188a303ee3082051c57b0366028c6f742138366084c09b8241063b15ec2b38cf8842706cc14c86a904250bfe22f83fe8097012c0ce42fd88b2179a158c6470cb60ac20a0c07905921a5409480ad190904e60a0813914890b9e2aa859e857f208422c881c85630a341738d52855b08ac2e5426b85ba2d5211ec5990d4507961618b6e836f0b243d4407d847a01f20cac26f157a0cec62441899a4e2f52066c6a7118902d629681f8804f079401387e1016903063018670804f02d459982b1004e15e469880cd0e9602d417f82ad1aba0b1c31886b3018209440108401086a018c0c48aeb05fa164c0db83ed063a14741ce851d057e247a0c4c3150b261622066c0cd016a0cdc0138d5d032a031c575859307dd033605a8251004e0ac43a58631019a1f62061c59b15d5009e1588d5d004e0b1c05a8af50d6618c40618189053a030428e832f057e1562013c0b5066e15ec12882b11aba009c575859304d50cde19b80b4868b10e459943378af60ac46d98d32865f1ee41cf426b8fda119c13543138d36103a14ec57b0b5e1622013c02704a215ec575859b16162f84699829d0162084a066c3eb0b36162c10980cd0d9d0bf612281d085f725e44f342f19712303c5d380db188d0a964518c1684e32cac515426b89520fd2120c13f061d084e09c8141061d079615280b483bf11644be41d3930611644b741cf929611644a241979046)) (q (ReplayFast.packedGroup 6 0x2d244db8179045603343f24187859e13ec53081d90cba1754690822b1bce05e40fb8d7f17f20eac2d68544818707340e982130186028c042801b06620b2c27b8d5b058e22044b681cf066e2c345948bfd030e11841c88b0316922b840fc42138146006c03d82cb039a074c27b80851ab60b1c440896d039e2b9c0bf86450c8e14243348a9515ee24f423c8966839b084c0e6807b010a084c0e782310146091c13584fb054a097c0bc84d704da07e2152c0a3010a084c0e7896d0c8a142459a426b814601ec0428213039e030c1698b10842701ec0f780a3042608c416785d505722842109c0a3049601ec04282b70256065a0efc0270549028e16080a3042624dc49381df05a20ae2109c2130146009c13582c100f6077c60289148427028c013826b057e084c03d817902fe2cb455642bf857e0b06051808511ed0afe051802704d6249c0ef81011229084e49980a3810a2bd401382bf014626fc0e988cf042628740808a468427009c467807b03a602144df8a47180a05e40bf8db1143105d60f48ca4814701ec01380850582073c15b82a503b2092410982cd02ea028c0428a3282eb021403d81ef057e0b040e78027054a092415b850503b2164425d856d093a0e1428e86b90af60aac2e18ca507be05d2160c2bf00f607bc042823105720b34168896d0a0a0aac051851d048a32b2051c2ab01450ae603d8231004e0b8c334866d0cce1adc2e78509153e0b0415c811b03b20c0c2a58212858325b42828b1b060614cc2d483910ade118423b863f12e50ae617186690cb601ec352861b02f205fc0ec811d1b620ae215fc027010a01ec0f78aab031e22ac58b8a1105960b441248212856f02144de42a5810a0a92136c57305a6142c4da419783b2084a042ca5304da006c0cb859114e20214013811b119e09ac12582bf04da01ec0ec82b70cbe1144042850316a6232a15fc2d504db0734042c0850036065c2c882c30b6205da042c0850566006c0cb807b03de030c08e81d90b2229c450c850503d232945a9851c8427141415b83770a1a151c3738302823b2d6451f4085832e164400d82c30c5201ec0bf84f704da092410981d9010a0b3430c40858036047411581510109084e52384db04250ae65218459143509b60e984db16a607e64b5845912fd0476124807b02fe04740fc4213842611645b1421396a6286a0efc8df08b223920cbc1df09ee13ec0c789f916a6136c0cb41df80360b0c2d881d585660b9c41840c383be25a203dc2130186006c16185b103aa01ec13682c1109a16440bb84db0d9909b65a980c28427030c52c807d96a612a433b851d00f907360138880834b009c45641878f7233c4014410184920b442b6850f093a1ce41bb86df0cb61b2c37c83df0349030e080826d030e0b0400d884501861b342c5810307e62ff417c846107222c0a061c101108a0afc0c3882d039a030c40880270fea0ae403d40c3858201ec01387f500360afc1688bff10ea1b7c0a280c30561061e13681870556084a0c3c101003609b415f80270fea09240e6807b105a204416781870d9a211415cc5050571061e2bb859109f6135c2c5849f12a205e408183f317fa02bc2e682f9028a0ea2080c10104d904ae16a82d3039d040600d8079004e0b2408084c9025604d45678bfd030e032c526801f03d909b64268aab05960b4416282110035073600d85ad039a0754208859104da0b2e4ba8b0884db006c208859104da0b1601388aa84db006c208859115560b4410841d5909a13dc5b741cd839a14040ea801b05920b1c3fa882d04da1b3457a88110573213456286df0dc2211432d86b709322e7c15c8a9916d50b0642a8459108509b60e6850103aa006c16482c70fea2134416859d0b5a2bd45868811059e09b41158545019a05e41a140cd965235fc53383a30ac615942ab82f902060332136caf515f220420e6c1d500360b2416387f5109a20b42d681cd0d9a2b8c590822b15d62044167861705c605e43348d7f14ce196c1d185630a7a0ae20e6c01b0592073457a8810839b006c164882d03aa0b3c2b881cd136a08ac59041d580360b2415f41cd85a6006c16482c70fea213421d8107164208ac17189b70d4a1754334866b08c205ec11186470cb60a346ef8d03014a0f7c02d849916d5006e00d850103aa1f3c0e6851505f907362ac81d50f9e13dc3ec85910dca006c28081cd04da1e1416987cd164208ac17186690cb6053c3d2426d83aa1f3c27b8adb0035075600d85050f99006e3ec85910ab20b043e4801b0f0a07343e68a5905fa1e9407ac57105aa2bb200dc2c10f921f3424c8559039a2b1436f86e10596196c17e80f5058a150c2ed87a504da091c5b58d2301e6006a07ac559039a2b1416582fd0ae20b043e487cd05a61b8c0ea80270bb60d0c4da8179045603d2165c6df0c8e0b043e48559039a2b9c2aa42c18ab207342b887d90b220b0452c82fd0f4a0b5416585a50dbe196c0a787cc85970b0428087cd0a0a35ac3e742c18f0a0b042cd80270afe0b2a160c559039a009c2ed87d90b2213c43e782c10f96142c1a181790996137c3dd42c189f615640e6808b09ae0bf40bc818184622c1a00dc559039a15d43ec83df0a9a0f941f382f90f9a0e4427586b90d7a34842df85110a1a15640e682470fb210ec16087850f4a0b3c57282b91a4e) (ReplayFast.packedGroup 6 0x5bc07c80fb0c5629dc194849b049e1854222816704fa0e52008c00d002e31c400885e90702009c64d85ef007f3074014c0dd00510046006801718e200fc60e8d7103de2ec40088c93006202640288135193a0ef4097813318d232440338043191e086c16c40438406088416f403f802e31c400cc01917610046006801718e2004401ecc1d0033036c01440118622047c6b8813114060de42f9819b0191003600b8c71162600446498041189e04cc0218bb11406036c60e804d00320c441bc866f0be615f41a78413093e00340578c8480332fd400b8c71025e31a409a8c9d192a010c1e683630082313c205830b192e00446498bb101b6307402680a90266324400c803d00a6024c589803f00e2041c09081510b8a14d41228201191901c606387ed016229b2021c01718e204d464e8041189e00640088c9317ea0a9c02181c500c6326c0138c8106ae0dec06e8405192a30745b080c90066041c681866514f2325a01fc5a1193d006664780111926009c00c81d1054e326c5cc8041189e037460e80c90022324c1538c9b06f6325420383bb0a622fd408385c7007d010600b813118e100fe0498dcf00e100661ab8b9880230da45fa8019176200d400b8c71007a004430685d90bc6116c54b401997ea0064020803f19023074256803500f6154c33a8a7701060cb203dc01718e2179454b810f00f500a60988c4e80332fd40498029038a32042568019193e14ac061868f0abe139200cc01718e2018c014803d17ea07146408085095a009c01a83cd162604d404785530cea29dc0d6832d060a00641838c97030a325405f83810e7e307417b838e811f024c2f2868f019a2a5a042c017025e31c2041c019017e0612014c02717ea005c6388c8f005201ee0978c68805314c4049801718e200a41e8803d877a04d464e40298d1a178c54b8107021e032460e4017802e2ec40148c4f01c2036464d8c1d010601bc01f829f192a324c64c830706b2009c04e815b18d202a401e8bf502160c9c22a835e807b00a462780d9183a005c5d8803f01c2326c0378c93053e32640418c9506b2009c0ad8c690776014c01e8029189e036460e80171762038464d806f19260a7c64c8083192a0c1c1ac809d077607146408a770cea1a3c24083ce807b019c64781cb0a622a8410b80a3191900a609b8017176200a460e80e7193604fc01e801d00c60e0464a8057071232641dd809d06ae008c0378c9318d230740528109193a11fc0808bf500f604f4648407b80ce10942e28c8f029e323201ec06f192631a460e80a50212019c0a2813f193a01ec1ab83890702326464a839f013a11fc02b810117ea00f404280d714a604f418e8c91084a17146478c8d038a080c6d28c81068e091468184ad154e18ea042c0d5003501ee09f8c9d183a01bc649803918d204240a2871f0bd2018c0138bf5024a00840478467192e320409f8c93095a01ec06b831d14d901ee01c8401083632541cf830706b618845f2832a80df0e1c0218d41038a2e62014c017176202ac0138d72802f051402c80e501d617c460e8c9b015601ec64e8029002e106c1f78137065e31a43088d6d06a6324c64b837d088e0bcc64c4017805201640a280eb193601ec0728c1d0be201bc00b80270191005e013813d020e02ac04a8c85002e035c2bd829a802f01644838c93192231a41cf8c9500a22c4c2008415083a01145fa8b83002d01be02c8145026e17c2014c059028a03ac64d807b193a039460e85f1015602542b3855b00522fd40168085052a095c1288c91190a324c062806f192a0e7c065813718d1032e04a810b01e6324464e8051019607b4646822101f901be0558b13026e31a40858467192e0c640b68c8103da01bc64640c581563214649802d00b20d5c483841b05c20d3409b8c97018a31a40838466810b00a45fa8059028a03ac64d807b01ca30742f880ab012a04f409b8d6507de31a42008c95073e042c04280cb98d232440228c93009a032c1348c8100de1b6c6464045860e19e419f40298aca156c02c814501d6326c03d80e5183a17c4055809500a22c4c022813d026e31a408e8d6507de2c741cf8c950802019c6488045020e005c0b98029060a04ac19f8d971b3a086c647814f8406079a00bcc95191a17141e980171b2e0cfc095c3630756241a08ec045015629d207ec469056a019c07e885103c104062f08a96819b116c1e740c3877e0d12051c2051bed02164838027190901ee09f85f08037073404281010146030c08e807b003629840ec85d50a1a1b9c06684fb045616b429f85011589047604281de819b02140e680cd0203009c46740cd804e16b427b80c3014601ec00d81d90baa08ac530865f08a202144648b0f1565006e04281cd00362c5c523811b0b2213dc2d68d34810b033406180a3010a01ec08082b7137229cc0a74101820213dc06680c3014601ec0958b17023a356c0bf8a4f14820d0a095c10109ee033406180a300f629840ec865d0a1a175469086e704562b9c4fc8d5b0f2a2b12080c0cd01860734042807b137e291c6df8a18819b030c0e6808500f613ec066818f137e291c602810102f2135c50e40cd8186006c03d80a3010a033455582b70256053c28686e71a5a118428940cd810a006c03d81ef014609dc16d84fb01862c340f58187162e356c19b8bfd08c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd422a86f2824b115c22e8746820b04ac0a786f108ba1cd2035c105024a05cc0828125029e01ac0b8818508b605d20c2c06700d21ccc15d874082eb019c034817505761cdc4b8870e82eb1c344b8801a82e301ac08287150e660d0400d406b820a049403580690cbe114433984f3057a06140ba845d02e21ca20c2cd8d0eba116c4b8875482eb1c74047871682e311743a4806700d213f426b81790d110496095806700d601a437786fb0dfa05c427c865f08a219cc27986f7057a135c6c681790d121baa082c12b00d601a4082845b0df604940b84105820a05d20b8c12b029e019c03486ef05761bc2082c06b00d213bc35e850d0256019c08282bb02e21bba082c12b020a053c39387370e2a1584387417180d601a427786bd0a1a118c095810500ce019415d801b0ac21c340a3817082eb04ac37d817388ba1d320b8c0bb022d04ae095801a82db08c41364167817e07c20a8c06500d20542095c5af025635dc035806500d201e453e8dd3151104ae0a780270255056e21b8856825716bc0b6812b0e1e1bfc386868302b61c72095c12b09d216bc0b3416d8b5e10cc09581670e2504ae033806902561c3c37f870d02b61c7400887170576197c228871a82b7019c03280690d3a18cc52482ba825701ac0328069017e04ac381872702b60044399869d0c661134277873082cf1cd43a287290e2a19742df867115d61c820adc06500d202fc0fe812b0e55054634e85b905d1053e00d85b70d0a10dc157814f02a20b0c0ab804d02b61c1437f80bf02561c0a0adc06b00d235dc11a8dd304f1054600d8151020a053c52c815588ba1ba2082c1051521054600d8685086e0abc0a88712829f1a1421b82af02aa1c4c0a781518de602ec0958728829f1a1421b82af02aa1c4c0f785b70586055c026815102ee1d340a7874882ab07bc3428437055e11740aa84b70dd606641618157009a05420aac45d03de019403480bf03fa02fc09586ef0d0a10dc15782c302ae01340a883b70e55054603481e90469053e03280690d2104ae35a8714824b1d842774123804e21e2023c24300360f642da81550d16011a090c2fb075d0476218801a821f04c409f848e80f72ce403d8568821701545cb405180a21e3c05f87728213136c26e81b6820305c410540fd804e229a07dc25317ad027e2d684f915ad0246331809f01222e1a07cc2470c02349a07bc0f707b62a4c5b984370392170206dc2a9014102c624f80b081ab034460540b396e60fc203dc0b300f5032e68486510ce1031e06180c5018e023c0db40c7818a2bc40c68809121a141429488dd049207640cb8abd16a60acc28e8174818b03144c980c714a62422063c9d30f7a006c06289930586257406580c708c20abc45081570da60ac42198653019b18e40b040cb85aa2572063cac9008227ac0628993018e0b341598228818f01044f580c51326055c16182af114234b436f82b112b90316061801b12ba242412582d113a613a40b08909004e04b445040c386da006a058c5770f0212d2057c2ab04b1028e16a8196813b10dc00d409989d2006a049c4370d09023e008801a810b12e425884a1031501ee14580d680872eac06c8b9c802301ec34983d909ea13a457180110086149a041c1b90f0101ee1ec84f500f616cc2a28ae314d6213c293407b80f613d42d985570b0e16242448afe80f70f642d98d89165a149a03ac135025e29b2038c4f7109501be2d9801a80af009c43b4051817a02ec434404d8bd204a2022cb730035010e24f84b10cde18ba020c475003500fe338875f14c100f616989b4805310ec1d0401983ee087429686b0802f16b44274013848e2dfc693401189ea16b44278d44801b005c6388013176200340988a02801b00445fa80131762003464c801718e204d40988c9d189e00641ab837d070632541cf8c930816011200cc01718e2003464c8489003205640098bb10262313c06d8c1d055e032200cc107002e31c40068c99091200445fa8013176200b40468b1300320484224802900730d5c1504029801a0f7464c4019802e31c4009803d1761004e0068c99002e31c40098389091213b41ee401380262a4c64d801718e2371c01f4013801a326400b8c71002630746e3837f004e03246b980ab003204d45fe4019802e31c409a8c9d083e163c2d68d05051214944854013802e31c40148c9a8023003464c801718e2004408f81190246307403a80131762342c64d80dd1aea313a008c0111762004e028800d19320eac649801718e204bc09a8133026231a464e8c91189e019c06d8c1d040e323c1d380970436325c18483c3138e0ee2008c00d1932005c63885e90712009c64d80c9007d0036008800d00262a4c2f44013802e31c40988c4f003200345898bb11406036c2458c1d1ae20c8406440118032004464a8057001a005c6388159025e04d409982dd18d2327464880670026369c29d81ef1302323a009c011192a005c63880190262313c09a8c9d081604bc6348067026632440ac83bb00ae00341e68bb106c6026406d8c1d1ae20bd41078c8f0a5e086c64f8d9d0a4a365c0094019801a005c638811f183a00640088c9500ae003400b8c71023e30740208c4f01ba326c0378c93060e046463480670bd20d5c05280390246041c6288133193a324420581a90cf619fc6b083fd0672) (ReplayFast.packedGroup 6 0x28e1b4803680fb1154601405b89ba00de013801b0b5e028c02d86850866058401b81990586055c0f2804d01b611ec0eb80d1120900de01b8d9b16a6016a034c56f05aa349202dc05b1286006c19a805b12aa01a405f805b003616bc02381f880b7029400d85af02120b44274816115d601f4062805b036e042c2b780690492262432986df0ece0c0c486410b80d224040f189d680b7006c27481610ade01a42d780a300b605fc0ef823f1012020c4194109803616bc575806904922af4477801b09d20584096898c818f11740a140a5806e265405282d112bd029601b899513aa01a405f80a50f7e257c0ed803712be084441c81d913e1029601b8af2810702fc023c24704c2191c023407d8aee006c2d7858909d2028c26b808312a101a600d8335113601a41f080c310ce15c4444887b0ce2194c2e9865b08861b9c6728ac509ce046a034c0c310ce006c2d780a3021621ec1258ad1113e07945a5405b8d4a1da455f404785a6296a01bc047006e009c0f44047808e00dc013887a808f00dc02380a300b6023c0db850b159a01a436f86e10dce009c32d85bf0a221fcc0f08d0903262b6408682c90ef1016e16a824b006e011c2b680c5021202640b080270fe614540688501050a31ec39c4037808e031c0898037011e03140fd849705aa091c2b6863915a2194c2e986470cb6110c3738ae50f4e186c1f3873902f6088c287805a806f031c08982d5048e09dc023856d097606dc2858acd00d21b7c37086470cb61adc2df8ae5051a186c6b48283050a00dc08880a502be068c00d807d0876300c02d8609093a24fc0ba830d088501f614b807d106d044e023881b018e1e7c0f78109031a031203ec2c901462b2c28e807d157a044a0f7c4a90a2a250c2808b7506820f12063c0c7036e298c02380c7036e29a42b68af5095214544778abd0a022ddc39c8a57028a1b7c3c680cd85920ac2023c1ef008e06dc06680c789b6031a0f8c2311a8507be01380cd03d3030c4334047819a009c57a8867008e092446e404795ea009c02381ef011e03141fa8867092e15b40f8825e819b03340f480c50212125c013827703de15b4023888915ce091c0f8c64b0c8a0e4c22783d707ee07ca066c1e9018a009c16981f1158a1b7c37086470b7e2b9c00d84e9019a21ea0f8c02703d2031426d81b70b5a0b4c2b680a30a0212fc29f822b05c619a433586470b7e2b9c1d241e98ada023c0db850b03d208c401e41e9811e06dc01381f10ba61b9c566887b011e06dc0f885d30dce2b340f4894283e307840f481f103f702640b041f1848e09dc55e876683d3091c04781b7014616c44b0855705ce12cc161817904be19142848acd0f3d07860138889021621ec0f080cc8147028c0db85950b3a13c2051c02703fa07a408d81e910ce028c0f4888916ca08c427f87f283d307a4051859903e207ec57588ee83f7028c0f884f7036e265c282849909fe2094123857115ce192c32284510a120e4c2758b2f07be11041c8846105de26420f8c5950b3a07c427881b683e313fc0fd883b03fa202412381f083fb166457541fb8b3205fc11881810d4a07e657588dc83eb05fc4ad41f39066006c0a1890102fe13a42fc80d102c1078e06881e283e32cd416981e30dbe1b9c32385111b99078e59a8c7b0d7d028e02381b716a6028c27d80c509b627c2051c1e3014607a627d80c48147294c25580a316a61e6a051c4ff03d214a45a981090496028c41c41e996a6011c27d80c50212257a0f1c047036d07860a8868483bf172c00d40878816021a0e9c99d12dd041642d810512a62fea0e6cc8517d1053e5ca8b8d0b422e4a09cc139135a009c45c827108ea0db449281cd0c8a191c2848669029e074209cc1df145e04e40e98a2a83bf27f45bc8685086e05842708047146104e601389fd056611743ea84550586055c11481391445074e2d8845b08a61f5451182c308e507463a88a9505a624f456283cb05c6026c10e81a8839b2d5c4fe40478566011a0a7c45513f9050e0618143134e07344d1814f09be26320e6c143134e053c4c681cd09c226820e6c0270116209c0e689a4829f053c0e7c01b14f6155c19941cd8286269c478888b048e251403b8196829f053c02289a2829f050c4d384db1341050e00d83410022268441380271116050c4d18af511e213a41238ae70ae6266c32280d10c9201dc14241438036005c2bb8027134a222c57a88f1048e2ba44c6801113420d042e583d9104e053c0e4817f0285072e0e080b0835b2674572410b85aa21ea032c065021506a60328b5e833701940f1418f80ca0a3a0c5c0650459061e032873a830b0194397417580ca0d2a0b9c0650a0d021e032808682e301946a3415588ca11a449041518866006a0a7c1c31a61050e355836f06d22eba095c1470fa104963bf845d1151045e20a8b38820b216c0f981f5190d02d6018864e80d715442d340698ae21e62033c0b504190196082806500d604ac0aa870480cb006c0a1812500ce01940348147017605440fe81170c1e34843d3814f15ea0044391414f86da1c920a1c027024a117438941258256049406186ec824b04ac01386eb029e1bc403586e900ca01a4092817102862b920b8c2310dfa05fc04786f6824b04ac03586e9004e1bac379806500d207ec31b8d2116ad01ae035812b024a)) (q (ReplayFast.packedGroup 6 0x2eea106c2470ae217aa0f0cb9103c231020bdcb9103de30f20abcc59199a038c6e38bba824f2f342238bce822f32fc5dd81f9198902861068cc88127045c0c9404d81260acc013812702ae0b0c0268a35045202840bd82ea833331d406f8c56824f1a14219809316a60acc0138127019204ee09d8c2b177a30b40f78a9b171504ee0f483531859049e57d812680cf0b540334127824e009c5a983c901260444149406b80d61d6a093c0b9194616dc0ab813b09220b0c0938199074e2a3a0ccc0b9194616dc0ab813b09220eb40cc413b8172055c161813b024d084e1098c7f03de2eb2109c0a503e62eaa021c1f3014a010a108cc01195607dc645420f98b2036463b420d999e111c63642078476029413f420597be1b82101c027112908062d7884e83ff0d5c19441fd86ae138a0fdc35709c900de1ac803683f30d7401b41f586d600da02ec05d006d07ce1b9803683df0d9c01b41e986b600da0f2c36f006d078e217803683c30dd401b41df885a00da0ebc33b006d0026180800883ab0be400441d188e200220dbc3f30011068e1f58008832f16440044087878e021a00cc03300310246115809081ff07c4168854b032d01b60bf826515be0c8c3258aa901fe01b415681fe818315d40604103820600220c9c30f001106365fe80088313085452e823f07b90606177800882f708f4114417585fe19320b6ccc1197a111c635412b9746111c5e240f585923282027c04f151613fc13a40af825626c405789ab15ea23cc4d7894700360d0457788290a0203d2095c01b0b5e04ac01b8027111a02bc4d58143095e05fc22a87ab1052058600485911aed04ae05789ab00362dcc26d8138815f009c44687ab011e26c44d7850509f62c340c68829128e07ac0ec8249032e09bc15580af090d01a65b9813880cf1e0c3d080bf0ee900f62ba828680231264146864b01fe05fc03340098186002400888f5004e223c123803d1352050c4c4865300d2252201ec011001213a401e40118036004416185b1056608a411e81d4822714e401b403d936611640a14009804e002401e88c1011e231c061886d0226022c3fc811b046236ec43f4113801204ac45a88a907c2044c01b842d018621b40688575007a230404788c711860cec207869f14bd04ae27480091152002445f41138132002401e88c10996002445a80c310da00f446088a9011e231c068842b003616bc0958a93086e1fe40e1810f16b500f60138009007a030c436403d804e00f400488c709b6230c00d8b7301f50106282811a807b006c2b88aef0b961404115803c80130104004411189be00da004c1750186006c0048529011e05ec50280bf008e13a45104009803616bc0ba80c302da2dcc01b8009022605ec27481608013006c2d7817500120b4c0c080bf16ae191c06a86690866011c171823102210606505823116ca28220b6c01b018600240c08a0b140e05b4489418182ea030c004818102f624ac2b6850b03e2238a0c0c5af017e05d45ab86450c8e035428486690866011c56281d10a1604420bac00902fe006c2d781930302068c2578037086e062459981748347282c26d8a068303064c2d7800902fe2dcc01b84af141606045758912832700240bf819316e600dc2578965180a28220c9c00902fe064c21b8037095e13745034193801205fc2d78189032612bc01b83db0d8e1b020c9caf51225062606a8ae682eb12ac1cd4113818624a2041c24705a61732004c01b00120db440784e9107a020c424400986da16bc00882c904ba0b7427f8d77098e0b9c2ae8a8700120b6c08983911a3606bc5a38add03822a720b0c35709f60cc434084df1255057e04d81a882270044164897b098e046a07dc4e1006d035616986450c8e14243348a9509460b92063c325006d00460088113018e035406180fa81ab0584008814701aa00dc00d8b73004e2aec169815e82c300440a3816102e905ee494808f125d05d606a8037003610dc01388c716fa0f6c4368ba9158d0586008801b0b5e2aec57580fb80221174489401181f6035401b801b0226009c3bf87ad0eda05843ef801116fa2d443ed879303ea1f420b0c0d5006e006c5b987dd0ada044c3d6850b046200f43c9812d8af629ea07dc0d5006e006c5b988d3025603ec3ef87db09b61f7207dc0270226006c06a803711a62dcc2d780fb111e230c463814710ea0b4c575886c825710dc2d784fd03261b5a07dc113003616bc575825515762f5206ac0d501f61f7409587db011e137c3ef412b81aa03ec26e87dc81f703ec092c01b0b5e0a8a06ac45d004e032409280bb01f6006c0898143028e13a44fb842d18623054155813101aa244a07dc01b086603ec0958125025a05840a380c3008e1e4a0b0c11304a904ae089812b135103ee00d843301f6044c013801b08660324092812d02c210a415581750bfe03b40688bd482eb04b4323818882c30d5c608807302c22e2c153806314de0e720b0c35700b21cb472a86dc824b009c092415f90ea230a089ca53022504b605d80bf0f89044e0898685003610cc07d4113822604b43e28913048e1e9c322864900d22592096c11317aa2d5c12386450c9201a43d14113804e1dea088ca21011e289a086c6450c8e142433489ed0b49042e2df852d1a6d042604d817081b70dec5de40c58a9e2622052c361006d) (ReplayFast.packedGroup 6 0x13405e4147809a080a0a1c04d125904de0268194826b01344664073809a01ca091c04d0245047e0268148800b01340024117809a14da07ec04d032103ae026894c81d3013462440e7809a206200ac04d002901de026807681c701343c540e1809a270a06fc04d11f902be02680ae81b701340a140d3809a1dda067c04d138902ee0268158816b013444a40b3809a2262058c04d112502ae02689ca815301343d940a1809a270204bc04d11f50216026880681030134432407b809a23e2034c04d11fd019602687f080bb0134417403b809a236a019c04d129d003e05b85c0800f13a403440038132006c00c800f0382307c001843716e631040038c3d098204e42038403181204fc6214007801e000c5b98019038e306c6b680db187e30ec25683090076001c30f83fd03fd001e007800316e600640e08c1f038e306c003821f188a150429240038032070460f81c7183605740038c27043217a400180331b3e0e5c25d8353187900ce01981f70c3e2bf41cc8641030603ec6d4400f9722003c05981e0800f00640e480070b5e13a402e81e10546170202ec019000e13a40e48b91001f10dc0bd81e51caa30ea003c019037a307c0e18c1b02ba072404085d71ac6001c02e8c09001e30d4099812080bb02845c88131083602146204007803206f460f81c3183602042eb8d6300ba05740e48b9105562a8c04b80d7027e04f40118c43186a019411280a9078607742c1800700f630fc25d831e812f30240268019037a307c0e18c1b02ba02042eb8d63001e372461a4081810201760268019037a307c0e18c1b03922e441558095182604c40ac8133025e302409a8107186a3034621827b0356187c02e80e31ac23104601843502a9020600c81bd183e070c60d815d03922e44017805f016a07840bd84391876106c200831118120484099812f069e30d460684bb044a3562003c08f0102309c2558b91016230f40bd800703fa12ec25e80aa800f025c00c86ad0896358c2ef805f000e00bc1cb8c1b0372307a058cb91011e00640408c27012e160c05881e505c230ec61f8bbd0f02022c26681b919d2311460d8c230a5a0822058c08f0102309c2558b9106f230ec32a85dd084e07f40fd84bb0a5a02aa054cc4102620212050c17b086a0e32040c0190102127c27d8a6a810312ac00c80a101522e440de81c3183e306c017815d0a42311425f808103f902ae2908c448153072400c40a1803207245c8817b03ca33d461d4093838e072a046c1bd038602c2043c0bb0f1d021607580e9182501662d786d8807301343ab8bf6806b16bc09f8131092100b61558137027e024a015c04d05b500a604284b50b3218d200cc019177600ac014802d05c2088a016c03518ee00ac01c80190522055c0168485025e0284004402d805200ac01c8019052210e40ab4029803200e41488027006a31dc3a5802d023e2b3c097802b02ae2eec1118b37082e104c2cc819300520eca01cc3c1006b00ac0138019177603ac0728b15199a30bc0b5811308362b3c1a6402b809a009c00c8bbb169e2a4c015803502b204c462c829101c6047c6668379159e0d542bb8a650b1100d60138019177631dc0728b1500b230bc09b8aeb015603242cd8b1880572a4c015802d809a009c00c8bbb02b2032463b80e5185d00ae00c838b004e2eec0158c5902d6225c617402b820e00645dd80cf01be0a4463b811f1802023401680388033021c00c802b041e371c617402b8056054401a80879526006a01ac02b08720a746b7402b804e006463b8ccd01c2039c62c8c2f015635ca00cc01915ea04c409a8133199e0a640d980a8803300642d7874b1526018c54d8021197e07a4662884f06a100660268159026204d40998c59199e32cc00c811f0bd230bc5a780dd199a0e04662840b04dd006609a8ccf026231646008019005600d40198063197e322c5a7838706f606ec6668d05198a003420284c1027100660268c01026632cc0ac8107010e00340dd81bf191632ac108801904361ac40d38cd0810f04cc09a8ccf010e17dc68280a98a4a1602043c13118b204cc659827b044a04bc63680a9026a333c1538cbf01a6322c0e2871f12b20e040438cc481a709ec0cd81ab060a0c1c3118cc502de0e041a6840101a5016602c802701d6039458a8ccd185e05ac0558d6507de10d408b40f18ffe05a446840bb8036013401380c3028603c45b9815b034602ec43483b5115d03c606180fd01e202ee02680c30286051c55d80bb1686237a078c04d004e15bc0a1886905a603440a381df00d624f4236866b0cce16ec2df8bdf0a1203c4142828103ae2b1402e824d044e05ca0c0ce5505c20d34010831b00c608d40c041a3809a050c12088b281fb006c22b85af03462bac026814312222aec07e41a5834a023c01388b2834710cc2bc85af0346074421042419576247211ec56d0ade04e2040c6ad0896358c2ef81dd0102017a11dc217177a08a20cec023033a273a11ac2e1025e049a116c1e503d22f2a095c1f3014602945e14127845a04ac11a81e5024e2e9211accdf088e31ba095c1f3014604aa116c22d03e6028c5e4422d979e07946704229976e088e10b8222817b01dc0c88819017a0902111c1f3198906660f78198809b013400d41f587c215bc1c9416d82da07d41f6422188d204e210bc1ef014a))) (q (q (ReplayFast.packedGroup 6 0x237c14686450a120c0c48d40018002036c009864516ad004e2b8800101b6091c32486990026006c27480af03ea03443b3803d07c2262420682d702c6103c2ff846d098a03b4077809502e5004e00080db08560122000cd270c8a191c324866900021afc169881e8003000469386450c92006c27487e3003611d469386470cd219142848a010e86004c2b88a95158a0b4c1198a9f009611ac21e822702c605ca000cd270c9a117c3228649048e115422c800107fe15241f08d690097349c32386690c8a14240098a95158a0b4c1e5822705c6057c1724001803613a469386450a12136412383f70096008421b804d002615c4562819f072a1404000849509a204e2026c64d0ba2191434c80d10aea103c0fc80ee8097006c2d780d51a4d010e013825a8047008c00a81208047084c02182fa801f01bc1ed84370046003a00cc50100321a1c00080c30a16012a00cc0010186142c00c804b8a1e250200cc08f01860004287805b1275000601380010a1e046a005c277003616bc45e80d105a610ac087802b18c9000625f8001048e146400582d31a3a004c10686530b7e191c3358ae505c6045400c400b8002016c0008497048e15b400582830ca61b2c06d83e10091002e0008497048e142c2b6813501b62d4405783e10d96194c01e40018016000428780e080930264057400b8002142c287800a800312ec024804b048e1914690864900023472025c08f16ae0d22000c56d0a32145c00080550986068402586bf05a619ac37082e505c62a54117824708f2036469386450726102421e81a880970b4c12386530ba616fc32386cb0dce19ac5728d27014e2a5417282e302fa08bc0c5818f08460f941f4847908dd012600082470a1e012c68e80491309012e16982470096197432d8d210b7e19a420c404b8ada146428b800100aa130c02582d30a1e00dc54a898508c20b4c1238ddf133a03cc33486cb1a220f7c0c9404b848e097c04185f916922c1c322822f14920e4c204814d035211141f18ddf12d1012632985bf0c8e196c33581ac8003143c28585010002002c067851500b9002e04780aa8003091c28585190ada0b4c02480530002002c03f8d690bf216fc0c1866b0aa6283417140498a160b4c12385170a32012425f8d1c809316fc33582e502120b8a01bc2470dbe1b8437386470b7e144420c400581d60012016c093000900a60468004804b00b40024023951a0012010c5830009007e0e48004802f0e2c00b40038006005605281f3171d00260928021017604cc039857714f6007c0048a8b054e10cc242818102a200d401185cb099e005402484a6802b009c00a804f1abd008e0028577024a008405d801f14f601cc2198485030206f426984d50a46158c25280750c39005600282ab004e172c29181011b0e03240f38023002a000c0f9814e804703243b58763187230dc6128003079614ac10e809102e100260028577024a008405d8a7b00e610cc242818102a2009c06482ab0012005c0e081c9038e04cc269852303da027c0268023014607a466c402399ae029466a402182a6006a004c12f0bd2002400b401f893e0ccc00281250b0a006c219801d89f60cc43404019892e006404d801d02fe0b4c1238571003e01546b480f904e6194c28586cb046e190c23c83f9087a0dc200fc09b048e05c452f86df0dc2191c2df8be6803b0f2c56286df0dc2191c2df8d2701b21afa00cc2d3048e2a543ad898b0dbe191c32c401782560522002c005053a006a002c157003a001408e80d70262359409f84370032005c013801f004208840c683c9023e3042010c01f000a04f409f8019002e03a465b401f8032055c00e8005023a035c0128023002e06d41aa85271215007600c8017011e00140138d310af235bc06b819d047e17b200cc00502ae007c20d811d086600741ee801880130b8433781270011007e0aa800501ae00940118131027a359400e85890aee06d42928355121603a45d98c2901ca31ca00ec15902ae001404e8d6e8033085c1144005800a006a006c079028203d40c4400584021d2c0ab843706a600640068027000a0324044813310a500360ab8027000a00741e48019086e008400684c1003e315a010c5e9004e338c0dd81bf020a082c3b1401f996204cc06c8c74803b009c0ab800501921d2c21b813a8033009c0ab800501921d2c21b813b002b019c028400582ae0054002816b0912120c21b874b04022ef40138a3b039a0e8c056818d03320fb2002c2010e96055c21b8015000a16bc01380190b12155c00e870714762cfc02589ce803b16bc6bb401982ae122400c8485002a1d2c21b801d0232044c170816d001100760ab8489002a1d2c21b8a0f022500560ab84371536055c21b874b0b5e00ac00f81c500c6213c00e802106a200a400a8019006e04dc05e8cba802b055c21b806300421d2c2d7884f06a2165c6e381bf005612246bb8015121603a438c401f8056055c21b85e9004e05bc244829f0252018c38f82c9003e1c6407381eb020905be00c802b02ae10dc2f4874b14ba0ec4031871f05c2007c0f5810501ce00de6578037196105ae0ab874b086e16bc427823a82d316bc5f9415d88c216bc24741598e96006a0abcd15003505562d7801a82a315dc0d84149845a2f1c0f78cdc81d711f41338314817b01dc06380ea809b) (ReplayFast.packedGroup 6 0x1a9411585cb00010066003800d048e00645a48b070686020c57b85f915ca0f2c10e809b00a619140c28649087e146c68e4019800e05fc0bc800d05a6000c0158019002a08e410a4019800a001c3848013817e059c22a8012802f0554012401582aa35da001c0030001004e023804a8007006c00983d9000a13a42e58353003e0f24064800280270024176801b07b213a42e58627003e032400e80118e220182006c011001a001c06d801308ba02a2009c499022e030c06d8013048e1174071400d820e0054004800c8027036c130809900250036000801101b6001c061800d017e005c04280df00da006a006c1550682368c006401781b6091c5ab864509b2192404c80af07c21d9c2ba83950932050a00ac0db000a001c01980c30492025c0748571017e2d5c6bc80f903b619140b286490c3e0a146b0807c8023000400d80db000a02842bb801105da001c05f80090866189c057846107c22894061807a802702bc0fa8644802310a469740058022016c0008023000201bc05b8005000e005400c8012802b001c00b800480230014000806f000e005405b80110026006400b4013802602ba00cc0bf0ae6091c1f080d1131217fc329869b01de03b43b3803d081e025419e81870b92017c017803102ea098a008c01300210056005801503c6006c0ef84e913f500560028007002a005e00980da802b001c00280150026012200ac573048e0f8406881d713120c4a002c019000a0004061800b122e01bc22c80291261001600380c30016006448b80bf00f6000403784bb00361154274819712461a0c1ec85cb06a6075c010802b003e31e400b8cd9000a0052011c42900de1a0c00d4019800201bc02d80b709ee03dc00d40138032267a003c01b006e032400984e901860004016800715de0f642e580710a0200d400f82e10046000c0a28b7500a100de27480c30002023c037802d07b21a0c2e58021003e00e401581af04b6054c012402d8036056c0004029886e1a0a012c017040e1244002801d827e008a003c0c30102006c003806509d202bc08d848d0245004e1a080008017023c00040078002036c22a800708ba034a003c1970821000601380c3000e000405f80db0016004c48e801d0fc60264500401d8002001c05f80db006e2b1469683cb048e1d3c32985bf0c8e196c335825f05ca0b8c0a5821d03a605c2009c00b000e000405f80db0036004c0a280d9003a00dc562810b0d7d007627480db010e24442b788df12360c0c28280ff0dbe033440540138002001c05f80db0016006c27482e50cd6199c2df85090026246c4ff86be8027036c1818b350ade2442005c007000202fc03b4007800e030c01c40078002002c009801d028a026400d8a7b0ad6001c00880250a020c5a012c0dd04ee04c41fd8009115e00640158c668023036c21580ae800f002c13b802b0026006c21b801d00160264098814518ca034400888bd10ea001a00ec01b0ea6004e005802901a2006c274801d002616bc13b800100d6057423084690042065c01284910056010c6258c6301ca07a45cd836518c100a600d84e9003a004c00080b9117a229c088802908aa0092014c139015e03ec45b802d011600a417882310fed00760f181df114d004e005801b09d200240098145003a00640a381390196220a00ec009028a04445ba81468027235c45e801903ae034410287388017006c274800b01861fbc43b808110d608c402089b48017002c0618868801700042d7805501860142000c0010016030c013801b0b5e004c434845d08aa05843b94013803613a401380c30002046c01c886b002622cc45383030dc216fc5e9887c8027006c2748027018600040058039004e030c2d7845508ba065c01280131aee1df2009c455032e03442d78d7700560324603400b8016000401388870002002c01388030186015c00980991179004e059803f0235002e01380130016000401d80b10ffa08c400d8a7b003a15ec13688708077136c00d801d94f610dc5b9857b016a21cc1ea80588027002c01380c3000203ec05888710ffa2dec08d4011804e030c04080d1015d002e01381cf0002002c0618011003613a42d7811b0a0a21ac255803b003a004a01dc7ef03e2218a009cb7b022203c2008c01b0002002c2d784e90222007405a400b803613a42558001002210dc0968027034a015c00580b2802313a40008027116622f4059888703c60f8416880c310ee00ac068845516e2117412580c1004a11843c38495180e06342fa40018186004c00d800100d213a4057856f01b610ac1f0804d08aa065c008859d00760a34322864d1aa2117c24a83ff064612c403d84db018e2dcc04b4011810a16bc0bb80df00f6004401d404d81b6117402e80e28027006c033804f0026000403180c30eca11740268788804b16bc012810e80c7030c0278063009a000404c804f0026115447088eb0ade141403988e70b1606dc0c6810303aa11841c885a30a3e031436f407389b603ec5b988e880c7019c02780990002030c406856f100a0b4403140678b5e004c02a80990002019c06188e10ee21e42033c04f00260004061856f08ba1e2407e8063821a0a32027c0130002030c0278b8500bb16bc02ac45502c1013e40b88ed05a2076c0ec89408027026400080c3002501363e38a3680272474488856f00ee)) (q (ReplayFast.packedGroup 2 0x5145bb898b11d1001601380048007009c005801b0006000417680090aee13a41ec85cb0c4e007c00880168007000c0028a15001a001c0618919133e14041a48515108605fc2fc801b01a213a409c40038186001c006800500061d640098938800700340018007000a006422a801b032e005440988e902fe) (ReplayFast.packedGroup 1 0x4e0004005800c8003000c02280050006006c21b800116a20f6c5be823d02d203dc00784930a02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28218 : (runProg 6 (evenMask 217) (s28218,get4 s28218 0) p28218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h116 h117 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s28218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5204 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1103,(R Z5758 u106 106),Z1103,Z1103⟩,⟨Z2189,(R Z6996 u28 28),Z2189,Z2189⟩,Z3434⟩,⟨⟨(R u7 Z305 7),(R Z5333 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1362 u28 28),(R Z6064 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2469 46),(R Z7491 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3649⟩,⟨⟨(R u79 Z629 79),(R Z5444 u106 106),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1657,(R Z6364 u28 28),Z1657,Z1657⟩,Z2825,(R Z4197 u93 93)⟩,⟨⟨Z884,(R (R Z5568 u93 93) u117 117),Z884,Z884⟩,⟨Z1853,Z6700,Z1853,Z1853⟩,(R u121 Z3060 121),Z4945⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5228 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z5790,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z7107,Z2238,Z2238⟩,Z3501⟩,⟨⟨Z387,Z5357,Z387,Z387⟩,⟨Z1392,Z6144,Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z7633 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3747⟩,⟨⟨Z690,Z5474,Z690,Z690⟩,⟨Z1706,Z6448,Z1706,Z1706⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z4331 u106 106)⟩,⟨⟨Z932,(R Z5611 u106 106),Z932,Z932⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6769 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,(R u63 Z3231 63),(R (R Z4969 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5271 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1223,Z5840,Z1223,Z1223⟩,⟨(R u46 Z2300 46),Z7163,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3547⟩,⟨⟨Z472,Z5391,Z472,Z472⟩,⟨(R u126 Z1541 126),Z6220,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2623 52),(R Z7745 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3824⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5503 u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1788,Z6520,Z1788,Z1788⟩,(R Z2927 u116 116),Z4459⟩,⟨⟨(R u84 Z1004 84),Z5638,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1990 7),(R Z6847 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322,Z4999⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5307 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5996,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z7257,Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u12 Z553 12),(R Z5422 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6296,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u52 Z2678 52),Z7809,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),(R (R Z5528 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1824 52),Z6604,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2960 121),Z4699⟩,⟨⟨Z1047,Z5675,Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5210,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1116,(R (R Z5764 u106 106) u117 117),Z1116,Z1116⟩,⟨Z2202,Z7048,Z2202,Z2202⟩,Z3445⟩,⟨⟨(R u7 Z316 7),Z5340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),Z6080,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2498,Z7513,Z2498,Z2498⟩,Z3666⟩,⟨⟨Z653,Z5448,Z653,Z653⟩,⟨(R u1 Z1666 1),Z6380,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2829,Z4233⟩,⟨⟨(R u84 Z892 84),(R Z5578 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1862,Z6737,Z1862,Z1862⟩,(R u124 (R (R Z3119 u116 116) u122 122) 124),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5238,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),Z5796,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z7128 u28 28),Z2242,Z2242⟩,Z3517⟩,⟨⟨(R u1 Z398 1),(R Z5374 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1427 124),Z6172,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2556 u117 117),Z7659,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3780⟩,⟨⟨(R Z702 u110 110),Z5482,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1735 u38 38),Z6464,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2878,(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R Z941 u20 20),Z5617,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1957 102),(R Z6783 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5277,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1242 57),Z5854,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z7192 u28 28),Z2336,Z2336⟩,Z3566⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5397,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u126 Z1546 126),Z6240,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2651,(R Z7754 u28 28),Z2651,Z2651⟩,Z3833⟩,⟨⟨(R u12 Z771 12),(R Z5513 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1794,(R Z6544 u28 28),Z1794,Z1794⟩,(R u57 Z2940 57),(R Z4567 u106 106)⟩,⟨⟨(R u84 Z1013 84),Z5644,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1996 7),Z6860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326,(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5317 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1322,Z6012,Z1322,Z1322⟩,⟨(R u63 Z2413 63),(R Z7322 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3615⟩,⟨⟨(R u12 Z561 12),(R Z5426 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6312 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2735,Z4055⟩,⟨⟨(R u65 Z840 65),(R (R Z5545 u93 93) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1830 52),Z6632,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R u121 Z2964 121) u122 122),(R Z4927 u106 106)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5684,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2100 57),Z6896,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3378,(R Z5043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5215,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1126,(R (R Z5770 u106 106) u117 117),Z1126,Z1126⟩,⟨Z2215,(R Z7072 u28 28),Z2215,Z2215⟩,Z3458⟩,⟨⟨(R u7 Z337 7),Z5345,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z6104,Z1375,Z1375⟩,⟨(R Z2504 u110 110),(R Z7588 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3696⟩,⟨⟨(R u46 Z659 46),(R Z5464 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1689 65),Z6408,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2837,Z4267⟩,⟨⟨(R u84 Z902 84),Z5590,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,(R u126 (R u121 Z3156 121) 126),Z4957⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5243 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5808,Z1197,Z1197⟩,⟨Z2273,(R Z7133 u28 28),Z2273,Z2273⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R (R Z5378 u106 106) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6188,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7734 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3799⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5488,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u102 Z1744 102),Z6484,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u52 Z2897 52),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u84 Z947 84),Z5622,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6808 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u126 (R u124 Z3303 124) 126),Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5288 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z5964,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2346 u110 110),Z7244,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3572⟩,⟨⟨(R u12 Z503 12),Z5403,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u63 Z1557 63),(R Z6256 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2661 u116 116),(R Z7762 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3854⟩,⟨⟨(R u79 Z787 79),(R (R Z5517 u93 93) u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u67 67),(R Z6568 u28 28),(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 Z2947 57),Z4601⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5665 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2053 u38 38),Z6884,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3337,Z5021⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5321,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1338 u122 122),Z6032,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2428,(R Z7413 u28 28),Z2428,Z2428⟩,Z3620⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5433 u106 106),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1640,Z6328,Z1640,Z1640⟩,(R (R Z2744 u54 54) u61 61),Z4071⟩,⟨⟨(R u65 Z849 65),(R Z5551 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1835 52),Z6656,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u63 (R u57 Z3031 57) 63),Z4934⟩,⟨⟨Z1077,(R Z5698 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6949 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5222 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z5776 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2222,Z7084,Z2222,Z2222⟩,Z3489⟩,⟨⟨(R u7 Z341 7),Z5349,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1388,Z6124,Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z7592 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨Z680,(R Z5468 u106 106),Z680,Z680⟩,⟨(R u65 Z1698 65),Z6424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u63 Z2843 63),Z4295⟩,⟨⟨(R u84 Z906 84),Z5595,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1894 u38 38),(R Z6754 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3201 126),Z4961⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5253,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1206,Z5820,Z1206,Z1206⟩,⟨(R (R Z2290 u76 76) u106 106),Z7144,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3531⟩,⟨⟨Z440,Z5385,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z6204,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7740 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3805⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5494,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,Z6504,Z1765,Z1765⟩,Z2920,Z4451⟩,⟨⟨(R u84 Z998 84),Z5632,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3318,Z4994⟩⟩,⟨⟨⟨Z141,Z5295,Z141,Z141⟩,⟨(R u121 Z1277 121),Z5980,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7252 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3589⟩,⟨⟨(R u12 Z547 12),(R Z5412 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1574 u15 15),Z6272,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2665,Z7777,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5524 u93 93),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1819,Z6584,Z1819,Z1819⟩,(R u121 Z2956 121),Z4673⟩,⟨⟨Z1032,(R Z5669 u106 106),Z1032,Z1032⟩,⟨(R u102 Z2070 102),Z6888,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3352,Z5029⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5327 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,Z6048,Z1355,Z1355⟩,⟨(R u46 Z2458 46),(R Z7449 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3642⟩,⟨⟨(R Z620 u15 15),Z5437,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1653,Z6348,Z1653,Z1653⟩,(R u126 Z2813 126),Z4103⟩,⟨⟨Z864,(R Z5561 u93 93),Z864,Z864⟩,⟨Z1846,Z6676,Z1846,Z1846⟩,(R u124 (R u121 Z3047 121) 124),Z4940⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5754 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2143 46),Z6973,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3425,Z5200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5205,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R Z5761 u106 106),Z1105,Z1105⟩,⟨Z2194,Z7042,Z2194,Z2194⟩,Z3437⟩,⟨⟨(R u7 Z306 7),(R Z5335 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),Z6068,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2485,(R Z7502 u28 28),Z2485,Z2485⟩,Z3651⟩,⟨⟨Z632,Z5445,Z632,Z632⟩,⟨Z1658,Z6368,Z1658,Z1658⟩,Z2826,(R Z4199 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z5569 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1855,Z6708,Z1855,Z1855⟩,(R u124 Z3107 124),Z4947⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5231 u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z5791,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z7113,Z2239,Z2239⟩,Z3503⟩,⟨⟨(R u1 Z389 1),(R Z5359 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z6152,Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z7634,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨Z692,Z5475,Z692,Z692⟩,⟨Z1712,Z6452,Z1712,Z1712⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4347⟩,⟨⟨Z935,(R Z5612 u106 106),Z935,Z935⟩,⟨(R u102 Z1951 102),Z6771,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5272 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1226 84),(R Z5843 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2304 46),Z7164,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3550⟩,⟨⟨Z483,Z5392,Z483,Z483⟩,⟨(R u126 Z1542 126),Z6224,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,(R Z7747 u28 28),Z2626,Z2626⟩,Z3826⟩,⟨⟨(R u79 Z754 79),(R Z5509 u93 93),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,Z6524,Z1789,Z1789⟩,(R Z2929 u116 116),(R Z4553 u106 106)⟩,⟨⟨(R u84 Z1007 84),(R Z5639 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323,(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5313 u93 93),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6000,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z7258,Z2402,Z2402⟩,Z3609⟩,⟨⟨(R u12 Z555 12),(R Z5423 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6300,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R u52 (R Z2690 u20 20) 52) u60 60),Z3884⟩,⟨⟨(R u1 Z825 1),(R Z5529 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z6608,Z1825,Z1825⟩,(R u121 Z2961 121),Z4921⟩,⟨⟨Z1049,(R Z5676 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3373,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5212 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1123,(R Z5765 u106 106),Z1123,Z1123⟩,⟨Z2207,Z7049,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5342 u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1370,Z6084,Z1370,Z1370⟩,⟨Z2499,(R Z7526 u28 28),Z2499,Z2499⟩,Z3689⟩,⟨⟨Z654,Z5449,Z654,Z654⟩,⟨(R u1 Z1672 1),Z6392,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u63 Z2830 63),Z4235⟩,⟨⟨(R u84 Z894 84),(R (R Z5581 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u116 116),(R Z6738 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u124 (R Z3120 u122 122) 124),Z4953⟩⟩,⟨⟨⟨Z35,Z5239,Z35,Z35⟩,⟨Z1182,Z5797,Z1182,Z1182⟩,⟨(R u12 Z2246 12),(R Z7129 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3519⟩,⟨⟨(R u65 Z415 65),(R Z5375 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 (R u84 Z1429 84) 124),Z6176,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2560,(R Z7692 u28 28),Z2560,Z2560⟩,Z3783⟩,⟨⟨(R Z703 u110 110),Z5483,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1736,Z6468,Z1736,Z1736⟩,(R u52 Z2884 52),(R Z4399 u93 93)⟩,⟨⟨(R Z942 u20 20),Z5619,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1963 102),Z6786,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u63 (R Z3237 u61 61) 63),Z4982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5278,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z5863 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u110 110),Z7193,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3568⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5398,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1547 u93 93),Z6244,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2656,(R Z7758 u28 28),Z2656,Z2656⟩,Z3835⟩,⟨⟨(R u12 Z775 12),(R Z5514 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1799,(R Z6548 u28 28),Z1799,Z1799⟩,(R u57 Z2941 57),(R Z4571 u106 106)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5647 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328,(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5318,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1331,Z6016,Z1331,Z1331⟩,⟨(R u63 Z2415 63),(R Z7354 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3616⟩,⟨⟨(R u12 Z564 12),(R (R Z5427 u93 93) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1634,Z6316,Z1634,Z1634⟩,(R (R Z2740 u54 54) u61 61),Z4059⟩,⟨⟨(R u65 Z843 65),(R (R Z5546 u93 93) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6636,Z1831,Z1831⟩,Z3018,Z4928⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5687,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u121 Z2121 121),Z6897,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3380,(R Z5047 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5217,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1127,(R Z5771 u106 106),Z1127,Z1127⟩,⟨Z2217,Z7077,Z2217,Z2217⟩,Z3469⟩,⟨⟨(R u7 Z338 7),Z5346,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,Z6108,Z1377,Z1377⟩,⟨(R Z2506 u110 110),(R Z7589 u28 28),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3712⟩,⟨⟨Z663,(R Z5465 u106 106),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z6412 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 Z2839 63),(R Z4275 u106 106)⟩,⟨⟨(R u84 Z903 84),Z5592,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1885,Z6745,Z1885,Z1885⟩,(R u126 Z3195 126),Z4958⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5248 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,Z5817,Z1202,Z1202⟩,⟨(R u124 Z2274 124),Z7138,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3527⟩,⟨⟨(R u65 Z427 65),(R Z5379 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 (R u84 Z1438 84) 124),Z6192,(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7736 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3800⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5489,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u102 Z1750 102),Z6492,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R Z2902 u54 54) u64 64),(R Z4411 u93 93)⟩,⟨⟨(R u84 Z952 84),Z5625,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6839 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u126 Z3304 126),(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),Z5968,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7248 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3574⟩,⟨⟨(R Z519 u15 15),(R Z5404 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u63 Z1560 63),Z6260,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2662 u116 116),(R Z7767 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩,⟨⟨(R u79 Z788 79),(R Z5518 u93 93),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6572,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4631⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5666 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2055,Z6885,Z2055,Z2055⟩,Z3339,Z5022⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5322,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1339 u122 122),Z6036,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z7444 u28 28),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3633⟩,⟨⟨Z599,Z5434,Z599,Z599⟩,⟨Z1641,Z6332,Z1641,Z1641⟩,(R Z2745 u61 61),(R Z4083 u106 106)⟩,⟨⟨(R u65 Z854 65),(R Z5552 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1837 52),Z6660,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z3033 57),Z4937⟩,⟨⟨Z1079,Z5699,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6950,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5223 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R (R Z5779 u106 106) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2224,Z7090,Z2224,Z2224⟩,Z3491⟩,⟨⟨(R u7 Z342 7),(R Z5353 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1389,Z6128,Z1389,Z1389⟩,⟨(R u57 Z2516 57),(R Z7593 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3718⟩,⟨⟨Z681,(R (R Z5469 u106 106) u117 117),Z681,Z681⟩,⟨(R u65 Z1700 65),Z6428,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2848,(R Z4299 u117 117)⟩,⟨⟨Z908,(R Z5608 u106 106),Z908,Z908⟩,⟨(R Z1895 u38 38),Z6755,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u126 Z3203 126),Z4963⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5254 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1207 u20 20),Z5829,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,Z7147,Z2295,Z2295⟩,Z3534⟩,⟨⟨(R u12 Z452 12),(R Z5386 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6208,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,(R Z7741 u28 28),Z2613,Z2613⟩,Z3806⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5495 u117 117),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1773,Z6508,Z1773,Z1773⟩,Z2924,(R Z4453 u117 117)⟩,⟨⟨(R u84 Z999 84),Z5633,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319,Z4995⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5299 u117 117),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1282 u93 93),Z5984,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7253 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3591⟩,⟨⟨(R u12 Z548 12),(R Z5418 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6276,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2667 52),Z7795,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3880⟩,⟨⟨Z811,(R Z5525 u93 93),Z811,Z811⟩,⟨(R u52 Z1821 52),Z6588,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2957 121),Z4675⟩,⟨⟨Z1038,Z5672,Z1038,Z1038⟩,⟨Z2073,Z6889,Z2073,Z2073⟩,Z3353,Z5030⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5328 u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1358,Z6052,Z1358,Z1358⟩,⟨Z2459,(R Z7450 u28 28),Z2459,Z2459⟩,Z3644⟩,⟨⟨(R Z621 u15 15),Z5438,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1654,Z6352,Z1654,Z1654⟩,(R u126 (R u102 Z2815 102) 126),(R Z4107 u117 117)⟩,⟨⟨Z873,(R (R Z5562 u93 93) u117 117),Z873,Z873⟩,⟨Z1848,Z6680,Z1848,Z1848⟩,(R u124 (R u121 Z3048 121) 124),(R Z4942 u106 106)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5755 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2149 46),(R Z6982 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3427,Z5201⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5208 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z5762 u106 106),Z1108,Z1108⟩,⟨Z2196,(R Z7043 u28 28),Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u7 Z309 7),(R (R Z5336 u93 93) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1364 u28 28),Z6072,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2487,Z7503,Z2487,Z2487⟩,Z3661⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5446,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1659,Z6372,Z1659,Z1659⟩,(R u63 Z2827 63),(R Z4215 u106 106)⟩,⟨⟨(R Z888 u20 20),(R (R Z5573 u93 93) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1857,Z6713,Z1857,Z1857⟩,(R u124 Z3116 124),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5235,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5792 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,Z7119,Z2240,Z2240⟩,Z3505⟩,⟨⟨(R u1 Z392 1),Z5360,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1422 84),Z6160,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z7651 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R Z700 u110 110),Z5476,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1726,(R Z6456 u28 28),Z1726,Z1726⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4359⟩,⟨⟨(R Z938 u20 20),(R (R Z5613 u106 106) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1953 102),Z6774,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5273 u106 106) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5844,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2308,Z7166,Z2308,Z2308⟩,Z3563⟩,⟨⟨(R Z487 u76 76),(R Z5393 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1544 126),Z6232,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2629,(R Z7749 u28 28),Z2629,Z2629⟩,Z3829⟩,⟨⟨Z758,(R (R Z5511 u93 93) u106 106),Z758,Z758⟩,⟨Z1790,Z6532,Z1790,Z1790⟩,(R Z2930 u116 116),(R Z4555 u106 106)⟩,⟨⟨(R u84 Z1008 84),Z5640,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),Z6857,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3324,(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5314,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6004,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),Z7261,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3613⟩,⟨⟨(R u12 Z557 12),(R Z5424 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6304,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R u52 (R Z2692 u20 20) 52) u60 60),Z3885⟩,⟨⟨(R u1 Z827 1),(R (R Z5543 u93 93) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z6620,Z1827,Z1827⟩,(R u121 Z2962 121),Z4922⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5677,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2097 57),Z6894,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3375,(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5213,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1124,(R Z5768 u106 106),Z1124,Z1124⟩,⟨Z2212,Z7063,Z2212,Z2212⟩,Z3447⟩,⟨⟨(R u7 Z335 7),Z5343,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z6092,Z1372,Z1372⟩,⟨(R Z2501 u110 110),(R Z7568 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3690⟩,⟨⟨(R u46 Z656 46),(R Z5450 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1677 1),Z6400,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u63 Z2833 63),(R Z4259 u93 93)⟩,⟨⟨Z897,(R Z5588 u106 106),Z897,Z897⟩,⟨(R Z1869 u116 116),Z6739,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u124 (R (R Z3121 u116 116) u122 122) 124),Z4954⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,Z5799,Z1184,Z1184⟩,⟨(R u12 Z2251 12),(R Z7130 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3521⟩,⟨⟨(R u65 Z418 65),(R Z5376 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1431 84),Z6180,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u52 Z2576 52),(R Z7696 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3793⟩,⟨⟨(R Z704 u110 110),(R Z5484 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1738 u38 38),Z6472,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u52 Z2885 52),(R Z4403 u93 93)⟩,⟨⟨Z943,Z5620,Z943,Z943⟩,⟨(R u102 Z1966 102),Z6788,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u126 (R u124 Z3301 124) 126),Z4983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5285,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1250 57),Z5956,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2344 u110 110),Z7197,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3569⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5399 u117 117),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1553,Z6248,Z1553,Z1553⟩,⟨Z2658,(R Z7759 u28 28),Z2658,Z2658⟩,Z3837⟩,⟨⟨(R u12 Z777 12),(R Z5515 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6552 u28 28),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u57 Z2945 57),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5663 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2030,Z6869,Z2030,Z2030⟩,Z3333,(R (R Z5017 u106 106) u117 117)⟩⟩,⟨⟨⟨Z247,Z5319,Z247,Z247⟩,⟨(R Z1336 u122 122),Z6020,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u63 Z2418 63),(R Z7357 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3617⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5428 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1637,Z6320,Z1637,Z1637⟩,(R (R Z2741 u54 54) u61 61),Z4063⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1832 52),Z6644,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u63 (R u57 Z3029 57) 63),Z4929⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5690,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2123 121),Z6898,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5218 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1128,(R Z5774 u106 106),Z1128,Z1128⟩,⟨Z2219,Z7078,Z2219,Z2219⟩,Z3486⟩,⟨⟨(R u7 Z339 7),Z5347,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z6112,Z1379,Z1379⟩,⟨Z2507,(R Z7590 u28 28),Z2507,Z2507⟩,Z3713⟩,⟨⟨(R u46 Z665 46),(R Z5466 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1694 65),Z6416,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u63 Z2840 63),Z4287⟩,⟨⟨(R u84 Z904 84),Z5593,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1888,Z6747,Z1888,Z1888⟩,(R u126 Z3197 126),Z4959⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5249,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1203 u20 20),Z5818,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u124 Z2276 124),Z7140,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3528⟩,⟨⟨(R u65 Z428 65),Z5382,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z6196 u28 28),Z1461,Z1461⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7737 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3801⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5490 u117 117),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u102 Z1757 102),(R Z6496 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2913,(R Z4431 u106 106)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5628 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6840 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u126 Z3305 126),(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5293,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),Z5972,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7249 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3575⟩,⟨⟨(R u79 Z538 79),(R Z5408 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u63 Z1566 63),Z6264,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2663 u116 116),Z7769,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u79 Z794 79),(R (R Z5522 u93 93) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6576,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u121 Z2954 121),Z4651⟩,⟨⟨Z1023,(R Z5667 u106 106),Z1023,Z1023⟩,⟨(R u102 Z2067 102),Z6886,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3341,Z5024⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5323 u117 117),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1340 u122 122),Z6040,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2454,(R Z7446 u28 28),Z2454,Z2454⟩,Z3635⟩,⟨⟨Z605,Z5435,Z605,Z605⟩,⟨Z1646,Z6336,Z1646,Z1646⟩,(R u126 Z2809 126),Z4091⟩,⟨⟨(R u65 Z856 65),(R Z5559 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1838 52),Z6664,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u57 Z3034 57),(R Z4938 u93 93)⟩,⟨⟨Z1082,(R Z5702 u117 117),Z1082,Z1082⟩,⟨(R Z2131 u106 106),(R Z6961 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3388,(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5225 u93 93) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z5780 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2225,(R Z7097 u28 28),Z2225,Z2225⟩,Z3498⟩,⟨⟨(R u7 Z343 7),Z5354,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1390,Z6136,Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R Z7594 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨Z683,(R Z5470 u106 106),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6432,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4303⟩,⟨⟨Z915,(R Z5609 u106 106),Z915,Z915⟩,⟨Z1897,Z6757,Z1897,Z1897⟩,(R u126 Z3208 126),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5269 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1219 84),(R Z5832 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2296 46),Z7153,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3545⟩,⟨⟨(R u12 Z453 12),Z5387,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6212,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2619 52),(R Z7742 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3809⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5499 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1782,Z6512,Z1782,Z1782⟩,(R Z2925 u116 116),(R Z4455 u117 117)⟩,⟨⟨(R u84 Z1001 84),(R Z5634 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1986 7),(R Z6844 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3320,Z4996⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5303 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1288,Z5988,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7254 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3593⟩,⟨⟨(R u12 Z550 12),(R Z5419 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1606,Z6284,Z1606,Z1606⟩,⟨(R u52 Z2669 52),Z7798,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R Z5526 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z6592,Z1822,Z1822⟩,(R u121 Z2958 121),Z4683⟩,⟨⟨Z1044,Z5673,Z1044,Z1044⟩,⟨(R (R Z2081 u72 72) u103 103),Z6890,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3357,Z5031⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5330 u93 93) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1360,Z6056,Z1360,Z1360⟩,⟨Z2461,(R Z7452 u28 28),Z2461,Z2461⟩,Z3645⟩,⟨⟨(R Z623 u15 15),(R Z5439 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1655,Z6356,Z1655,Z1655⟩,(R u126 Z2816 126),Z4111⟩,⟨⟨Z881,(R Z5566 u93 93),Z881,Z881⟩,⟨Z1849,Z6688,Z1849,Z1849⟩,(R u121 Z3058 121),Z4943⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5756 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z6983,Z2151,Z2151⟩,Z3428,Z5202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5209,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5763 u106 106),Z1114,Z1114⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u7 Z313 7),(R Z5337 u93 93),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1365 u28 28),Z6076,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2497,(R Z7512 u28 28),Z2497,Z2497⟩,Z3663⟩,⟨⟨Z652,Z5447,Z652,Z652⟩,⟨(R u1 Z1663 1),Z6376,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2828,Z4221⟩,⟨⟨(R u84 Z891 84),(R (R Z5577 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1859,Z6726,Z1859,Z1859⟩,(R u124 (R (R Z3118 u116 116) u122 122) 124),Z4949⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5237 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z5793,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z7123,Z2241,Z2241⟩,Z3506⟩,⟨⟨(R u1 Z396 1),(R Z5373 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1425 84),Z6168,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2548 121),Z7652,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R Z701 u110 110),Z5481,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1734 u38 38),Z6460,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4371 u93 93)⟩,⟨⟨(R Z940 u20 20),(R Z5614 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1954 102),Z6782,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5274 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1239 57),(R Z5847 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z7191,Z2310,Z2310⟩,Z3564⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5394,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1545 126),Z6236,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2632,(R Z7753 u28 28),Z2632,Z2632⟩,Z3830⟩,⟨⟨(R u12 Z770 12),(R Z5512 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1791,(R Z6536 u28 28),Z1791,Z1791⟩,(R u57 Z2939 57),(R Z4559 u106 106)⟩,⟨⟨(R u84 Z1010 84),(R Z5643 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6858,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3325,(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5315,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R u63 Z2407 63),Z7264,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3614⟩,⟨⟨(R u12 Z559 12),(R Z5425 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6308,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2732,Z3886⟩,⟨⟨Z833,(R (R Z5544 u93 93) u106 106),Z833,Z833⟩,⟨(R u52 Z1828 52),Z6628,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2963 121),Z4925⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5683 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2099 57),Z6895,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3376,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5214,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1125,(R Z5769 u106 106),Z1125,Z1125⟩,⟨Z2213,Z7071,Z2213,Z2213⟩,Z3454⟩,⟨⟨(R u7 Z336 7),Z5344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1373,Z6100,Z1373,Z1373⟩,⟨(R Z2503 u110 110),(R Z7578 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3691⟩,⟨⟨Z657,Z5451,Z657,Z657⟩,⟨(R u1 Z1678 1),Z6404,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u63 Z2836 63),Z4263⟩,⟨⟨(R u84 Z901 84),Z5589,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1870 u116 116),Z6741,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u124 (R (R Z3123 u116 116) u122 122) 124),(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5241,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z5802,Z1196,Z1196⟩,⟨(R u12 Z2257 12),(R Z7132 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3522⟩,⟨⟨(R u65 Z421 65),(R Z5377 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1433 124),Z6184,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7733 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3795⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5485,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u102 Z1739 102),Z6476,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2888,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u84 Z945 84),(R Z5621 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6801,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u126 (R u124 Z3302 124) 126),Z4984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5286,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1253 57),Z5960,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2345 u110 110),(R Z7217 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3570⟩,⟨⟨Z493,Z5400,Z493,Z493⟩,⟨Z1554,Z6252,Z1554,Z1554⟩,⟨(R Z2660 u116 116),(R Z7760 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3841⟩,⟨⟨(R Z782 u15 15),(R Z5516 u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6560 u28 28),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u57 Z2946 57),(R Z4577 u106 106)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5664 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2052 u38 38),Z6875,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3335,(R Z5018 u106 106)⟩⟩,⟨⟨⟨Z268,Z5320,Z268,Z268⟩,⟨(R Z1337 u122 122),Z6028,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2423 u15 15),Z7372,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3619⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5431,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1638,Z6324,Z1638,Z1638⟩,(R (R Z2743 u54 54) u61 61),(R Z4067 u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5548 u93 93) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1834 52),Z6652,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u63 (R u57 Z3030 57) 63),Z4930⟩,⟨⟨Z1076,Z5695,Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6900,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5219,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),(R (R Z5775 u106 106) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,Z7083,Z2220,Z2220⟩,Z3488⟩,⟨⟨(R u7 Z340 7),(R Z5348 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z6116,Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z7591 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3715⟩,⟨⟨(R Z673 u30 30),(R Z5467 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),Z6420,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2842 63),Z4291⟩,⟨⟨(R u84 Z905 84),(R Z5594 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1893 u38 38),Z6753,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3199 126),Z4960⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5250,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1205 u20 20),(R Z5819 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u124 Z2285 124),Z7142,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3530⟩,⟨⟨Z436,Z5384,Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),Z6200,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z7738 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3803⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5491,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1762 u106 106),Z6500,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2914,Z4443⟩,⟨⟨(R u84 Z997 84),Z5629,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6841 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R u126 Z3306 126),Z4993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5294 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),Z5976,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7250 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3579⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5409,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u63 Z1571 63),Z6268,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2664 u116 116),Z7771,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨Z800,(R Z5523 u93 93),Z800,Z800⟩,⟨Z1818,Z6580,Z1818,Z1818⟩,(R u121 Z2955 121),Z4655⟩,⟨⟨Z1025,(R (R Z5668 u106 106) u117 117),Z1025,Z1025⟩,⟨(R u102 Z2068 102),Z6887,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3351,Z5026⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5324,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1341,Z6044,Z1341,Z1341⟩,⟨(R u46 Z2456 46),(R Z7448 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3641⟩,⟨⟨Z609,Z5436,Z609,Z609⟩,⟨Z1649,Z6340,Z1649,Z1649⟩,(R u126 (R u102 Z2812 102) 126),Z4099⟩,⟨⟨Z859,(R Z5560 u93 93),Z859,Z859⟩,⟨Z1845,Z6672,Z1845,Z1845⟩,(R u124 (R u121 Z3046 121) 124),Z4939⟩,⟨⟨Z1088,(R Z5753 u106 106),Z1088,Z1088⟩,⟨(R u46 Z2141 46),(R Z6972 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3390,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5227 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R (R Z5783 u106 106) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,Z7102,Z2237,Z2237⟩,Z3500⟩,⟨⟨(R u7 Z344 7),Z5355,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1391,Z6140,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3722⟩,⟨⟨Z689,Z5473,Z689,Z689⟩,⟨(R u65 Z1704 65),Z6440,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4319⟩,⟨⟨Z917,(R Z5610 u106 106),Z917,Z917⟩,⟨(R u102 Z1902 102),Z6759,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5270 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1221 84),(R Z5839 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2297 46),Z7158,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3546⟩,⟨⟨(R u12 Z456 12),Z5390,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 Z1539 126),Z6216,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2620 52),(R Z7743 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3823⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5500,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1787,Z6516,Z1787,Z1787⟩,(R Z2926 u116 116),Z4457⟩,⟨⟨(R u84 Z1002 84),Z5635,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),(R Z6845 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321,Z4997⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5304,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5992 u28 28),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z7256 u28 28),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,Z3594⟩,⟨⟨(R u12 Z551 12),(R (R Z5421 u93 93) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1614,Z6292,Z1614,Z1614⟩,⟨(R u52 Z2672 52),Z7803,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),(R Z5527 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6600,Z1823,Z1823⟩,(R u121 Z2959 121),(R Z4695 u117 117)⟩,⟨⟨Z1046,Z5674,Z1046,Z1046⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,Z3359,Z5033⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5332 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1361,Z6060,Z1361,Z1361⟩,⟨Z2463,Z7469,Z2463,Z2463⟩,Z3647⟩,⟨⟨(R Z625 u15 15),Z5440,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1656,Z6360,Z1656,Z1656⟩,(R u126 (R u102 Z2818 102) 126),Z4191⟩,⟨⟨Z882,(R Z5567 u93 93),Z882,Z882⟩,⟨Z1851,Z6692,Z1851,Z1851⟩,(R u121 Z3059 121),Z4944⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5757 u106 106) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),Z6987,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3433,Z5203⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28218 ok28218)
