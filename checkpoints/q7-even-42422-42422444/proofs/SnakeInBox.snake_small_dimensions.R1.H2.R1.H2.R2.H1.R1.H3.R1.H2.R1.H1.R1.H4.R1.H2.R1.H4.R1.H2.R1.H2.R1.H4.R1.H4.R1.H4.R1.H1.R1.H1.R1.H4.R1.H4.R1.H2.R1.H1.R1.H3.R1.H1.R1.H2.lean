import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12825 : Store4 := (node (node (node (node (node (lf 286725) (lf 1098995421161226388) (lf 100064014286859) (lf 8855464078357723643962)) (node (lf 12215050386) (lf 16175177901) (lf 102261695397912) (lf 1080989262411497568)) (node (lf 11544125602) (lf 1720444884563640382) (lf 8486340038001930223660) (lf 134701583564842)) (node (lf 483381) (lf 3490145) (lf 131948912312372) (lf 483381))) (node (node (lf 11074183301) (lf 193520556769360) (lf 126450683002891) (lf 1080976068271931468)) (node (lf 10335977612) (lf 17181843692) (lf 1117009263874179096) (lf 9150666050922397696102)) (node (lf 129753983254668) (lf 3293449) (lf 1116987273641803820) (lf 16442572870)) (node (lf 55531042086981) (lf 3457393) (lf 131949851967540) (lf 55531042086981))) (node (node (lf 614411) (lf 1603338648727339076) (lf 1117024657037197319) (lf 8855464092651374805076)) (node (lf 55528894341157) (lf 1728691) (lf 1080989262411497496) (lf 134699302060040)) (node (lf 3959873587) (lf 3211569) (lf 1026922976333217844) (lf 972878684514615316)) (node (lf 1468229558381068294) (lf 3359103) (lf 100062672453686) (lf 1468229558381068294))) (node (node (lf 10134659219) (lf 135255434215590) (lf 6442876952) (lf 136347495694422)) (node (lf 127005875298467) (lf 16712130791) (lf 1026915279751774252) (lf 1103500665894404116)) (node (lf 105015642841255) (lf 3391821) (lf 1026937269984591924) (lf 118753162035248)) (node (lf 5839151171) (lf 1035922479140667403) (lf 918836587021303866) (lf 5839151171)))) (node (node (node (lf 1335443) (lf 66526426882133) (lf 1116994970222805003) (lf 9150620990736868098106)) (node (lf 48929945346069) (lf 62129856929895) (lf 954875276826345496) (lf 131948912394336)) (node (lf 26941055131685) (lf 2105585) (lf 837764097147093036) (lf 134703328297008)) (node (lf 69823216705591) (lf 3424613) (lf 125351439925300) (lf 69823216705591))) (node (node (lf 73735) (lf 6913040483) (lf 136347495694347) (lf 1026937269984608340)) (node (lf 2617548835) (lf 974947) (lf 7114244120) (lf 1117024657439916144)) (node (lf 7449485359) (lf 3293455) (lf 837769590141796404) (lf 134704670818392)) (node (lf 14295802051) (lf 3506547) (lf 918834385984782390) (lf 14295802051))) (node (node (lf 112711552835717) (lf 1099008066820260036) (lf 819749693805658136) (lf 8855473099850629562452)) (node (lf 125905692565667) (lf 2007253) (lf 1117019159478976536) (lf 1103475376589717516)) (node (lf 12550824099) (lf 3391797) (lf 1116994970222805044) (lf 90166933192740)) (node (lf 1679437) (lf 3473791) (lf 1026920777712959542) (lf 1679437))) (node (node (lf 10403111059) (lf 62129454243941) (lf 131948911951896) (lf 1080989262411497558)) (node (lf 12416508041) (lf 1693419988264484952) (lf 1116987273641361452) (lf 134700509560858)) (node (lf 9076653869361651925158) (lf 3375445) (lf 1117009263874179124) (lf 12348883014)) (node (lf 14295916691) (lf 94566456066059) (lf 9150539925943575281722) (lf 14295916691)))) (node (node (node (lf 1409359877) (lf 66526426882073) (lf 1026932871938015243) (lf 1080966173606936634)) (node (lf 10330573011789929414664) (lf 1974385) (lf 1117004865827602456) (lf 8855473108646722584676)) (node (lf 24741897609229) (lf 3449251) (lf 1035922479141011500) (lf 16442572848)) (node (lf 2105535) (lf 3342697) (lf 126450951569460) (lf 2105535))) (node (node (lf 1122313) (lf 15504023779) (lf 1080989262411497483) (lf 1026937269984690260)) (node (lf 11476967587) (lf 1666396739890462770) (lf 125351037239320) (lf 1103475376321282056)) (node (lf 7449600047) (lf 3490073) (lf 1026920777309929524) (lf 972878683709308936)) (node (lf 14295867589) (lf 3424633) (lf 8412670160794827784246) (lf 14295867589))) (node (node (lf 9961448981879765155846) (lf 1099008066820014244) (lf 1035922479140667416) (lf 1117009263874359380)) (node (lf 125905692565637) (lf 8121147479) (lf 131949851967512) (lf 1103464382010146836)) (node (lf 1387137825643986964) (lf 3522871) (lf 112156629106740) (lf 101166210678822)) (node (lf 1495237412451287052) (lf 126450682494987) (lf 9150620988537844842550) (lf 1495237412451287052))) (node (node (lf 1220629) (lf 1621357445551800420) (lf 1026920777309929496) (lf 1080990361923141718)) (node (lf 11141415048) (lf 1153058410315284696) (lf 819749696624312364) (lf 134702523777060)) (node (lf 1515703) (lf 3359063) (lf 126450683002932) (lf 12348932176)) (node (lf 1531272257522516036) (lf 6442876939) (lf 1080966172667199546) (lf 1531272257522516036)))) (node (node (node (lf 9463472261) (lf 66526963769369) (lf 1117004865827602443) (lf 112156629188684)) (node (lf 12550627475) (lf 62129454063665) (lf 1026937269984591896) (lf 9150666049822886068324)) (node (lf 130303739125901) (lf 3383707) (lf 9150611975841031946284) (lf 16443179118)) (node (lf 5570601027) (lf 3457387) (lf 131948912394292) (lf 5570601027))) (node (node (lf 1122437) (lf 15504007331) (lf 1117019159478976523) (lf 1117009263874277460)) (node (lf 15235113123) (lf 2023635) (lf 136347495694360) (lf 1103489669972656136)) (node (lf 1369155862660497424) (lf 3195179) (lf 918836583665713204) (lf 76972793659404)) (node (lf 15369543813) (lf 3539321) (lf 1035927976699150390) (lf 15369543813))) (node (node (lf 3288473609) (lf 57731273252903) (lf 102258474123288) (lf 125351037239382)) (node (lf 10847144907794593103878) (lf 8523800631) (lf 918828887084269612) (lf 134702523645972)) (node (lf 11437512784544503578646) (lf 3195205) (lf 1117004865827602484) (lf 12348686384)) (node (lf 62128917192781) (lf 954857684640038923) (lf 1080963974583681078) (lf 62128917192781))) (node (node (lf 14295408773) (lf 1630363545428901930) (lf 102260353220632) (lf 1117024657037197398)) (node (lf 58827831877675) (lf 2105581) (lf 7822257251347178405932) (lf 134701315047462)) (node (lf 4228341803) (lf 3375457) (lf 8456421428) (lf 118754638495824)) (node (lf 119311307530389) (lf 131948911951883) (lf 1080966172667281466) (lf 119311307530389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12618104419557713788950) (lf 1026922976333217803) (lf 9150611983537613340730)) (node (lf 1237138) (lf 15906676941) (lf 1080966172666970136) (lf 1117018059967332448)) (node (lf 12483657899) (lf 210015244697662) (lf 837764095804915756) (lf 134701583761450)) (node (lf 483373) (lf 3514795) (lf 136347495694388) (lf 483373))) (node (node (lf 13221666949) (lf 23623114840) (lf 131948912230411) (lf 9150611993433217990732)) (node (lf 2080595991) (lf 1974508) (lf 6443155480) (lf 1117019159881777254)) (node (lf 3288719403) (lf 3195149) (lf 94566456573996) (lf 134704670638160)) (node (lf 11953868503918561476612) (lf 3482023) (lf 136347898544180) (lf 11953868503918561476612))) (node (node (lf 9887652990688889487364) (lf 1603338648727339044) (lf 1117024657037197323) (lf 9150611997831264501844)) (node (lf 55528894275589) (lf 1108019663920054450) (lf 1117018059967332376) (lf 1103464381473275916)) (node (lf 12550856883) (lf 3244337) (lf 1035930175722176564) (lf 972878684648833046)) (node (lf 14564237449) (lf 3383707) (lf 1080963973644025910) (lf 14564237449))) (node (node (lf 10403094675) (lf 15503999142) (lf 125351036878872) (lf 8456503382)) (node (lf 126456052375714) (lf 16712130743) (lf 1035922479140732972) (lf 134700107415572)) (node (lf 105015642742935) (lf 3457357) (lf 1035944469373550644) (lf 118754638495792)) (node (lf 5839151123) (lf 94565113888779) (lf 954865382027067450) (lf 5839151123)))) (node (node (node (lf 1597587) (lf 48934106603545) (lf 102263037575179) (lf 1080966172667363386)) (node (lf 48929945346057) (lf 69826572574827) (lf 112155958018072) (lf 136347495776352)) (node (lf 3288703019) (lf 3162371) (lf 954857684774584364) (lf 16442327088)) (node (lf 12819325111) (lf 3457381) (lf 1080989262411497524) (lf 12819325111))) (node (node (lf 188423) (lf 7181475939) (lf 8456503307) (lf 1035944469373567060)) (node (lf 2885984291) (lf 974931) (lf 131948912230424) (lf 1103464381204840456)) (node (lf 3154468903) (lf 3195157) (lf 918834384642424884) (lf 16442572904)) (node (lf 15369543875) (lf 3252619) (lf 8412634131997808754742) (lf 15369543875))) (node (node (lf 13758734477) (lf 1099008066820260004) (lf 837764092583575576) (lf 9150621005030519259220)) (node (lf 11611185285) (lf 2023543) (lf 131948912394264) (lf 134699570036748)) (node (lf 12550824083) (lf 3522869) (lf 102263037575220) (lf 101166210220070)) (node (lf 44535388921925) (lf 3506559) (lf 8855464076158700388406) (lf 44535388921925))) (node (node (lf 14161207443) (lf 66527500755045) (lf 136347495333912) (lf 1117018059967332438)) (node (lf 12416491657) (lf 206716307161192) (lf 94566456131628) (lf 134700509773850)) (node (lf 9076653869361651925142) (lf 3391829) (lf 116556688949300) (lf 12348932166)) (node (lf 1728707) (lf 112155286732811) (lf 102261024538682) (lf 1728707)))) (node (node (node (lf 2483101701) (lf 66526963769429) (lf 1035940071326973963) (lf 1116994970625966138)) (node (lf 12550627475) (lf 62129856913489) (lf 112158642372632) (lf 9150621013826612281444)) (node (lf 3288703013) (lf 3482023) (lf 94565114232876) (lf 16443179088)) (node (lf 17181425848) (lf 3359083) (lf 1080990361923141684) (lf 17181425848))) (node (node (lf 9739988966106397196292) (lf 15369789635) (lf 125352782102539) (lf 1035944469373648980)) (node (lf 12013838499) (lf 2023669) (lf 126450683084824) (lf 134699301601288)) (node (lf 1369121227842879504) (lf 3211559) (lf 100062672109620) (lf 101164197412872)) (node (lf 15369609413) (lf 3449251) (lf 8855392018564662329398) (lf 15369609413))) (node (node (lf 1140957193) (lf 1892455) (lf 1080958476085461016) (lf 116556689129556)) (node (lf 1026915284114751620) (lf 8121147447) (lf 136347898544152) (lf 1103472078591655956)) (node (lf 1499191) (lf 3350935) (lf 1035940071326974004) (lf 101166210727974)) (node (lf 15839371460) (lf 131948911722507) (lf 1035927978309894198) (lf 15839371460))) (node (node (lf 46732801155093) (lf 1621361844068098150) (lf 1080963973643681816) (lf 1117019159478976598)) (node (lf 12349390984) (lf 1153058410315284664) (lf 819749697295401004) (lf 134701180911652)) (node (lf 16711622839) (lf 3424599) (lf 7114244148) (lf 118759604682840)) (node (lf 1531272257522515988) (lf 125351036878859) (lf 1116994970223034426) (lf 1531272257522515988)))) (node (node (node (lf 10000343173) (lf 16711885013) (lf 112158642372615) (lf 1035940071327055948)) (node (lf 1269909) (lf 1657386792662138960) (lf 1035944469373550616) (lf 1080989263351119972)) (node (lf 95119165653132) (lf 3178761) (lf 8855473077860397006892) (lf 134703328591940)) (node (lf 5033746499) (lf 3506539) (lf 136347495776308) (lf 5033746499))) (node (node (lf 106507) (lf 1035953273856082082) (lf 126452293746699) (lf 116556689047636)) (node (lf 8338730055520019054755) (lf 2023603) (lf 8456503320) (lf 134699301781512)) (node (lf 1369155862660481040) (lf 3375405) (lf 954865381221548084) (lf 972878683977744396)) (node (lf 125908377247941) (lf 3187075) (lf 1116992771199778870) (lf 125908377247941))) (node (node (lf 5435957257) (lf 61029808136231) (lf 112155286732824) (lf 126450683084886)) (node (lf 12282290339) (lf 7986798679) (lf 954857684640104492) (lf 1103486372243030036)) (node (lf 11437512780695877238806) (lf 3227975) (lf 112158642372660) (lf 118759604551728)) (node (lf 1513271052884082704) (lf 94563771711499) (lf 1116992771602710582) (lf 1513271052884082704))) (node (node (lf 116558232961156) (lf 1630361895557480490) (lf 102261024309272) (lf 131949851967574)) (node (lf 90067113590792198824411146) (lf 2007277) (lf 837764094462738476) (lf 134701315325990)) (node (lf 104466155454634) (lf 3408225) (lf 125351037239348) (lf 104466155454634)) (node (lf 119311307415701) (lf 136347495333899) (lf 1116994970223116346) (lf 119311307415701))))) (node (node (node (node (lf 1204357) (lf 1777753) (lf 102261695397899) (lf 1026922978078392378)) (node (lf 1491095) (lf 15906676909) (lf 1116994970222805016) (lf 125352782102624)) (node (lf 12483649698) (lf 17249018097) (lf 8855274919476792344620) (lf 16443179056)) (node (lf 434221) (lf 3375461) (lf 8456503348) (lf 434221))) (node (node (lf 13221798021) (lf 23623114832) (lf 126450683084811) (lf 112158642618444)) (node (lf 4228112411) (lf 2097393) (lf 125351037157400) (lf 1117024657037197418)) (node (lf 3288719399) (lf 3162383) (lf 9150666019036560490540) (lf 16442523728)) (node (lf 11953940565910645915652) (lf 3359091) (lf 837769592691966006) (lf 11953940565910645915652))) (node (node (lf 9887797105876965343236) (lf 1603336999258325028) (lf 136347898544139) (lf 1026937271729553492)) (node (lf 11611185315) (lf 2040053) (lf 125352782102552) (lf 1103472078054785036)) (node (lf 12282388643) (lf 3309873) (lf 102261695397940) (lf 972878684917268506)) (node (lf 1769668) (lf 3408255) (lf 100064014630966) (lf 1769668))) (node (node (lf 12013707411) (lf 135255434215590) (lf 126450682724376) (lf 1035953265466703958)) (node (lf 12416508069) (lf 16577781943) (lf 94565113954348) (lf 134700241125398)) (node (lf 135802505322663) (lf 3490125) (lf 116555346772020) (lf 972881985465417790)) (node (lf 1745107) (lf 1080958476085461003) (lf 8412670162993851039802) (lf 1745107)))) (node (node (node (lf 106663500726404) (lf 66526963769431) (lf 954875276826345483) (lf 1116994970223198266)) (node (lf 48929945329673) (lf 69826572574823) (lf 112156629106712) (lf 8456585312)) (node (lf 26941055131661) (lf 3195139) (lf 954857685445673004) (lf 134704670638128)) (node (lf 12819316918) (lf 3506533) (lf 1117018059967332404) (lf 12819316918))) (node (node (lf 319495) (lf 7181492323) (lf 1035953265466703883) (lf 1080980466318360660)) (node (lf 2886000675) (lf 811091) (lf 136347495612440) (lf 1103472077786349576)) (node (lf 4228243495) (lf 3162391) (lf 954863182198259764) (lf 828743704423596040)) (node (lf 125907840311491) (lf 3375481) (lf 918834387998048310) (lf 125907840311491))) (node (node (lf 112161729912964) (lf 1099004218327990436) (lf 954857684640038936) (lf 1035944470984310868)) (node (lf 15369347237) (lf 8523817079) (lf 136347495776280) (lf 134702523580428)) (node (lf 837769598262853778) (lf 3359031) (lf 954875276826345524) (lf 101166210400294)) (node (lf 44535388872717) (lf 94560952975371) (lf 1026920779055136822) (lf 44535388872717))) (node (node (lf 14161240211) (lf 66528037642343) (lf 8456142872) (lf 125352782102614)) (node (lf 101166211170440) (lf 206716307161176) (lf 6863008545114027376684) (lf 1103475378200330276)) (node (lf 9076626847213796245654) (lf 3424597) (lf 6443155508) (lf 118759604551760)) (node (lf 1728659) (lf 116553870114827) (lf 1026922976333447226) (lf 1728659)))) (node (node (node (lf 4630585349) (lf 53332287332377) (lf 112157300195339) (lf 954875277631717452)) (node (lf 1269907) (lf 62129856913457) (lf 116554004594712) (lf 1035953267077333092)) (node (lf 26941055082509) (lf 3514795) (lf 1080958476085805100) (lf 134704671424600)) (node (lf 1597507) (lf 3391851) (lf 1117019159478976564) (lf 1597507))) (node (node (lf 1188959098322862084) (lf 15369789603) (lf 126450951569419) (lf 116555346870356)) (node (lf 15235063971) (lf 2007267) (lf 7114326040) (lf 134702523547656)) (node (lf 11216124826914795126800) (lf 3227943) (lf 1080963973643681844) (lf 738667311682322444)) (node (lf 15369674949) (lf 3473785) (lf 100062001283126) (lf 15369674949))) (node (node (lf 3288473613) (lf 61029942616135) (lf 1116987273641295896) (lf 9150666041026793046100)) (node (lf 1368103) (lf 8523800679) (lf 819749693805723692) (lf 1103473178103300116)) (node (lf 30239992635415) (lf 3547567) (lf 112157300195380) (lf 93465468076074)) (node (lf 15839371404) (lf 94561490010123) (lf 1116992771199942710) (lf 15839371404))) (node (node (lf 10182981044251920580612) (lf 1630363545429098570) (lf 918836583665713176) (lf 126452293746774)) (node (lf 12349374600) (lf 1153058410180837560) (lf 819749698637578284) (lf 134701181108260)) (node (lf 16711622839) (lf 3490135) (lf 131948912230452) (lf 118759604731992)) (node (lf 1531270608053633044) (lf 126450682724363) (lf 1026922976333529146) (lf 1531270608053633044)))) (node (node (node (lf 10000375941) (lf 16644776148) (lf 112158642372619) (lf 112158642454604)) (node (lf 1269901) (lf 1657386792662138928) (lf 116555346771992) (lf 1117018060370149476)) (node (lf 129753983303844) (lf 3211529) (lf 9150620983040286703660) (lf 134704670638150)) (node (lf 124258908405955) (lf 3375473) (lf 8456585268) (lf 124258908405955))) (node (node (lf 221195) (lf 1876069) (lf 131948912394251) (lf 8486529211176512684116)) (node (lf 1351717) (lf 1859795) (lf 1035953265466703896) (lf 134699301814280)) (node (lf 1466419) (lf 3391789) (lf 102260353220660) (lf 101164465848332)) (node (lf 125908377182341) (lf 3219847) (lf 100064014549046) (lf 125908377182341))) (node (node (lf 5436219409) (lf 108203214782563847118798886) (lf 116553870114840) (lf 7114326102)) (node (lf 15503515811) (lf 7986798647) (lf 94563771777068) (lf 1103489670777962516)) (node (lf 105015777091751) (lf 3293511) (lf 116554004594740) (lf 12348882992)) (node (lf 1728595) (lf 94564442800139) (lf 8412634134196832010298) (lf 1728595))) (node (node (lf 47832447000599) (lf 16175177957) (lf 1026922976333217816) (lf 136347898544214)) (node (lf 102815948431523) (lf 17181868268) (lf 837764095133827116) (lf 134701315375142)) (node (lf 104466155454618) (lf 3440993) (lf 126450683084852) (lf 104466155454618)) (node (lf 1098997070630109380) (lf 8456142859) (lf 102263037886522) (lf 1098997070630109380))))) (node (node (node (node (lf 1597573) (lf 53332287348821) (lf 1080966172666970123) (lf 8855473085556978401338)) (node (lf 13745439023113) (lf 15906480301) (lf 102263037575192) (lf 1080990361923141728)) (node (lf 1417261) (lf 2105593) (lf 9150422824656682041388) (lf 134702925594672)) (node (lf 1564735) (lf 3391845) (lf 1035953265466703924) (lf 1564735))) (node (node (lf 7231862348606289805445) (lf 1859683) (lf 7114326027) (lf 116554675699796)) (node (lf 4228112407) (lf 17181843692) (lf 126450683002904) (lf 136347898544234)) (node (lf 4228259887) (lf 3244303) (lf 1080958477025542188) (lf 134704670769240)) (node (lf 13758931139) (lf 3391859) (lf 8855274924974350483510) (lf 13758931139))) (node (node (lf 11610988677) (lf 1603338648727093284) (lf 94561490010136) (lf 1035944469642133588)) (node (lf 15369281699) (lf 2007269) (lf 1080990361923141656) (lf 1103473177566429196)) (node (lf 12282388627) (lf 3326257) (lf 1080966172666970164) (lf 765702103586127908)) (node (lf 1605768) (lf 3441023) (lf 8486529194683838267446) (lf 1605768))) (node (node (lf 14161191059) (lf 16510673062) (lf 7113965592) (lf 125351439925334)) (node (lf 11208532105) (lf 2039929) (lf 1080958476085526572) (lf 1103500666028621846)) (node (lf 7010591510958326464662) (lf 3293521) (lf 1080980466318344244) (lf 107764488405060)) (node (lf 14295916739) (lf 1116987273641295883) (lf 8855392020763685584954) (lf 14295916739)))) (node (node (node (lf 872488965) (lf 53332287348761) (lf 112155958018059) (lf 9150666026733141884986)) (node (lf 1261056275853262868) (lf 69826438324327) (lf 1026932871938015256) (lf 1035953265735155812)) (node (lf 3020251173) (lf 3318163) (lf 9150539918246993887276) (lf 16442523696)) (node (lf 1564857) (lf 3424615) (lf 125352782102580) (lf 1564857))) (node (node (lf 581639) (lf 7181459523) (lf 125351439925259) (lf 1117009263874195540)) (node (lf 11208532131) (lf 679987) (lf 8456421400) (lf 1103473177297993736)) (node (lf 7449468967) (lf 3408153) (lf 100062001020980) (lf 828744803935240200)) (node (lf 125908377182403) (lf 3408249) (lf 954863183003811894) (lf 125908377182403))) (node (node (lf 385055) (lf 9003074083391570215076) (lf 94563771711512) (lf 1080980466318524500)) (node (lf 15369281669) (lf 8121147495) (lf 1117024657037197336) (lf 1103486371706159116)) (node (lf 3557072917) (lf 3424567) (lf 112155958018100) (lf 101166210482214)) (node (lf 1495239061920104460) (lf 112155286503435) (lf 8855473083357955145782) (lf 1495239061920104460))) (node (node (lf 7748434236364146507923) (lf 66528037642341) (lf 837769590141796376) (lf 126450951569494)) (node (lf 12349391012) (lf 206716307046488) (lf 7822239236948668891180) (lf 134701180649508)) (node (lf 9076653869361651826838) (lf 3490133) (lf 125351037157428) (lf 12348883024)) (node (lf 1744981) (lf 5771788299) (lf 1035930175722405946) (lf 1744981)))) (node (node (node (lf 4630618117) (lf 66526426865689) (lf 1080976068271767563) (lf 8412670172889455689804)) (node (lf 1532059) (lf 62129856716849) (lf 116554675683352) (lf 1117018059967381604)) (node (lf 11068262641749675245580) (lf 3547567) (lf 1116987273641639980) (lf 16443179112)) (node (lf 4765294659) (lf 3441003) (lf 126452293746740) (lf 4765294659))) (node (node (lf 1188963496839159814) (lf 15504007363) (lf 1080990361923141643) (lf 1080980466318442580)) (node (lf 11476983971) (lf 2023651) (lf 131948912312344) (lf 1103486371437723656)) (node (lf 11216124826914795126800) (lf 3309863) (lf 100064014286900) (lf 765688909446594572)) (node (lf 14295801989) (lf 3506553) (lf 1026920777310191670) (lf 14295801989))) (node (node (lf 5435957261) (lf 61029942616103) (lf 100059182432280) (lf 1080980467258097748)) (node (lf 10846928735012479320070) (lf 8523800663) (lf 837764092583641132) (lf 134700106907668)) (node (lf 34638307581975) (lf 3178821) (lf 1080976068271767604) (lf 101166479114282)) (node (lf 129756131000460) (lf 918828887084204043) (lf 9150666024534118629430) (lf 129756131000460))) (node (node (lf 14295408787) (lf 1630363545429098538) (lf 954865381221548056) (lf 136347495776342)) (node (lf 1400875) (lf 2105589) (lf 7527109346167288709164) (lf 1103486373450989606)) (node (lf 2039993) (lf 3318163) (lf 136347495612468) (lf 12348932200)) (node (lf 1531272257522401300) (lf 7113965579) (lf 102261695709242) (lf 1531272257522401300)))) (node (node (node (lf 11074117765) (lf 1720474) (lf 1080980466318344203) (lf 112157300359244)) (node (lf 1220749) (lf 17181843692) (lf 1080980466318344216) (lf 1117019159479009382)) (node (lf 129753983303820) (lf 3227913) (lf 1080958476085968940) (lf 16442523718)) (node (lf 1613893) (lf 3408241) (lf 1117024657037197364) (lf 1613893))) (node (node (lf 352267) (lf 57731139018789) (lf 136347495776267) (lf 1026937270387376212)) (node (lf 55528894275619) (lf 1859763) (lf 125351439925272) (lf 134699301863432)) (node (lf 3691421747) (lf 3506477) (lf 102261024309300) (lf 828744804740546580)) (node (lf 8412670172895966150788) (lf 3416479) (lf 1026920777310273590) (lf 8412670172895966150788))) (node (node (lf 1543675923) (lf 16510673122) (lf 5771788312) (lf 131948912312406)) (node (lf 15503646887) (lf 7986667575) (lf 94564442865708) (lf 134700107169812)) (node (lf 101717107859607) (lf 3375437) (lf 116554675683380) (lf 12348932144)) (node (lf 5839167571) (lf 1026915279751708683) (lf 9150503897146556252218) (lf 5839167571))) (node (node (lf 84022336846697872777953286) (lf 16175177933) (lf 1035930175722176536) (lf 1035953265466703968)) (node (lf 102266125508770) (lf 210015244697710) (lf 8412553061706957799468) (lf 134701583302698)) (node (lf 102816283967642) (lf 3473761) (lf 7114326068) (lf 102816283967642)) (node (lf 1098997070630109332) (lf 1116992771199516683) (lf 8486529196882861523002) (lf 1098997070630109332))))))
set_option maxRecDepth 524288 in
private def p12825 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ff41b04353867e0fcc020803b07de073c1af835307750fbe19f83f306760fe41f783eb03b20fc21f7c2a506760fe414c828707aa0fdc13d822b072e0d86089836104850cfe19d83f9054a010401d828307ee0fac19f839b07160d941e481cf052e0ff41f783ed85ae0bfa19fc33b07f2010401f833e877709ec1fb433b87ee09f41f9827b07360d94020803b04fe0fac0e881a107da067c1cb83b103ca07f4102821b07f61fa41f742a585f20cec15283f88677010401f83f7067e0cec1fb8395073e0a7414583fc86770fdc020803b007e1ff41f9828505060f541f5833b022e02f41dd838f0fae0e6c1b283a507e10eee14183eb008200ec01f8231049a067c0e8835f06a60cfe13c83fc8677010401d803f06760cfc1a9836507751ff6134826f071e0fec3fdc2e10fb51fe615f82648bff09bc13685fe8d1f09bc136868e8fef0b6c16882d70d4508e611c800c8feb16340c086028fe705fc0c64101816e0402019c011006502be05780e28fe3082c10782110c7104be12d812e8fdf0c6417f47ed84921fae15e82008fd30b4417647e786ee0f02133c2310495098e13382b704c51f7e3ef82ee8fcb0b3417f41d7850e012c0eb47e384fa09223f0c2e302e61f3a3d7c28505f910d603981f687971ebc09a416f82de0f2a1b4c1df086a0da43cd443580e610d2097c12f01b10a8e15182f905491f7e1d7838704810d4610d83508fbb08ac12047db82ee1f3a3ecc23104911f5e144822d04e91f56143804b023d1f4e0d581b900191f4617087cf860e0bca3e6c78506010ac615887cb86de07c23e4c2d30f191f1e115824286db0b7c1b6432d83be082c0f9431783ca087a188c311078d05660ac8317077101fe196807e8f8b0b5418040ff816203fa1bbc37707591f0e3c582ea848b08ac12247c1873209da3dfc29d06260ed23dec02100f500ce02c8032864b08dc17282c281f7048c099832501f51e7613b854b830e03dc0bd45098316050c0bd443b83121e7221cc54b030a142221bc53f030a13f221ac1df040e07ca212c22308270e041e542f582ee0bd21d1c28b06010e3e1c78439058a0e8c3dc43b383ca0d421d1c3b3086e10ec020803f07460a1c21a841304f20e6c1b283a508491eee0f281fc8f730c1c17e43b3871e10e4162830507660bf23dbc361072d1ed618282fc8f6709f415347b183ca07fa3d1c27f05451e561b5838704820ab40f8479383be0dac0f8469183ca0802216c09701410f460f281b504010e3e1c7842484f30a2c13c438f871e10ec16683d1043210863ca82ec87eb1e4c176438f871e0834210438f88760b341c787a705d10e3e21d82cd05da0ebc1d683950f0a0bfc1498437071e0a7e184829e87c30ebc17643c386120bf21dfc235046600321dec041007e09e21ddc1cf052609e21d9c28107450ea610d87a2874b010401d839284f7010401f827a87470f840c283f487330ec41cb439383b2073a1c8c3b105d90e3e020803f04fa10b421a827b845609ea0e6c1cd00890e2600480d2866f0c3c09c40b38166034a009c01300690c2e0d98283061609220b7c3810441059e0b382bb02dd070619b802e808700ec0214035805200d2019c0290065035e01680d6805f00bc0e0407f805601fa022c03b00890e0e1d9838e86e70ecc1b9436187660e221aac3bf06c10cf61df833c86970d541a5438187060e021b7c38306dd0d961c1836487170e8c1cc436387460d8a1acc3a307150c361e1830c86a70f0c1c9433986a60e42001c3bd00050ca61de835885630ea4158430d874a0ac2001c30d000502b601680ac85e30b8417842f5858a0bd2125c2c7049507fe16481fe84930b1c1244251858e0942126c2c70499093e163824e83fb0b240fe420185920802179c2c505e50c961948338863708fc34840d9805a0362095c297027102b609580ac82c7058c0c640518052014419283bb063600d21d3c3bf074e0ac23d7c31f068500de01480368f5b02c408f40fb807e03ea3d5c0b702090c5618a836e8f4f1e4c11143c1859a0baa1d8c3b307610dd61ba838307950dae1df836a875705c40b5438585ae0c0a1bbc3c307821e9a19ac3ab06690c7e1d5831e86bb0a5409c4323877a0c8a1adc78507090d1600c801b01410c9e193805086830eac1ad4337866e0ddc1ae4137826e0142021c04302660c8c194c3bd068104de1948137061f0c3c1a243a180c20202196c32d07760c6a195c3bd06550e561df8394815b02b406b431386260e823c3c2cd06021e1c1744789859a1e221a8c2c9036207f218bc31706a10bc6162821b05e11ea61b782ed062b0c541db479d8f3a0c6618c83c08f4f0b341814349877e0d2218cc319075a0bb23d2c28b0ef11e8e162830505e11e8616682ec8f3f02cc006479d85b20c0a1a6c3c306990db603e8158869f0ecc1b64331862a0cc2188c311069e05621b4c36906e30f0c1b8479b85be083c1abc07d04050c2e15a82fc8347068c001835707760c2a3ccc2ff05360f041e1839c8f2f0ba43cac2210f270ec41d9837c8f23077c0f840b582fe02c408040b3816602d416142f5860e0bd23c7c2d304320bb23c6c2eb04861e2e1d78387877e0e1a3c4c2eb06021e1e1d6878587860f023c1c2d104220bb23c0c7810c6e082432f4781841a084c316477f85a60bb23bec1e703d200323bdc0b701c5) (ReplayFast.packedGroup 6 0x1cc25647cd8f9a085c10984a28f9b0b243e68626854f0bdc17d82a6901f203c1d147c1845a0a2413687c082db05b4417808290c7060423047958f2a0d921f3c0fd02fd007600e83e690c3033442fc285049521760078050809b0b2417e40198032013242dc28b04ed216614182508f3309a414682d50f31132633984c90416192a033c2b900cd014e0298034832f05c406f80ee825f02a40cb812e833704340918132805f066c01740fb89ce0604282402d8156042407d401b803601ea015c02b005a056a42bc2f902392156140811c90a70dac19643cb80b20f2c01a429f84fa0a7a428c18109ed213e01280d2872308341c843f587ea0882287c44d0a1d21362fa81890b7d09d6145849504ea072c14d484b8efa07f2424c28b0485211e3fd81770fc221063bd80ee848708ac1ac838b1082090a3f5c28107851da610487eb0f41091e12d82570ed107d61c3836b048e053c0fa431185ae0c441c243f1812e0fc23f1c1b50fc52116109879090870afc15b816c9083203405e883f81ee047241ec281053d1fae3c983ae846b0a143f5824e825704a409541c1850a08d2097c25b038204ba41dc2490f0e1f4a119c7410e62021c3a141af846606bc1244235846a032412540b9817204123fbc8330019052e00680930295145e3fb8516907306bc0f3820080af005c02b43f5859a0fd227ec185030213f241bc183030213aa41ac08302d920ce0f68095043d056616681590f4120c6172882d058520be0b6806b058520b60a2814700191fbe16687ee90571df4006807703fd075602581d480cf0b040b4406580ca019c1614825859a209233cc14702d1152e17583c105a2145e16786748a17152c1d1444f8caa133c1058678889b11341048217089d113628582110899143e28785170416115233dc2cd05a219ea2ecc2cd05a61762414c26b04de164a13ac22b04e9152e2a5880c904f1494060859e84070b5c10182fe904b0b5c16c85ba904703042d0410f84d20a2408748218962084432c44a5841a086425240b5903202d211cc2370471207e0ee87c28f6b067c3da4375842212ea101c37504050e961d287b8873f0a2c1cf481d82e20c240c94391870a0e441e34377859a0dda40dc28f1019099617280df046e099205ac09702fa05fc05a8101031e03ba40cc2c10f85205e28c81850b191f2602e80fa873f09bc087439984561f22087c399073e0e1c1ca87c7021e203240ac1850abd0f8616983e08f170ba43c587c69027085c10484a28f9b08641af439d8f9a0e72408c17703250c0e2128302871300841c4480f86b61f1a1ccc22b053a042c089839910190c06180880d845609da1eec28b07b9202e0dc824c86330b3418c87b890130a2c16c82fe900f08c4126480584fa0942401c04d014120060ec828b05351ffe06782508f831f0417547fd829205ea2e9c2cd05a60b3c2e947db8106059a3ecc22d051209da3ebc7d708c208442b647d78432083422f414b82fa05260a4814b00191f2e0ce800c8f8b07943e1c097043d1ee614587e48f3b08b4147879d0f891ede10d82f48f6b07740fe43dd8f7e0f021e7c28307b909fe13f83ce8f530b2413f83c28f231e9c1764787846a031c1254537833e0912291c1e5004a1486010820089df061427744958f861f721c6c7cb071910ee09f85a8885301cc0f94423830a148a1f0c13f074e0f8220fc1a10f290cfe06f833e84bf0acc15a825e883308c4206c2e50819105e29081850b3505d618282e302ea0bca1fcc2cf07f110461098658881f050c0c5817c867f0b9419f440d81be09921fcc26b05d50fde0d0879087e30b040be43ef819a04721f3c07700190e461668390801706042fb40078016001c03d43e5827e05421b7c36f071902e605c80b104950f7e13683d7074b0e941e343dd83661f62157c2af03e50f6e1d782ea87b30ebc17743d785aa0a3417f43d585c2097a1e9c28b051e19221e7c2c50f6907de3d481f6879b0b143dc437786ee0bb21ddc28b0f0d0ec613c828b06030e2c1e48300874b0ec41e0439b819a09421ccc7b704850dfe166878c86cb0ebc1744363873209e21afc20d09290d4616682d30a6d0cee109821508d5073616c843a80870154021412b80ba04aa02bc05703990896034808283a30894152818506a20cec020803b06be0f9413e83df04f60e5c1cd83b106ca07440cf81a107b207940fe83cd04360f6c3c183e686bf0cec020803b050a0a04218827b072e0e6c1d8836503a2067c0d0841f03ca07f41e9821b08461e0c2214351887a0a041f14225854a0cec1a8835f06c60dfc21381d904490d860ec822086bf0d4419d83a5084d0d4e0c08404862b0cb418a878286a30cec0c28351050a0d4c020803f04f609e4219435386760e6c1c5836507920e941a9828b08550d4e21582ff0fca0b2c3ed842886a3010401f83e904f20e6c1b283a507b90cee19d828505060d4a19dc33b08220a1c0c283de86770cec1a8835f04fe06141f2435f86a20d4e0c283d686a30a0414384168677061419d8287082a09ec1cb83b1069e0d4420c826f078210721a8c40f05ea086c206832d079d0cee1eb83e304f60e5c1d8834f06760f9c13783c107d10cfe0a1816886770cec1ec83db079a0cb6039832c867707941a842a586760fe4152833f07e60d4c1f5828707aa0fdc13d822b072e)) (q (ReplayFast.packedGroup 6 0xa140e0885f08220adc03441bd800a06f412581af835e0b1c12482bd056e0dd22aac0770401148e14f808c89c3084c104861888231f4c1df82488497094412581bd077d0c0e18184110c510f360d4882a8767062c40e408d854602321c8c79307890e3615e853303fd0dd62aa8200848b091422e82110ab90916104884c846708cc3318219095d08ce106837481670794059409590ca181a046c09504d609bc04686710d0e05a610683b2811b0254046826f02e2037c19f823302d20912046c09504de0cfc046437786ee197c10884b686ef086410684aa860708441048498812b0c0c340826d0cfe15ec19f81810be901be04a806e86070c0c2c583030cd20e340a1809702fa1a6c0c383908607219413683cd10ca15cc13284a501be0b940b882d106ee15042c7818309c2065c0628679030e0c0a0b4c2e502d20e421bbc0df05ca05c40c0860506ee05a60c3816881670b2429180b28b0f15040c184e088430b343f7829308410cfe0c58171067d139610687ee879b161c0c085fe871b060430043718b221db2140c28101690ab6156837085570a1c1e642a98342139415482ab071a09021b2c41f06c90f6610b841f07b10fc61f887c28bb7081417a433184220cc22d7c22904d209022d4c28303761fb2036c06d1005169614982990ec516760c084f883370b440cd424f8efa0802045c24f0115166e161859983da07ac00645918eea0a5c3ad41f386d607ca2c4c2eb075e0e542d7810904ed15fe16787c080df07b403745258ef20a543b045198a3a149413485188a0f169428340c5818a032c006438583120e122b9c56f030217b20cdc2d3059a16f20a3c82505be176a034c14700d1035e09680d680ab01540cd4565850e16a2029c00f00a5145e17382cd0a2d02be05780f28aab00843cf453380f201dc11c44e58342084c3ca446790da02d2070c5730b3a0b5c070433180fa0cc21eac07d02810ece3d387e886230b4442240e18ae616742bf846701c216642f5859b0a6615940f287b10f760ecc01181b50aaa16240ec821f0f32018c2c8823907a905060c481410621119e233862f0436166c313857f041e1e0c1db83810afe08840ec85550362075c272462f8aca0874299862781c21662299c1df0afe119c107862704420df41b9879b0fc214ca313c57f03b215541e6828709c917ae2bf820d0fd20edc1c082210afe07642aa83b3108a1592070c83d09c902ee07080ba8b830a1c02581208b6b05041b645af8f7e0baa2d4c1b30735151616387ae86df06841fb836f048113962728183016a15121f7c28507dd16962d286a1051e1a922d2c28b051a1a7a283c6a30d520a24353439d873a0a6a259c1810a0d05a60b482608943167c24dc1810c1d125e0d9885881430a2c406401f8042007c050428185020132246c26f0f110bfe16b842505fd12261df824c8757076414d40698316103c03483aa88f720ec3c383bf0fa61ffa1b8c1a104810d7e118880a86630bbc0478331076d07ce15581f2849f1fc412782170432189a1abc4b309350c9e19387390e6a042439b42f985f2064a127c7f10cc21fc410a862e848b17e40c08580846717c40c08574811b18440c085a08117091425c84a1040e12b2044c23301121cfc046872e8113022c044872c848b09144098496848b084c1af417b89121234109849082d70ae4160816a81230a14127403185721f0c01883710bd500c61ab817b0572169423d807d04221e0c1db8331012200c42fb4091840201c404740318b4a11ec3c183af070e0d5c15c819f036a17d412280bd035206dc01881ff038616a43fb40318b4a0d5c0bd847b00fa08443c183b7066201c403b8091001a00c42d4c0dd01e116960bd874702b2218a1abc17b0e8e16941ab81890b5208241bb45a986ae0dc60c0856c86af169415c85a903be1d1c40987a1075a0dc40bd82cb05721f0c1ab847a8b531f0c2f545a585721f0c2f1852f8302157a0acc189028201f4108815882f70b943a482e50eaa16fc3a3887307820ebc1b585b5059605ec2d7820907ee16a42e08495033e075a0bdc2e50e8e21cc15b82bb057221c40cf820100f201dc29781810b4a05ec07e87ca82f705ec3f3c1870fcd21c617287550b7e21cc16584950b811da60cf87688eab1d1c43983c1075e0dac17285b5056e0f3c2d488710eaa16ba439c2e5056e21cc43b85bf0eab06d43aa487785ca1d24172826f0b8621cc43ac28106120132439c2e50b6a1d1c15b85af04121e841d7836b10e216a41e785bf04de170c3d185a890e3077c10481f1033e06842df875584920a143a4c0b509e2060c2d2453f830614fa3a3c585057206043e185fc83ab0a1c0ea4169857e0adc0b44267850a03341334327864e1d540888748864f0454086874680b7005402d40d782ae035a098c131064d0d76094835c80b7016c01a40af815e03d2390c77f0b991bf623e818108c5096e395871f04b61bea37cc6f904ae096439046f98dfa095437c486f81be03ca016c05d005921b614382fc8ff30aec3fc47fd829603f43fe486b89720764248486984d6131a414c8290b0e09b42c5486780b601643854865812e103a099c05d0265213610b845e8c9709b4260449b8c66086424d44b38426085c25946438c861954134864a8d0b2134342482f8c8209ac32447cd858a0b243e685770c5e) (q (ReplayFast.packedGroup 6 0x2e20d3c3b5062602d40d341b9816a0bbc1da8313034f069c2c8406d80da06e211ac0f70afd06e611a80b503d1052e0dc81ab029508d611a8833073a217a11ac2d3000602d411a841106ad08d605a82d300060bac1da83b706260e0414f82350b2206040c284fd09f2084c1ba4235853e02d400181fd046a0afa1abc59105d60ed41898357034f0db40c0818509fa140428181a709ed0db607082df0666069c2ff423581c20b7c4008332812306141b64077812201dc11a439d850a0efc023812086eb21441b084fc86db06042814357836a201a199c4d9030614e216fc53f09bd0b761bd836085b70b742dd82db0ba10b7616e82df0ce50c9632e8211096909260da824884c7098c0be40dd843a037212ec22904b90a762e5826d0b8d00b6016829c86331e04227424384d2090a18ac82f0ca90c4613484ce861b04040794253816a094a156c4cd099e1e9426941598c021a6c26085cb02b219a2154c40f0316098e112816684af098c12b82590ed5098e3a682550ea5094e242818308a90906145839c84731dac3a982590eed08de283877483ef0c9411c883083eb060407041e7855a07d20f0c22b04821ed4186418983120eea03bc07900ee0efa0e2c267019a0a14420811c837f03e440d41a785120eaa0adc2130551051e1688146829b0c1c408412d86ae132206ec08b0ee5035601181be812b0f0442483b48127060c0c285468057033407a40038056000c151859100db070412688330fa500ae136802b00060a8c0348217019a09341f781b50ef6024c07881c30b4a1492015c02b05ce025410e81c480cb0b0c032806c812b000c26a81ab1066003406e8262806300c426d81830a7500c60c2859c8057000c26a826704620b1c1518069036a02544038591016a081405e80c703d21df412782d300e201dc176814d075e0eb416183490f0a00c41f282bf01c20a2c1d184e5031214f2001c2a300d2000c01585c300d214d40c085a70b9611cc10c87c5087201cc2ec81f702a100ae001806904de1724034826f08a20c642e6400385a60a8c001802b09a2139c10c87908057000c137826d06ea1dfc1d687850d1e202434a400385a60a8c0d380d5025a0bb41d783950862000c015815b099612ac11583e103be1f1424f415b8546069c169812d05da0eb41a680d5075e0e542188003005604fc0f387c5087a18b2015c2a30b0215d43e283110acd000e15182d305da0eb41a683af06920e1c129815b027e060401584830c1617c40f3822b0bce0f840f1847b07ca030c001415b854611a42a3857502b2168206ac2a3034e0b4c34084c10b161e3c09f8181075a18041a6866900fa025c1b6815b030e03543fc817c834f09bc0f08303034e0ccc25841a784de0784169830305da0eb41a681a7062a04fc3c28237087b0db4210c18707e10c562bd8561062215ba0d3c1a70302179423e83150bd9069e0d3846283c309bc16982a3025a0bb41d6878503c212fc40484c4866709bc21084c483c309bc3e281e0846f199c404866c845f06c40eb41e185a60bb41d6834d034e04fc0c085ed00fa056c06a8262834f15042b781590b1d04b61bb826f01b3129441040a985160fb2001c34d00fa0db40ad80a9025a03641998003045e0784186419d846e069c0f5819c886310f413d843089db19a4135867089cf21a426044d5819e0d7a268c68104d61a1a23dc071029e14dc348447180d2172c13585ce88a316dc1088470887301a42d9826f0b6110460da8804879704941e543d3816a0afa0dec27d0fc606d40de82bd0aaa0efa1cdc83308f50dd633f821909790cb605a87d7030a060427e820d09f50afe41b843883d307a40c182af83021352128c18501c108fe0ae858683ef08fc0fb424b8322052a10bc5010bfd07f620884e683ef053c0fb41e98a52061427641e780e6085c1768151075e08fc1b5843482bb06040c284fe81270d5c1368780811b03d40ae80f080d302340348093036a093420c81e704da17fa0f3c08d00d206d42918093049a1572049c069011a024c13681b5049a10642804095849202540fe4093811a01a429181e7036a09340498211030a1452049c523011a01a40da824d012619ec17683af075a0e543c281850302149c28f82bf0a09024e29185eb00d202340c281810a36181c14280cd081e024c12541af850616a442c8077035d079e2f5852309a2132c26384ab051e139425b409583ce07a4157406980d20234128826d012a10642b1409584a209b4034808d0bd615c42cb80950bfd094603485230ace023429180690b4215d42ae80958ed20932034c09500d209b404685eb04a2191c326862b05161394319425186ae145c17683af06d6061421a832d033e1444126c285073502560348181030a09b4046841908a101a6291808d00d217ac1288217030a0604126809484a3148c2f580690cae193c1e9862d04221fba034c523011a0dd414280cd04a206040dc8069090517ae20c808c88a3114406685ea857f050c3ce424d859e0bb41d68785075e0e541b58073086a05440cf80bd04a2093414282bf0a4e147c3ce85048bff138c0c180b50a8517ae1428251037201a423f4501830a060405a85008b230dd42aec4e7016a10460c1854686eb06140c080b50a090abe06780c70019054617683af06d60d2415781508493093415e81fc80d3) (ReplayFast.packedGroup 6 0x8ac1d183c5074e077405887c30c1100b61d183c906260c04407802d048102c60c08594815b14740c28594814705bc1f6409b8b0209a42bd409188c6119413484688113082c10384608107030c2c6407f8bae002c2e5406f819a0662036c00306fd01ae0c0848480b3015400580590819019e0058009847a002202cc2bd0a6608040cf838d040a089c3ef405580d2002a028c0b107ad00e61448242806f081c17f402b88aa03e4242401d80060baa00ac009002a0072013c4970031007600e829f02e21f8406e8069043a022c20c8236803b05c41548153036a093400e806b00d21d443bb8757015a0cd41a1875d02561dba00ec0ff01dd005600480db002a039c01c84970032007406f87e102e2022c10e806b107a08da00ec1b50efa093c0138488802b00243f08171006e005402887e10116087414f8066802b05c401580db047a07bc0da830d00d601a439987570ece00543ae8059006a0c741908329061e069402a8195003a1cf2035c7e102e20622033c17101be1f8411b404f803206ec42c403781be00243f08171006e013c028c06901b9013e3f081710116087414f8236806f0f44004402780c6087a004c027001200e401b81710fc2022c10e871505ca099406f8091105a05142cd4037804e0a8c3f0808b02e2087401b80690ee500de0b8808b043a08da013c1710012019c1648039006e036c013814e806f1df412781c303fd00260b8886f02e200240794033834e0baa013c2b901f50026004818b0fc205c40b18027011608743ad87310e8600cc02c809b013e1d1439d803d0146003c02881290ee900ce398875b00b200cc044804f006e0c8418783710271009e06d802700f201b40fd81c680cf026c18b402780120b240b2816101b6019c013877d049e0b0c0d4823a80cf05c405980f4801305c400480670206059a004c1710fc20024035808b043a1d943ad87310e86016409380a70066026c3a2809f007a217439d40338e861cc40a980890e8200cc02f807e80d701ac0b882f900de026c04f840f0286047a037c06b02e200240b580f5019608040d480c5105a01ba035c171001205ac06d816d01e90026112808300d6087a002c009000a034a0d1c86b099d06662e080188313040405f417b8442104c1eb416d81a6213c290414f83fe070c1004145857a210c081c225043d02e60d880b881f70af4160816c8187167c1348594817f02fc27481830a9102fe0c284b281770e441f640b186b616ba055c583067615a2013c047019600e40db8079004d0246004814501b620d2036c3cd1095019605880d28017000c00580650362002c0eb806500161ea405a806d075a1e141d78387065a024415f87c7053a0a6c0558189055d02ae07d829d1045024607081850a06144c27983850845019600581d500c901b61e082ef05d60b4c1924065816a02440368065057e164414e829b031207a2048c0b5012101b6173850f030a0912032c7a30017002c119800b00ca07bc036841b0ab616b420e82d30c4a08ac24a878b07c2066405f80c30346078c30e406d80ca0a8c17783b70702002c03680ab06c217141408663029e0cc425d40ab83021f14308406d85de0edc1c081ab0b090196151800b046201942d681810bc20704115881f07c1019617783b7070201b432b83610c75002e151800b00ca0864106848b07820ed418983771002052a049c3ad0f0a024a032c3c1076e0e04111800b80ca0f041d78387075a0b34151800b040a02ac3eb814b03c209d421d40ab8b86160409f81e10d11002e15183c1075a1e1405580bb02060a8c05580bb049209d400540bb859a1a2425b85c30f16197c0a7833081570a8c1e083ad0f0a1604049c7b901c101961e083b506260b9c15180930156019410c82130f0205ec400849c80cb0f041d780bb00ca138430a406587820ebc032863504eb0f041da8313075e0e54166827481771884032863681570a8c05d80aa84931f9c1f841cd875a1e143dc40bb8f4e0f02055c3c1075e02ac1e083ad0f0a0b3405d836502071ee430f40bb8f7218d2055c621083e18da049c093020e0a8c08180ab01c1024e1e982a3016a024c0f38219017609240f340bb830a0604225409383ce024c0c2818109ee02ec282409383ce0ccc0f48093039a135a049c0bb012507060e08624864b171410685bc85bf0124090429b87820ebc1c387c704560ed418983950a0a135c14583dd10b602fc3e4829a853b0f041d78387030a038411587c703fa0b341458588850317141cc868c84c701a414e42498432111c2348179873e0382055c22b06a208c4175878d05160f741d783b5091a0e54189885b053605e405587c8846311b42b583d90ab5079e27e82de8207040c2ab41c18d1a056c32941b9841a0d82032c38700c906ae1b085a082970c9410682190951040e2c0815b0acd02ee0ec83f480ef0c24140406d82b60d9416985c480cb06840f3401980da0064118880706be0b9442f80b5020602ec0d582c7105a01943e94019803206d403b80190822000c1248205037102e60f286910136087a00cc06d00320a1412683ef038202e40a58356803301b4131829f0316040c0b8800305ce03d400c83270a1e06e2131c06d02e20be41cd41438f56041400487da8123024407041018286062c284810104c502ee0a280ba86af070408240b98316)))) (q (q (ReplayFast.packedGroup 6 0x102a01dc3af072a00ec01f8431007a036c07d8102807b00f4020813f012e074437583c2807f00fc081806f016900fe163803f080e0c2413e82fc807f0604163810305ce03dc0c08309054a0bf201dc09b075e045c01d8103001610bc081806f022d00ee081800b072a0d54020803b007e09e4219842b0726159420e41178206002c1d78395008200fc0a0827908660e5401f87d9071e0f3c0818019017a0e5401f804104f20fa41ca83bd06aa0cf4020803b007e045c14b8185039e0faa0a0c25107c5026e43283af0136036e1ca827b0281026e04d814301c20ebc04d8353030a0f8c2138355008200ec1c980db0829050e081803f0afe10641c7409b885e10cc0818041007e0d8c04d414183ea101209fc40303020fca081c13f060e0b14081413f87f604fc21f8445007a010405a809710ca0ffc16c814108861bac3f54141888a010401f8421076104fe0c084088207074417e4059827e002c04d83ad0f0a061408181070fca03841478059042d040e0a0800b020e02d40348185020600c40ad833282830b9c09f81850f4605e407b413f820e02d408382be82571b7c36b82970dc50146028800882531eb4090400d801a05241f3411f8db20bf207fc825028e19f2031c07d02821502011c0ff040a1eec0da8023062e025c2b982110df9008e10287bb03521ec418b8063033e008c0f282c90296000c00587dd105a07dc1ac83b50a9503fe173808a819706042b740778196020c039800300ee020c07f87c5093503fe03b80ad04d2020c0c087c50c05037607f826f01ba11c207fc0ff04c601f433240ff84d609b413180dd80fa13b203bc077062a190c005826d0c79032e06584c7097a09bc05640bb812e0372015c0f3090e02ec170847f09020a3c11680f301760b8c237811f090e11e4036813f05960fb41e283a703be00ac23b40bb81fe02ec23a847f0252120c13f80f2817711fc24380bb051e120205dc0f308fe04a42418305023e081424383a908f211dc05d81a10f6611f2094c487023e081407c842507ad047e17a80f281ff1fec079c485000603fc1d6878501e6120c243811f090903ce41e80f300d9047e3dc848081ff121c1e0848481e70614225409181e603fc05a809081ff20f400183c1075a1e143dc8003025201b408f80f3070e114c260800b0f8e02f40c080ff090504a600183c1075a1e143dc80f300de114a08fc2cd00060f6a048c091089504062e982da81ef02c42cf409b80d20f02028c18101f100260048581107a040a004c0e1013615ec00480508137040c133857d00a2040c1f787e101ee15fc2c14051820601442bd809b0b06099c1f782350af9026e08180510af60fbc066884680a3002c2c1809b0b0a0c1c178810100a215f204dc09b0ada047c0948550813708f4148809b0ff615f2094c2ab0205047e016822b0bb60dba081c0b503cd04060cf821b0f7503fe207818b02e20be404e812081f303fc2fa80f903ce071403781770bf503fe07c80ff0bf606340a640ff801603e6077883d086d03be07787e10bf503be2fc80690bee0e942fe40c5860a1eca050c069010601dc0568073019501de034864280d70a2c051402b818a086c036806b00ee081410d80c5099e00ac24884b9095a13341b083790f0a02a4269402b818a086c0d8802b035e130a015c21b0362031425684cd099e134c05483c5072a1f140eb802b0141031606280f901de03fc26081b50d2207e43e140ff818a03ee432800a818b03e407780c481f306f403380770df903ce0c2806c81df03bc25d80ef096a081425181cd0fd103be07780f3095d03be079820501de01b40c080f9045e124a07cc06d030a02d422540ef80060b4407740f3859a08143c840c5890602460c0806c811312c42478361098101b607c8469011211ac0368463018a03ca044c7b708da03e4234808908ba117c23080fb00da024423540fb88c60f3c232828d006d022622e845f0112118422d81d901be028a07cc83d088e060c05a8458812308f422e846908be0b5c04481df0ff61f84232809108ae08a414683d704060f141e383a70706055412e406d85ce002c07c846501c208ac236806d017a065a07cc46d08d60fe41d7839501c208ac00182cf0f1a02f407c828f04ee03dc42a83df08d103e62358447001601a41e083af070e0e5407087c7017a05c4080819708b206fc23240f38006117c168845b08c21f5c077c1d90f2d037e14580e0818b06cc14181d2809303140908857009203f400640dd903205fa06dc2830316036c3fe81ad03a5036e14180d105bd02c62c081690ae9020e4148082805b02c43fd8177060e2054286883d05e600b415b88610c6102c631c80db0162002c31840b18c72205428680b1102a159428640db8c72036c29783b30bc5036e31a80690c6e0e9431d402d8c6618ec31b802d07be18e2016c63304d20a3416a814d0abe061c0c0802d0c69034e10e808b0e4d00ce1678003006502ae06182470471018612280aa8037018400d40cb8196192c26140cb84d60c42061c74f0ea21d2c02e82990ea6095c1ae8347067209c402a827281670c1c18540b1819a0062056c0ad107a02cc05883f10c1102ce35080ad002a17440c386a305b202cc349869f07460f141ca80c301ee216c113886081870fbc05640b38d421a8c00a85d105b2061c2ca813f0d3e) (ReplayFast.packedGroup 6 0x6603380ca800f019c34280190b7d0016010806f004200a40338303000a17043d180bd00060bbc1d783ad0f0a00b400386450c821ee431f402d80ce131404884be800b0014017803500ce0c0c43280db076e0e04033803f01dd00160178067060600141d78043005a13040228640805b010c0338303000a0edc1c083af005e00b40228088805b019c1818005076e0e0401683610c2d01161b58029103e10a2021c02f00ce0c0c0028035076e0e04028803f8bba0d843004035830200a2017c83d004300d40148185089a00bc01f8027017a00a4169818101560f4c0488020807f000c01f80db0052060401083d3075a1e14017829f0f72164201fc02909de00bc01380bd0052061427a84f10782084c1d78007089100ee033823e805f00a403380b502b900a6014802f00de0f4a014c02f00de00a401ac0b5006100a61518029016100be15180b100ce15842c780298012084c04987a0804b019c2ee81b90bd900860708185016a140a00dc8170042006c3fa40218d0620f401e866b041e1a6431181d90d3a1a5c035866a803700fc00040138302163a000c00108cd004600082fc801f061427d400780e607cc0a840058f421c82000c00104be0bec17b82a1000a0b141648319025a0254074809d0e2d001617b82fb0542001400082c7056a0acc16282c9000e1c9c00d87150dc203a41308076800f000400780eb000d003e000825f058e0bdc16282c905f61c5c03b801b023d001e00081c3001e001c395400f8002097c0e182c7058a0b2403b80e90036025409586d306361b72003c0010e3e1c6c37a80e9025e1bea002c2f705f60a8402286e70e1a1ca416382c50e4e0a5438e825f04aa02b406e84e680030a9c00082c505920874045872280030004003829900b100060078867000e013416382c5004205c40c7807f005e041c00086f7024e04e41a1831f00a600d4008802480030b1c092813906860c7c19a801300a600d4000801100521b4c36d800502ae0204368402f90ce04ec1a1831f066a014c01a80010022009401486db02ae021436840298742027c36180d70d9d0096363809f0da900860078007009a03b406182c501ee0bdc17d8021023e00440c283ca80430b1c164802100f6001404f8107015e1b32007c00f0d721afc01281cb0d7900960128007009a1abc09286bf00ba076c19b8366804b001c35f82990d81003e360800f0d7e1af4003804d0d5e049402e8299026a0d0c1a086bb04b200ba007c00f004a001c163810700ca042c358400f809a03c2003c70b0d66219c0268007001e01c407882c9058a00f403682c7017a1c3c02a80690932066c1818150801f1c2c3598867000e0b1401e86d70022010c18e832b063e00a400786e500be01d401d870d008b0b24162821c807708243e6400f844a1c14374818f0e0e029401d8710800f010c18e83230e0a001c36b80870dca05c40424007858e0b24003809f0d96003c02b80450e12072406a4043858e0b2402d87090026014c01a86ef0d96004436b8043000e012c06a404d84be0134385808301920234084809b0e01023612f82c7058a0134392808301ca0b2417d80d3024204743bd80a1013e1b7a041c713009b097c02680a7011a020c04dc1710ef5020e04d80b701060b1c1628077013e1b4a041c003058a0b1c04180c10d320a6406840b78e1e1bd40848702811b029c026808d10ce097c17d81710ef60474069870f0dea02dc38140d3858e0b140018518816f004c0918321061e04ca053c04d011a219c38286f10226004c190830f0e0a04ec38282970e31013612f80e50e2e000c162804c811b023407286b4811b097c3608003058a0b1c35986bf05321a64220808300ba0bec07a86ad104e030408e877b011a057c35b86ab024e029c05b40d185261c42064c6f301ca1c4a04dc09b0d961b1408486c8812b1be412d4059858a0b24069404f8c26183c145860c809b141c38c401d85160e5c1e3850a803303e42da86588017002c2b88177002e0614288400b8cb602b40058665003201642dc81010ae201341a583b9003901360c28511050a013c05e80c901a206041f285ef00e2013441c824a80b3002c33280ad00b219c404a8511030a15c204ac67501b60ed41898069012a200433740958aca186a02cc019001606f433240198ae202b43158213001619940c2851100b204042b28019017a054403984a680b3061428880db00d20ed418985650c3620f4338866f100219d2005c0ad0ae20164288800b00d205c433a81810bde0ecc0c5866f0ce20be404a40a9815220042a740db80d2008c177403b807604c205bc03b026d02be00783ca815701cc0a8409b8136044408a86fe81371bb408686ee80870e243de40178136010c00b88470235005e3f082f5002e1f4441e80e7043602ac04e85930c9219c42e7868706d2131a04ec09d0ebe0a643b8409d85260a543ac40438f9e0aec3f08307013a064a00bc09b0f9e0aec3f082f50fa20c1c0e187670326027439e80170085027616282fd013a04643f940438eba041c39e804301c602dc073811a8087030c092804281371f843e880ae80830764035403d80da00f40f281810f8603ca01ec03d04a500fe0c883f0807b075441e81a3043a022c156403b820600ec00e8103059a0ff408182cd05a610040c08103059e0e3c19f8103059a)) (q (ReplayFast.packedGroup 5 0x156c01b80110fa2154c14682a30aad0046001800d000201b400480070a9a002c0ef82f5040a05cc295879b06e60df4111400d8006002c036800d002203140ba858f0a6220f405a8062802300442c8800301c2002c00482f5040a01041e9401180060034070800b00120bd41028307002201042a2858e8023000c00683070a8a162a006c00301c2002c0368009000e0bd4102800d0ad601042b3883d02ea14b405a83d50a750036001800b05ea08141fb836b06f6088c004400b8546000c2ba87fb0016000c00480010a9e076417a820502f615e2000c00303aa0c1c00087a303fa0044003800903aa038400984db001a138c144803709d5004e00180b303aa0c1c000823f00060c1c00080e1021e060c3fd85428023000c3d180b303aa03842b784dd0aea000c08787fb001500363fd8002800f1edc0014005800601f417a820500e6214c197808e80070044016800d000602e400880050076060400380f90052008401e801d0091003641e80128007004c0028007002600340c080f900420054001856504ce0074017817b042a00ea001c03b0006004c0068181002a007c00c81a1000e03e410a801b0869007e0ea8012803b03e40ec8018800f0044003401b86d60b72009c02d002302d4006c097043e0b040f581ed02fa003400f8345031e03d2003c03f006500160218005004a0a1c003804b0faa04a40824007800e009c0028025050e0114001801301320a1c008819d0035004e009821f081e0c5c0ee8035004601840e9819f0039009e0028025050e004c0228003005e001c01c8046800b0a44002800903b2004c013803b0093083c051401d845607c4158834f027a0072022c83d01ee099c009802f000e0114023c3c907ad01160668285071620fc3ec4043907a03da01fc83d0059006e14380488007000c00d403d8006013a01dc003007900d600180fe8067000c250402f800602b2016c003017d00a600185f2804f000c2bb402580061562011c0030ad1008600186128033000c2ef4015800617a2009c0030b45001e00180070026219434585d5002a011c070842d00f200f432883690ced0056003801301761f0c07e8598800f000c00340138006105a003c1f50c19001600185a301be03da001c0050f8a019c0018007047d000e0018007000a06f420c8005042e02e401940038026001401380cf018e1df4003801503360014001802305d20eb43c283b506260ebc1a48027017a06d405c83d30402079c0f4859100e20f9405480e0802b00140de80138076001e0028067002a01bc05c819b10ea03640ac82ed075a0edc3c2834d0702022400380250032004c1c283610b55) (q (ReplayFast.packedGroup 1 0xc00b80b500061f840018001002e00140c0800e800b000c00b80070062000c00b800103020004015800503d10006001800700020024005800d0a9a) (ReplayFast.packedGroup 0 0x302ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12825 : (runProg 6 (evenMask 217) (s12825,get4 s12825 0) p12825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h80 h84 h88 h90 h96 h100 h107 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u79 := (R u111 (R u80 (R u71 Z740 71) 80) 111)
  have u16 := (R u80 Z758 80)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u109 := (R (R (R u111 (R (R Z2450 u79 79) u107 107) 111) u112 112) u127 127)
  have u103 := (R (R (R u111 (R (R Z2452 u79 79) u107 107) 111) u112 112) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u111 (R u103 (R u71 Z2012 71) 103) 111)
  have u101 := (R u111 (R u103 (R u71 Z2018 71) 103) 111)
  have u99 := (R u111 (R u103 (R u71 Z2021 71) 103) 111)
  have u119 := (R u111 (R u103 (R u71 Z2023 71) 103) 111)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12825 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2187 u110 110),(R Z4367 u127 127),Z5574⟩,⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R u126 Z2813 126),(R (R Z4822 u76 76) u117 117),(R Z5840 u112 112)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z3233 u61 61) u64 64),Z5230,(R Z6474 u104 104)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3762,(R (R Z5400 u90 90) u112 112),(R u62 (R u30 Z1507 30) 62)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z4603 u107 107),(R Z5735 u112 112)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R Z2926 u88 88) u116 116) u119 119),(R Z4866 u76 76),Z5866⟩,⟨(R (R Z1128 u88 88) u94 94),Z3357,(R Z5308 u117 117),(R (R Z6650 u99 99) u119 119)⟩,⟨Z1729,Z3829,(R (R Z5416 u90 90) u127 127),Z1729⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z2581 u54 54) u58 58),Z4721,Z5776⟩,⟨Z882,(R u121 Z2963 121),(R Z4891 u76 76),(R Z6022 u116 116)⟩,⟨(R u57 Z1248 57),Z3546,(R Z5334 u90 90),(R Z7133 u28 28)⟩,⟨(R (R Z1788 u36 36) u39 39),Z3880,(R (R Z5490 u112 112) u117 117),(R (R Z1788 u36 36) u39 39)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2661 u116 116) u119 119),(R (R (R Z4792 u76 76) u90 90) u112 112),(R (R Z5800 u107 107) u112 112)⟩,⟨Z958,(R u121 Z3046 121),(R Z5202 u90 90),Z6154⟩,⟨Z1378,Z3672,(R Z5376 u90 90),(R (R Z7723 u88 88) u104 104)⟩,⟨(R u57 Z2097 57),Z4235,(R Z5541 u127 127),(R u57 Z2097 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2245,Z4415,Z5579⟩,⟨Z550,Z2826,(R Z4849 u76 76),(R (R Z5847 u112 112) u117 117)⟩,⟨Z1077,(R u126 (R u96 Z3305 96) 126),(R Z5234 u127 127),(R Z6502 u88 88)⟩,⟨Z1566,Z3778,(R (R Z5404 u90 90) u117 117),Z1566⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2509 57),(R Z4667 u112 112),(R Z5755 u107 107)⟩,⟨(R u1 Z814 1),(R u57 Z2939 57),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z5872 u127 127)⟩,⟨(R u7 Z1139 7),Z3388,(R Z5313 u90 90),(R Z6698 u119 119)⟩,⟨(R u100 Z1740 100),Z3840,(R Z5457 u112 112),(R u100 Z1740 100)⟩⟩,⟨⟨Z292,(R Z2607 u116 116),(R Z4769 u76 76),Z5780⟩,⟨Z897,(R u126 (R u121 Z2997 121) 126),(R Z4896 u76 76),Z6054⟩,⟨(R u121 Z1279 121),Z3564,(R Z5338 u90 90),(R (R Z7520 u88 88) u116 116)⟩,⟨Z1924,Z3884,(R Z5495 u117 117),Z1924⟩⟩,⟨⟨(R u65 Z424 65),Z2667,(R (R Z4796 u76 76) u90 90),(R Z5804 u107 107)⟩,⟨(R u84 Z1004 84),(R (R Z3092 u58 58) u64 64),(R Z5206 u90 90),(R Z6250 u88 88)⟩,⟨Z1389,Z3707,(R Z5380 u90 90),(R (R (R Z7752 u28 28) u99 99) u116 116)⟩,⟨(R u121 Z2119 121),(R Z4251 u127 127),Z5549,(R u121 Z2119 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2252,Z4531,(R Z5585 u127 127)⟩,⟨(R Z570 u28 28),Z2878,(R Z4857 u76 76),Z5854⟩,⟨Z1082,Z3333,(R Z5280 u107 107),(R (R Z6530 u88 88) u119 119)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z3800,(R (R Z5408 u90 90) u117 117),(R u96 (R u80 Z1642 80) 96)⟩⟩,⟨⟨Z141,(R u121 Z2535 121),Z4683,(R Z5768 u112 112)⟩,⟨(R u65 Z843 65),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4883 u76 76) u112 112),Z5982⟩,⟨(R u7 Z1149 7),Z3437,(R Z5321 u90 90),(R Z6844 u28 28)⟩,⟨(R u100 Z1749 100),Z3860,Z5467,(R u100 Z1749 100)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R Z2612 u116 116),(R Z4779 u76 76),(R Z5784 u117 117)⟩,⟨Z909,(R u57 Z3021 57),(R (R Z4902 u76 76) u127 127),Z6102⟩,⟨(R (R Z1312 u28 28) u58 58),Z3579,(R (R Z5366 u90 90) u112 112),(R (R Z7595 u28 28) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z4031 u76 76),Z5501,(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨Z440,(R (R Z2689 u20 20) u36 36),(R Z4807 u76 76),(R Z5808 u107 107)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z3118 u116 116),(R Z5215 u112 112),(R Z6362 u28 28)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z3716,(R (R Z5385 u90 90) u107 107),(R (R (R Z7762 u28 28) u104 104) u119 119)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z4287 u90 90) u112 112),(R Z5556 u107 107),(R (R Z2157 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2261,Z4547,(R (R Z5718 u107 107) u112 112)⟩,⟨(R u109 Z644 109),Z2897,(R Z4862 u76 76),Z5860⟩,⟨Z1112,Z3341,Z5301,(R (R Z6566 u28 28) u119 119)⟩,⟨(R u1 Z1668 1),Z3806,(R (R Z5412 u90 90) u117 117),(R u1 Z1668 1)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u121 Z2548 121),Z4703,(R Z5772 u112 112)⟩,⟨(R u65 Z856 65),(R u121 Z2956 121),(R (R Z4887 u76 76) u112 112),Z5998⟩,⟨(R (R Z1207 u20 20) u32 32),Z3519,(R Z5329 u90 90),(R (R Z6990 u88 88) u116 116)⟩,⟨(R u100 Z1754 100),Z3864,(R Z5476 u107 107),(R u100 Z1754 100)⟩⟩,⟨⟨(R u7 Z340 7),Z2623,(R (R Z4785 u76 76) u90 90),(R (R Z5796 u107 107) u112 112)⟩,⟨(R Z940 u20 20),(R u57 Z3031 57),(R Z5197 u90 90),(R Z6130 u28 28)⟩,⟨(R Z1364 u28 28),Z3633,(R Z5371 u90 90),(R (R (R Z7692 u28 28) u88 88) u104 104)⟩,⟨Z2044,Z4215,(R Z5507 u127 127),Z2044⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z2743 u54 54) u61 61),(R (R Z4817 u76 76) u107 107),(R Z5814 u107 107)⟩,⟨Z1032,(R u126 Z3201 126),Z5225,(R Z6422 u99 99)⟩,⟨(R u30 Z1449 30),Z3758,(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z7845 u104 104) u119 119)⟩,⟨Z2166,(R Z4303 u90 90),(R Z5569 u112 112),Z2166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2212 u47 47),Z4399,Z5575⟩,⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R u126 Z2815 126),(R Z4823 u76 76),(R Z5841 u112 112)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5231 u117 117),(R Z6486 u116 116)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3763,(R (R Z5401 u90 90) u112 112),(R u62 (R u30 Z1509 30) 62)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z4611 u107 107),Z5741⟩,⟨(R u7 Z716 7),(R (R (R (R Z2927 u88 88) u104 104) u116 116) u119 119),(R (R (R Z4869 u76 76) u107 107) u112 112),(R Z5868 u127 127)⟩,⟨(R u7 Z1132 7),Z3373,(R (R Z5309 u117 117) u127 127),(R Z6674 u104 104)⟩,⟨(R Z1734 u36 36),Z3830,(R (R Z5417 u90 90) u127 127),(R Z1734 u36 36)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z2582 u54 54) u58 58),Z4723,Z5777⟩,⟨Z884,(R (R u121 Z2964 121) u125 125),(R Z4892 u76 76),Z6034⟩,⟨(R u121 Z1274 121),Z3547,(R Z5335 u90 90),(R Z7253 u28 28)⟩,⟨(R u100 Z1859 100),Z3881,(R Z5491 u112 112),(R u100 Z1859 100)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R Z4793 u76 76) u90 90),(R (R (R Z5801 u107 107) u112 112) u127 127)⟩,⟨(R (R Z969 u67 67) u87 87),(R u121 Z3048 121),(R Z5203 u90 90),(R Z6166 u119 119)⟩,⟨Z1384,Z3675,(R Z5377 u90 90),(R (R Z7729 u88 88) u119 119)⟩,⟨(R u57 Z2099 57),(R Z4239 u117 117),(R Z5544 u112 112),(R u57 Z2099 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2246,(R Z4419 u127 127),(R Z5581 u117 117)⟩,⟨Z555,Z2827,(R (R Z4850 u76 76) u107 107),(R (R Z5848 u112 112) u117 117)⟩,⟨(R u30 Z1078 30),Z3317,(R Z5268 u107 107),(R (R Z6514 u88 88) u104 104)⟩,⟨(R u96 Z1580 96),Z3780,(R Z5405 u90 90),(R u96 Z1580 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2512 57),(R (R Z4671 u112 112) u127 127),(R Z5756 u107 107)⟩,⟨(R u1 Z817 1),(R u57 Z2940 57),(R (R Z4873 u76 76) u107 107),Z5962⟩,⟨(R u7 Z1141 7),Z3413,(R Z5316 u90 90),(R (R Z6710 u116 116) u119 119)⟩,⟨(R u100 Z1741 100),Z3854,Z5458,(R u100 Z1741 100)⟩⟩,⟨⟨(R u78 Z293 78),(R Z2608 u116 116),(R Z4770 u76 76),Z5781⟩,⟨(R u84 Z902 84),Z3018,(R (R Z4898 u76 76) u117 117),(R Z6058 u88 88)⟩,⟨(R u121 Z1280 121),Z3570,(R (R Z5339 u90 90) u127 127),(R (R Z7578 u28 28) u88 88)⟩,⟨Z1925,Z3885,Z5496,Z1925⟩⟩,⟨⟨(R u65 Z428 65),Z2668,(R (R Z4797 u76 76) u90 90),(R Z5805 u107 107)⟩,⟨(R u84 Z1010 84),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5207 u90 90) u127 127),(R Z6270 u101 101)⟩,⟨Z1390,Z3708,(R (R Z5381 u90 90) u127 127),(R (R (R Z7753 u28 28) u99 99) u119 119)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z4271 u90 90),(R (R Z5552 u107 107) u112 112),(R u121 (R u109 Z2126 109) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2254,Z4535,(R Z5586 u127 127)⟩,⟨(R u78 Z631 78),Z2884,(R (R Z4858 u76 76) u127 127),Z5855⟩,⟨(R u30 Z1087 30),Z3335,(R (R Z5281 u107 107) u117 117),(R (R Z6550 u28 28) u104 104)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z3801,(R Z5409 u90 90),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩⟩,⟨⟨(R Z163 u36 36),(R u121 Z2541 121),(R Z4691 u127 127),(R Z5769 u112 112)⟩,⟨(R u65 Z845 65),(R u121 Z2949 121),(R (R Z4884 u76 76) u112 112),(R Z5986 u88 88)⟩,⟨(R (R Z1203 u20 20) u32 32),Z3500,(R (R Z5323 u90 90) u117 117),(R (R Z6846 u28 28) u116 116)⟩,⟨(R u100 Z1750 100),Z3861,Z5470,(R u100 Z1750 100)⟩⟩,⟨⟨(R u7 Z335 7),Z2613,(R Z4781 u76 76),(R (R Z5785 u117 117) u127 127)⟩,⟨(R Z915 u90 90),(R u57 Z3022 57),(R (R Z4903 u76 76) u127 127),Z6114⟩,⟨Z1341,Z3613,(R Z5368 u90 90),(R (R Z7596 u28 28) u119 119)⟩,⟨(R (R (R Z1971 u101 101) u104 104) u110 110),(R Z4039 u76 76),(R Z5502 u127 127),(R (R (R Z1971 u101 101) u104 104) u110 110)⟩⟩,⟨⟨Z456,(R (R Z2691 u20 20) u36 36),(R Z4810 u76 76),(R Z5809 u107 107)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z3119 u116 116),(R Z5218 u117 117),(R Z6382 u104 104)⟩,⟨(R u96 Z1427 96),Z3719,(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z7764 u28 28) u116 116)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z4291 u90 90),(R Z5557 u107 107),(R (R Z2159 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z2282 100),(R Z4549 u127 127),(R Z5720 u107 107)⟩,⟨(R u80 (R u78 Z679 78) 80),(R (R Z2899 u54 54) u64 64),(R Z4863 u76 76),(R Z5861 u127 127)⟩,⟨(R (R Z1123 u88 88) u94 94),Z3351,Z5304,(R Z6622 u116 116)⟩,⟨(R u1 Z1672 1),Z3808,(R (R Z5413 u90 90) u117 117),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z2556 u117 117),(R Z4707 u127 127),(R (R Z5773 u112 112) u127 127)⟩,⟨Z859,(R u121 Z2957 121),(R (R (R Z4888 u76 76) u112 112) u127 127),(R Z6002 u99 99)⟩,⟨(R (R Z1208 u20 20) u32 32),Z3527,(R Z5330 u90 90),(R Z6997 u28 28)⟩,⟨Z1755,Z3866,(R Z5479 u107 107),Z1755⟩⟩,⟨⟨(R u7 Z341 7),Z2632,(R (R Z4788 u76 76) u90 90),(R (R Z5797 u107 107) u112 112)⟩,⟨(R u84 Z945 84),(R u57 Z3032 57),(R Z5198 u90 90),Z6134⟩,⟨(R Z1365 u28 28),Z3645,(R (R Z5372 u90 90) u127 127),(R (R Z7693 u28 28) u88 88)⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z4219 u107 107),(R Z5508 u127 127),(R (R Z2053 u36 36) u39 39)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z2744 u54 54) u61 61),(R (R Z4819 u76 76) u112 112),(R (R Z5815 u107 107) u127 127)⟩,⟨Z1044,(R u126 Z3204 126),(R Z5226 u107 107),(R Z6442 u116 116)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3759,(R (R Z5397 u90 90) u112 112),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2177,(R Z4307 u90 90),(R Z5570 u112 112),Z2177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2242,(R Z4407 u117 117),(R Z5576 u127 127)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R u126 Z2816 126),(R Z4824 u76 76),(R (R Z5842 u112 112) u127 127)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R u126 Z3301 126),Z5232,(R (R Z6494 u28 28) u88 88)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3775,(R (R (R Z5402 u90 90) u112 112) u127 127),(R u62 (R u30 Z1518 30) 62)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z4655 u112 112),(R (R Z5749 u117 117) u127 127)⟩,⟨(R u7 Z719 7),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u119 119),(R (R Z4870 u76 76) u107 107),(R Z5869 u117 117)⟩,⟨(R u7 Z1135 7),Z3382,Z5310,(R (R Z6682 u104 104) u116 116)⟩,⟨(R Z1736 u36 36),Z3833,(R Z5424 u112 112),(R Z1736 u36 36)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z2585 u54 54) u58 58),(R Z4731 u127 127),(R Z5778 u127 127)⟩,⟨(R u84 Z891 84),(R u126 (R u121 Z2992 121) 126),(R (R Z4893 u76 76) u127 127),Z6046⟩,⟨(R u121 Z1276 121),Z3550,(R (R Z5336 u90 90) u117 117),(R Z7358 u28 28)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z3882,(R (R Z5493 u112 112) u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z2663 u99 99) u116 116),(R (R Z4794 u76 76) u90 90),(R Z5802 u107 107)⟩,⟨(R u84 Z998 84),(R u121 Z3059 121),(R (R Z5204 u90 90) u117 117),(R Z6190 u88 88)⟩,⟨Z1385,Z3677,(R (R Z5378 u90 90) u117 117),(R Z7737 u28 28)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z4243,Z5545,(R u121 (R u109 Z2115 109) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2248,Z4515,(R Z5582 u117 117)⟩,⟨Z561,Z2830,(R (R Z4852 u76 76) u112 112),(R (R (R Z5849 u112 112) u117 117) u127 127)⟩,⟨Z1079,Z3319,(R Z5270 u112 112),(R Z6518 u88 88)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z3782,(R Z5406 u90 90),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2518 57),Z4675,(R Z5758 u107 107)⟩,⟨(R u1 Z823 1),(R u57 Z2945 57),(R (R Z4874 u76 76) u107 107),Z5974⟩,⟨(R u7 Z1146 7),Z3422,(R Z5317 u90 90),(R Z6738 u28 28)⟩,⟨Z1744,Z3858,(R Z5463 u127 127),Z1744⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z2610 u116 116),(R Z4774 u76 76),(R Z5782 u127 127)⟩,⟨(R u84 Z903 84),(R u57 Z3019 57),(R (R Z4899 u76 76) u117 117),(R Z6062 u28 28)⟩,⟨(R Z1282 u90 90),Z3572,(R Z5363 u90 90),(R (R Z7590 u28 28) u99 99)⟩,⟨Z1937,(R Z3983 u76 76),(R Z5498 u127 127),Z1937⟩⟩,⟨⟨(R u65 Z431 65),Z2671,(R (R (R Z4798 u76 76) u90 90) u127 127),(R (R Z5806 u107 107) u127 127)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5208,Z6354⟩,⟨Z1391,Z3710,(R (R (R Z5383 u90 90) u107 107) u112 112),(R (R Z7759 u28 28) u104 104)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z4275 u90 90),(R Z5553 u107 107),(R u121 (R u109 Z2128 109) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2255,(R Z4539 u117 117),(R Z5710 u112 112)⟩,⟨(R u109 (R u78 Z632 78) 109),Z2885,(R (R Z4859 u76 76) u107 107),(R Z5856 u127 127)⟩,⟨Z1088,Z3337,(R Z5282 u107 107),(R Z6554 u28 28)⟩,⟨Z1659,Z3803,(R Z5410 u90 90),Z1659⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u121 Z2542 121),(R Z4695 u117 117),(R (R Z5770 u112 112) u117 117)⟩,⟨(R u65 Z847 65),(R u121 Z2951 121),(R (R (R Z4885 u76 76) u112 112) u117 117),(R Z5990 u28 28)⟩,⟨(R Z1205 u20 20),Z3501,(R Z5324 u90 90),(R Z6957 u116 116)⟩,⟨(R u100 Z1752 100),Z3862,(R (R Z5474 u107 107) u112 112),(R u100 Z1752 100)⟩⟩,⟨⟨(R u7 Z337 7),Z2619,(R Z4782 u76 76),Z5786⟩,⟨Z917,(R u57 Z3029 57),(R Z5193 u90 90),Z6118⟩,⟨Z1355,Z3620,(R (R Z5369 u90 90) u117 117),(R (R Z7641 u88 88) u116 116)⟩,⟨(R (R (R Z1974 u101 101) u104 104) u110 110),(R Z4191 u90 90),(R Z5504 u117 117),(R (R (R Z1974 u101 101) u104 104) u110 110)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z2740 u54 54) u61 61),(R Z4815 u76 76),(R (R Z5810 u107 107) u127 127)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R Z3123 u116 116),(R Z5221 u127 127),(R Z6394 u116 116)⟩,⟨(R u84 Z1429 84),Z3722,(R (R Z5387 u90 90) u107 107),(R (R Z7765 u28 28) u119 119)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z4295 u90 90),(R Z5566 u112 112),(R (R Z2161 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z4551 u127 127),(R (R Z5724 u107 107) u127 127)⟩,⟨(R u80 (R u78 Z680 78) 80),(R (R Z2900 u54 54) u64 64),(R (R Z4864 u76 76) u117 117),(R Z5862 u127 127)⟩,⟨(R (R Z1124 u88 88) u94 94),Z3352,Z5305,(R Z6638 u99 99)⟩,⟨(R (R Z1706 u99 99) u101 101),Z3826,(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1706 u99 99) u101 101)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2560,(R Z4711 u117 117),Z5774⟩,⟨Z864,(R u121 Z2961 121),(R Z4889 u76 76),(R Z6006 u101 101)⟩,⟨Z1235,Z3528,(R (R Z5331 u90 90) u107 107),(R (R Z6999 u28 28) u116 116)⟩,⟨Z1758,Z3868,(R (R Z5480 u107 107) u127 127),Z1758⟩⟩,⟨⟨(R u7 Z344 7),Z2635,(R (R Z4789 u76 76) u90 90),(R (R (R Z5798 u107 107) u112 112) u117 117)⟩,⟨(R u84 Z947 84),(R u57 Z3033 57),(R (R Z5199 u90 90) u107 107),Z6138⟩,⟨Z1372,Z3649,(R (R Z5373 u90 90) u107 107),(R (R (R Z7695 u28 28) u88 88) u116 116)⟩,⟨Z2083,(R Z4227 u112 112),Z5536,Z2083⟩⟩,⟨⟨Z503,(R u126 Z2809 126),(R Z4820 u76 76),(R (R Z5816 u107 107) u127 127)⟩,⟨Z1054,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z5228 u112 112),(R Z6446 u119 119)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3760,(R (R Z5398 u90 90) u112 112),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2183 u110 110),(R (R Z4311 u90 90) u127 127),(R (R Z5571 u112 112) u127 127),(R Z2183 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2243,Z4411,Z5578⟩,⟨Z548,(R u126 Z2818 126),(R (R Z4825 u76 76) u127 127),(R Z5844 u112 112)⟩,⟨Z1076,(R u126 (R u96 Z3303 96) 126),Z5233,(R Z6498 u88 88)⟩,⟨Z1553,Z3776,(R Z5403 u90 90),Z1553⟩⟩,⟨⟨Z87,Z2507,(R (R Z4659 u112 112) u117 117),(R (R Z5754 u107 107) u112 112)⟩,⟨(R u7 Z722 7),(R (R (R Z2930 u88 88) u104 104) u116 116),(R (R Z4871 u76 76) u107 107),(R (R Z5871 u117 117) u127 127)⟩,⟨(R u7 Z1137 7),Z3385,(R Z5311 u127 127),(R Z6694 u116 116)⟩,⟨(R u100 Z1739 100),Z3835,Z5428,(R u100 Z1739 100)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z2586 u54 54) u58 58),(R (R Z4768 u76 76) u90 90),(R Z5779 u117 117)⟩,⟨(R u84 Z894 84),(R u126 (R u121 Z2996 121) 126),(R Z4895 u76 76),Z6050⟩,⟨(R u121 Z1277 121),Z3551,(R Z5337 u90 90),(R Z7510 u116 116)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z3883,Z5494,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z5803 u107 107) u117 117)⟩,⟨(R u84 Z999 84),Z3071,(R Z5205 u90 90),Z6218⟩,⟨Z1388,Z3694,(R Z5379 u90 90),(R (R Z7746 u28 28) u116 116)⟩,⟨(R u121 Z2117 121),Z4247,Z5548,(R u121 Z2117 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2249,(R Z4519 u107 107),Z5584⟩,⟨(R (R Z569 u16 16) u28 28),Z2836,(R Z4853 u76 76),(R Z5853 u117 117)⟩,⟨(R u30 Z1081 30),Z3326,Z5275,(R (R Z6526 u88 88) u116 116)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z3787,(R (R Z5407 u90 90) u127 127),(R u96 (R u80 Z1638 80) 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2524 57),(R Z4679 u117 117),(R Z5759 u107 107)⟩,⟨(R u65 Z840 65),(R u57 Z2947 57),(R (R (R Z4875 u76 76) u107 107) u127 127),Z5978⟩,⟨(R u7 Z1148 7),Z3433,(R (R Z5320 u90 90) u112 112),(R Z6754 u28 28)⟩,⟨Z1746,Z3859,(R Z5466 u112 112),Z1746⟩⟩,⟨⟨(R u7 Z314 7),Z2611,(R (R Z4775 u76 76) u107 107),(R Z5783 u117 117)⟩,⟨(R u84 Z906 84),(R u57 Z3020 57),(R Z4901 u76 76),Z6066⟩,⟨(R u30 Z1305 30),Z3575,(R (R Z5364 u90 90) u107 107),(R (R Z7592 u28 28) u104 104)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z4007 u76 76),Z5500,(R (R Z1948 u46 46) u54 54)⟩⟩,⟨⟨Z436,Z2677,(R Z4799 u76 76),(R (R Z5807 u107 107) u117 117)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5212,(R Z6358 u88 88)⟩,⟨Z1392,Z3713,(R (R Z5384 u90 90) u107 107),(R (R (R Z7761 u28 28) u104 104) u116 116)⟩,⟨Z2136,(R (R Z4279 u90 90) u107 107),(R Z5554 u107 107),Z2136⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2258,Z4543,Z5711⟩,⟨(R u109 (R u78 Z635 78) 109),Z2888,(R (R Z4861 u76 76) u112 112),(R Z5858 u117 117)⟩,⟨(R Z1099 u54 54),Z3339,(R Z5283 u107 107),(R (R Z6562 u28 28) u116 116)⟩,⟨(R u1 Z1663 1),Z3805,(R (R Z5411 u90 90) u127 127),(R u1 Z1663 1)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R u121 Z2547 121),Z4699,(R Z5771 u112 112)⟩,⟨(R u65 Z849 65),(R u121 Z2955 121),(R (R Z4886 u76 76) u112 112),Z5994⟩,⟨(R Z1206 u32 32),Z3505,(R (R Z5326 u90 90) u127 127),(R Z6980 u116 116)⟩,⟨(R u100 Z1753 100),Z3863,(R Z5475 u107 107),(R u100 Z1753 100)⟩⟩,⟨⟨(R u7 Z338 7),Z2620,(R (R Z4784 u76 76) u90 90),(R Z5787 u127 127)⟩,⟨(R Z938 u20 20),(R u57 Z3030 57),(R Z5194 u90 90),(R Z6126 u88 88)⟩,⟨Z1358,Z3632,(R Z5370 u90 90),(R (R Z7650 u28 28) u116 116)⟩,⟨(R (R Z1976 u104 104) u110 110),Z4211,Z5506,(R (R Z1976 u104 104) u110 110)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z2741 u54 54) u61 61),(R Z4816 u76 76),(R (R Z5812 u107 107) u117 117)⟩,⟨Z1023,(R u126 Z3200 126),Z5224,Z6414⟩,⟨(R u96 (R u84 Z1438 84) 96),Z3756,(R (R Z5388 u90 90) u107 107),(R (R (R Z7768 u28 28) u116 116) u119 119)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z4299 u90 90) u117 117),(R (R Z5568 u112 112) u117 117),(R (R Z2162 u46 46) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R u109 (R Z2346 u101 101) 109) u110 110) u125 125),Z4579,(R (R Z5734 u112 112) u117 117)⟩,⟨(R u80 (R u78 Z689 78) 80),(R (R (R Z2925 u104 104) u116 116) u119 119),(R Z4865 u76 76),(R Z5864 u117 117)⟩,⟨(R (R Z1126 u88 88) u94 94),Z3353,(R Z5307 u117 117),(R (R Z6646 u99 99) u116 116)⟩,⟨Z1712,Z3827,(R Z5415 u90 90),Z1712⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2576,(R Z4715 u117 117),(R Z5775 u117 117)⟩,⟨Z873,(R u121 Z2962 121),(R (R Z4890 u76 76) u117 117),(R Z6010 u104 104)⟩,⟨(R u57 Z1239 57),Z3533,(R (R Z5333 u90 90) u112 112),(R Z7043 u28 28)⟩,⟨Z1763,Z3875,(R Z5488 u112 112),Z1763⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z5799 u107 107) u112 112)⟩,⟨(R u84 Z952 84),(R u57 Z3034 57),(R (R Z5201 u90 90) u112 112),(R Z6150 u104 104)⟩,⟨Z1375,Z3671,(R (R Z5375 u90 90) u112 112),(R (R (R Z7696 u28 28) u88 88) u119 119)⟩,⟨(R u57 Z2086 57),Z4231,Z5540,(R u57 Z2086 57)⟩⟩,⟨⟨Z514,(R u126 Z2812 126),(R Z4821 u76 76),(R Z5838 u112 112)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z3232 u47 47) u61 61) u64 64),Z5229,(R Z6450 u88 88)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3761,(R (R (R Z5399 u90 90) u112 112) u117 117),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2185 u110 110),Z4363,Z5572,(R Z2185 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12825 ok12825)
